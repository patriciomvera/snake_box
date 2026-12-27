import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s28333 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522871) (lf 57349) (lf 57349)) (node (lf 10805813389) (lf 83567984312344) (lf 10805813389) (lf 10805813389)) (node (lf 16912957596) (lf 123151745384512) (lf 16912957596) (lf 16912957596)) (node (lf 16040943819) (lf 8707754990291166740488) (lf 16040943819) (lf 16040943819))) (node (node (lf 2751668233) (lf 3342691) (lf 2751668233) (lf 2751668233)) (node (lf 88255274378863047984037892) (lf 85766202294300) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59928551710733) (lf 945830694914506760) (lf 59928551710733) (lf 59928551710733)) (node (lf 7718199347) (lf 8707773006888699510796) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187857) (lf 89620667170844) (lf 1187857) (lf 1187857)) (node (lf 25841409253391) (lf 1080963973643681832) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510733373595) (lf 1044925280483532836) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732084845) (lf 127554355527716) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10268893319) (lf 6641512492847125954576) (lf 10268893319) (lf 10268893319)) (node (lf 135802102669491) (lf 119852807847980) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925283) (lf 6789032397843495747592) (lf 1925283) (lf 1925283)) (node (lf 3326211) (lf 8707908139066776682552) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335443) (lf 3342661) (lf 1335443) (lf 1335443)) (node (lf 778255) (lf 1116976278525018136) (lf 778255) (lf 778255)) (node (lf 581699) (lf 963883575726948428) (lf 581699) (lf 581699)) (node (lf 110016824881924623630434348) (lf 7231790286609372577804) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 5033517067) (lf 3277173) (lf 5033517067) (lf 5033517067)) (node (lf 56628003266567) (lf 837755296893321244) (lf 56628003266567) (lf 56628003266567)) (node (lf 15101190289) (lf 882782499154460684) (lf 15101190289) (lf 15101190289)) (node (lf 8121147447) (lf 97866467393556) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187981) (lf 100066497314860) (lf 1187981) (lf 1187981)) (node (lf 1966224) (lf 123151745384488) (lf 1966224) (lf 1966224)) (node (lf 68725987057693) (lf 14966784056) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056863) (lf 8707755006783841157158) (lf 1056863) (lf 1056863))) (node (node (lf 10330428896601853558792) (lf 79169937801232) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953558569) (lf 1135039055815114796) (lf 35737953558569) (lf 35737953558569)) (node (lf 15638241445) (lf 81372987424776) (lf 15638241445) (lf 15638241445)) (node (lf 3178773) (lf 120959567364166) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074084997) (lf 3162451) (lf 11074084997) (lf 11074084997)) (node (lf 2214830097) (lf 1008889885857677336) (lf 2214830097) (lf 2214830097)) (node (lf 56630687883271) (lf 1135039055815114828) (lf 56630687883271) (lf 56630687883271)) (node (lf 7449731119) (lf 91268860657676) (lf 7449731119) (lf 7449731119))) (node (node (lf 24740152582149) (lf 3441021) (lf 24740152582149) (lf 24740152582149)) (node (lf 57727112241161) (lf 9298122869240100470812) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698569875) (lf 860280997248581652) (lf 14698569875) (lf 14698569875)) (node (lf 113643749955258445950943288) (lf 8560036937906308562980) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161436819) (lf 1135002774548742190) (lf 14161436819) (lf 14161436819)) (node (lf 6863008549520194945170) (lf 1080987063388209192) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 778331) (lf 107764958265412) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 129753781469226) (lf 2023663) (lf 2023663))) (node (node (lf 1269787) (lf 819734301314039824) (lf 1269787) (lf 1269787)) (node (lf 101717107974297) (lf 1080962874132135988) (lf 101717107974297) (lf 101717107974297)) (node (lf 16040911015) (lf 738665113464373256) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 127558113624156) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3244381) (lf 9597689991) (lf 9597689991)) (node (lf 303139) (lf 9150666008041444212760) (lf 303139) (lf 303139)) (node (lf 58829979623499) (lf 105012488036360) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194349) (lf 101164465455116) (lf 16175194349) (lf 16175194349))) (node (node (lf 1171471) (lf 89619861864464) (lf 1171471) (lf 1171471)) (node (lf 129205167055019) (lf 138546786959400) (lf 129205167055019) (lf 129205167055019)) (node (lf 135804116066455) (lf 105013293514772) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615707) (lf 8707691955289546227748) (lf 8389615707) (lf 8389615707))) (node (node (lf 99516071190661) (lf 123156241842240) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148170917) (lf 100059853537324) (lf 12148170917) (lf 12148170917)) (node (lf 876645) (lf 14765514844) (lf 876645) (lf 876645)) (node (lf 17249050873) (lf 1044932977870307378) (lf 17249050873) (lf 17249050873))) (node (node (lf 1286173) (lf 9298122862643030704144) (lf 1286173) (lf 1286173)) (node (lf 16845856947) (lf 1008906378532094006) (lf 16845856947) (lf 16845856947)) (node (lf 1117024664621465828) (lf 8707628889501600137224) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3162411)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 121506572181645) (lf 1080947480969150488) (lf 121506572181645) (lf 121506572181645)) (node (lf 532543) (lf 1008919572671742016) (lf 532543) (lf 532543)) (node (lf 15772246187) (lf 8560235080896750436360) (lf 15772246187) (lf 15772246187))) (node (node (lf 684626317392527492) (lf 3260781) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 98967120789636) (lf 981870486713892892) (lf 98967120789636) (lf 98967120789636)) (node (lf 59929625468941) (lf 990866691188293640) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846315699) (lf 9396191244) (lf 16846315699) (lf 16846315699))) (node (node (lf 1224996691971784712) (lf 10939105320) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11745452175) (lf 1008908577555300392) (lf 11745452175) (lf 11745452175)) (node (lf 8191345281055680184474) (lf 12819152934) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025499227619420) (lf 8707854084876131860516) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14429642899) (lf 8264825971336519286800) (lf 14429642899) (lf 14429642899)) (node (lf 100617327796375) (lf 138546787221548) (lf 100617327796375) (lf 100617327796375)) (node (lf 7315726437) (lf 76974940848136) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 111063828348996) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3424585) (lf 872488965) (lf 872488965)) (node (lf 1319055) (lf 7896017195049270280216) (lf 1319055) (lf 1319055)) (node (lf 1630403) (lf 981902372551442508) (lf 1630403) (lf 1630403)) (node (lf 139104396091621) (lf 6125057699778824273932) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624254603) (lf 3375481) (lf 13624254603) (lf 13624254603)) (node (lf 100617059360903) (lf 1080949679992602652) (lf 100617059360903) (lf 100617059360903)) (node (lf 15034073232) (lf 945860934504169484) (lf 15034073232) (lf 15034073232)) (node (lf 16712130791) (lf 891794097865015316) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422724115) (lf 113260637044780) (lf 3422724115) (lf 3422724115)) (node (lf 63225610018867) (lf 981897974504865832) (lf 63225610018867) (lf 63225610018867)) (node (lf 15101305051) (lf 891820491177246788) (lf 15101305051) (lf 15101305051)) (node (lf 974943) (lf 8560280133385698639910) (lf 974943) (lf 974943))) (node (node (lf 101715094462613) (lf 1134986279256391696) (lf 101715094462613) (lf 101715094462613)) (node (lf 66524279136297) (lf 9150395804158429397038) (lf 66524279136297) (lf 66524279136297)) (node (lf 1062977070777794724) (lf 6125057697579801018376) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3375385) (lf 8707854103567829532742) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221601413) (lf 3342675) (lf 13221601413) (lf 13221601413)) (node (lf 4362346521) (lf 927825091357147160) (lf 4362346521) (lf 4362346521)) (node (lf 1035941177349128326) (lf 9298122896727891165262) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194287) (lf 6789167508031340363788) (lf 16175194287) (lf 16175194287))) (node (node (lf 42334217805837) (lf 3383707) (lf 42334217805837) (lf 42334217805837)) (node (lf 57728185999369) (lf 9298167905236374257692) (lf 57728185999369) (lf 57728185999369)) (node (lf 14161584277) (lf 828743701672427540) (lf 14161584277) (lf 14161584277)) (node (lf 13872528070710125199416) (lf 7305676355290286866468) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10182836931263069331474) (lf 1116991671687872547) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 8929061901273685835922) (lf 1135039055815114792) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827035) (lf 1044943978019749958) (lf 1827035) (lf 1827035)) (node (lf 9445859000902036996286) (lf 8560118010396182773810) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6107127827) (lf 79169937997840) (lf 6107127827) (lf 6107127827)) (node (lf 101717040857240) (lf 1116991671688069172) (lf 101717040857240) (lf 101717040857240)) (node (lf 1908841) (lf 91268592222216) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 15838642284) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (node (lf 1351843) (lf 819740897712603164) (lf 1351843) (lf 1351843)) (node (lf 99740291233316286277107722) (lf 12818743391) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1974511) (lf 7305793435686459179020) (lf 1974511) (lf 1974511))) (node (node (lf 5301739535) (lf 981874338628845584) (lf 5301739535) (lf 5301739535)) (node (lf 1053937981793255562) (lf 98960341893160) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1108007568553853078) (lf 860288694903832612) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8255135803) (lf 8560172045895129923620) (lf 8255135803) (lf 8255135803))) (node (node (lf 12147990677) (lf 113260637044812) (lf 12147990677) (lf 12147990677)) (node (lf 12416622741) (lf 102258876825644) (lf 12416622741) (lf 12416622741)) (node (lf 942115) (lf 15571083368) (lf 942115) (lf 942115)) (node (lf 17249018081) (lf 8707746009480191049784) (lf 17249018081) (lf 17249018081))) (node (node (lf 10477894764999764770828) (lf 6641530511643681980440) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 102816351084699) (lf 1008906378532192310) (lf 102816351084699) (lf 102816351084699)) (node (lf 136355549880548) (lf 8117369107938839773192) (lf 136355549880548) (lf 136355549880548)) (lf 3391789)))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 1597573) (lf 1597573)) (node (lf 270363) (lf 810731499300421656) (lf 270363) (lf 270363)) (node (lf 1564859) (lf 1117012562409111616) (lf 1564859) (lf 1564859)) (node (lf 68726792478797) (lf 129751499767816) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 83572548509830) (lf 3408241) (lf 83572548509830) (lf 83572548509830)) (node (lf 1026919682161262724) (lf 1134992876326191132) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12322920488879339945998) (lf 860268902083624972) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727597867061) (lf 6272631656766815633428) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731956873) (lf 119857706909736) (lf 9731956873) (lf 9731956873)) (node (lf 131403384971407) (lf 119852807749672) (lf 131403384971407) (lf 131403384971407)) (node (lf 53332555817037) (lf 105014769909802) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980599005) (lf 8560054953404329705510) (lf 16980599005) (lf 16980599005))) (node (node (lf 7896026202252887867526) (lf 702640711002193936) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925142) (lf 1008923970718318636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852630117) (lf 630578722407284744) (lf 7852630117) (lf 7852630117)) (node (lf 3293453) (lf 127556503011396) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409392645) (lf 3260747) (lf 1409392645) (lf 1409392645)) (node (lf 1564827) (lf 9297969744653746339864) (lf 1564827) (lf 1564827)) (node (lf 11953940561512599404548) (lf 1135024762163740748) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 138554573168874) (lf 7453223273088327909388) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 13624369291) (lf 3473785) (lf 13624369291) (lf 13624369291)) (node (lf 1035923583015338118) (lf 963856087936237596) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50033618214931) (lf 1044940126306500620) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880247) (lf 9933062164) (lf 16577880247) (lf 16577880247))) (node (node (lf 10134659219) (lf 131952334995500) (lf 10134659219) (lf 10134659219)) (node (lf 63225878470707) (lf 1135020364117164072) (lf 63225878470707) (lf 63225878470707)) (node (lf 14832853149) (lf 945863680263340100) (lf 14832853149) (lf 14832853149)) (node (lf 2105595) (lf 8707691958588081111082) (lf 2105595) (lf 2105595))) (node (node (lf 101715094446217) (lf 79169937834000) (lf 101715094446217) (lf 101715094446217)) (node (lf 66524816023605) (lf 9150404814656219037748) (lf 66524816023605) (lf 66524816023605)) (node (lf 7449927719) (lf 7231862342004387381256) (lf 7449927719) (lf 7449927719)) (node (lf 3490073) (lf 129755928952906) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7231862348606289805445) (lf 3490135) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6510092321) (lf 1116976278525280280) (lf 6510092321) (lf 6510092321)) (node (lf 4765294601) (lf 9298167937122211463254) (lf 4765294601) (lf 4765294601)) (node (lf 1974385) (lf 93467883945996) (lf 1974385) (lf 1974385))) (node (node (lf 86321394720907) (lf 3506559) (lf 86321394720907) (lf 86321394720907)) (node (lf 32438747504683) (lf 100059182366760) (lf 32438747504683) (lf 32438747504683)) (node (lf 14094467220) (lf 909832138022010900) (lf 14094467220) (lf 14094467220)) (node (lf 1153058410315186360) (lf 765702104391434276) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 86321931657363) (lf 1008906383028650038) (lf 86321931657363) (lf 86321931657363)) (node (lf 64324987412501) (lf 1008901980485435436) (lf 64324987412501) (lf 64324987412501)) (node (lf 1585337444088922204) (lf 990902975072010314) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 8658067553) (lf 111062620389426) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537361547) (lf 1134986279256588304) (lf 10537361547) (lf 10537361547)) (node (lf 136351858458776) (lf 9150566944242804670516) (lf 136351858458776) (lf 136351858458776)) (node (lf 8121098345) (lf 6567806576947399835656) (lf 8121098345) (lf 8121098345)) (lf 3309861))) (node (node (node (lf 13356032135) (lf 3473761) (lf 13356032135) (lf 13356032135)) (node (lf 1351717) (lf 963856087935942684) (lf 1351717) (lf 1351717)) (node (lf 1053955576127045770) (lf 666607518017028104) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1974509) (lf 8560172032700990390284) (lf 1974509) (lf 1974509))) (node (node (lf 9731956871) (lf 89620398538776) (lf 9731956871) (lf 9731956871)) (node (lf 59926403964965) (lf 1008905279020367912) (lf 59926403964965) (lf 59926403964965)) (node (lf 67626072694859) (lf 909817291058266148) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980598971) (lf 8560181053094384680996) (lf 16980598971) (lf 16980598971))) (node (node (lf 1677910035) (lf 1080977171206242382) (lf 1677910035) (lf 1677910035)) (node (lf 1499191) (lf 117653516058668) (lf 1499191) (lf 1499191)) (node (lf 1990885) (lf 950367) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 8117477220718175928376) (lf 3187075) (lf 3187075))) (node (node (lf 10478164982626875768844) (lf 8264843990133075312664) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 9224227823600260169882) (lf 8855446061760190873654) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315742763) (lf 8560117987306438590472) (lf 7315742763) (lf 7315742763)) (lf 3506479)))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 1597575) (lf 1597575)) (node (lf 221207) (lf 927825091356885016) (lf 221207) (lf 221207)) (node (lf 1441222253865320504) (lf 1135030259721961536) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 68726792429613) (lf 8707908112678497615880) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5033271307) (lf 3506545) (lf 5033271307) (lf 5033271307)) (node (lf 30239321546759) (lf 9150395794262824747036) (lf 30239321546759) (lf 30239321546759)) (node (lf 13893197967) (lf 765688908842614796) (lf 13893197967) (lf 13893197967)) (node (lf 13724936103172250566708) (lf 8707601874500905631764) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 9731940489) (lf 138549404860456) (lf 9731940489) (lf 9731940489)) (node (lf 1966254) (lf 138546787123240) (lf 1966254) (lf 1966254)) (node (lf 51133398229021) (lf 882810542673657912) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153060609606910172) (lf 8560118003799113007142) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 31337759285257) (lf 79167790317584) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558581) (lf 1080987063388209196) (lf 35737953558581) (lf 35737953558581)) (node (lf 7852564517) (lf 6567707497755597504520) (lf 7852564517) (lf 7852564517)) (node (lf 3440913) (lf 8707908145663846449220) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630683653) (lf 3440975) (lf 4630683653) (lf 4630683653)) (node (lf 1826967) (lf 9150404799263056248856) (lf 1826967) (lf 1826967)) (node (lf 5839118407) (lf 1080987063388209228) (lf 5839118407) (lf 5839118407)) (node (lf 7584211023) (lf 8707601870102859120652) (lf 7584211023) (lf 7584211023))) (node (node (lf 24740152582155) (lf 3219847) (lf 24740152582155) (lf 24740152582155)) (node (lf 22542605918217) (lf 1116978477548535836) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698602707) (lf 105012756643852) (lf 14698602707) (lf 14698602707)) (node (lf 9150697582724241866934) (lf 6789149506826970382372) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013723795) (lf 95668450983982) (lf 12013723795) (lf 12013723795)) (node (lf 100617462112403) (lf 1135024762163740712) (lf 100617462112403) (lf 100617462112403)) (node (lf 139103322218653) (lf 990899676537126980) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105535) (lf 8560181056392919564330) (lf 2105535) (lf 2105535))) (node (node (lf 828750302635278484) (lf 810727102059282448) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 35737953443865) (lf 927840484519837748) (lf 35737953443865) (lf 35737953443865)) (node (lf 16577798375) (lf 90169080578056) (lf 16577798375) (lf 16577798375)) (node (lf 3440925) (lf 8707908148962381332554) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764803079) (lf 3473755) (lf 4764803079) (lf 4764803079)) (node (lf 10805780625) (lf 8265123213309972791320) (lf 10805780625) (lf 10805780625)) (node (lf 180326886850568) (lf 9298239996915272777818) (lf 180326886850568) (lf 180326886850568)) (node (lf 1657395039200723052) (lf 97865930522636) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 79174300680324) (lf 734172510832263184) (lf 79174300680324) (lf 79174300680324)) (node (lf 90067113590792198824411146) (lf 117653515894824) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12618104422856248672278) (lf 9932890132) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140754200363192) (lf 8560090981101837107236) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 10537312403) (lf 1080966176089964602) (lf 10537312403) (lf 10537312403)) (node (lf 64324987297813) (lf 98961147199532) (lf 64324987297813) (lf 64324987297813)) (node (lf 1585337444088922144) (lf 14094426194) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658034753) (lf 120958225186866) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698111123) (lf 1116971880478769168) (lf 14698111123) (lf 14698111123)) (node (lf 11585104751532957909018) (lf 9298276004821570879540) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 108807751488355205487820840) (lf 7453250292487068925960) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3424553))) (node (node (node (lf 2751537157) (lf 3162467) (lf 2751537157) (lf 2751537157)) (node (lf 29139809902597) (lf 1116978477548240924) (lf 29139809902597) (lf 29139809902597)) (node (lf 59928551710789) (lf 882780300131205128) (lf 59928551710789) (lf 59928551710789)) (node (lf 1990771) (lf 8707754992490189996044) (lf 1990771) (lf 1990771))) (node (node (lf 13892706443) (lf 89620398735384) (lf 13892706443) (lf 13892706443)) (node (lf 1351139264859291684) (lf 100059853537320) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 121510733439179) (lf 11006631972) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250171) (lf 8560199067492894195748) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691175955) (lf 1080987066810892384) (lf 3691175955) (lf 3691175955)) (node (lf 93696104730989123407855638) (lf 136347495432236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990887) (lf 5460866824533992112136) (lf 1990887) (lf 1990887)) (node (lf 3260675) (lf 127555697705016) (lf 3260675) (lf 3260675))) (node (node (lf 121506572230797) (lf 83565836828696) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980025501) (lf 1008908577555447866) (lf 16980025501) (lf 16980025501)) (node (lf 16040960235) (lf 8560172030501967134728) (lf 16040960235) (lf 16040960235)) (lf 3359031))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 155653) (lf 155653)) (node (lf 121506840682637) (lf 963853888912687128) (lf 121506840682637) (lf 121506840682637)) (node (lf 138550948823196) (lf 131948912148544) (lf 138550948823196) (lf 138550948823196)) (node (lf 16040943787) (lf 111059801817096) (lf 16040943787) (lf 16040943787))) (node (node (lf 79790579942186610048679940) (lf 3211625) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88255274414891845003001860) (lf 85767007600668) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 59929625468997) (lf 12818907144) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577880275) (lf 120955675049996) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035172900632860393480) (lf 89620667269148) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11142328850567594852366) (lf 1116992771199516712) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 120410684874907) (lf 1062954526426628132) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926889558125) (lf 129753378816036) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12282175639) (lf 684626312492679184) (lf 12282175639) (lf 12282175639)) (node (lf 101717107859607) (lf 123151745384492) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990819) (lf 7231754255613330292744) (lf 1990819) (lf 1990819)) (node (lf 3416479) (lf 7453376426261984362564) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597587) (lf 3260743) (lf 1597587) (lf 1597587)) (node (lf 86441664369572614215221262) (lf 1134990677302935576) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 614467) (lf 981897974504865868) (lf 614467) (lf 614467)) (node (lf 110016824868412175078228012) (lf 81373255860236) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 9597722763) (lf 3309941) (lf 9597722763) (lf 9597722763)) (node (lf 56628540137479) (lf 85767007764508) (lf 56628540137479) (lf 56628540137479)) (node (lf 16174932113) (lf 891789698409218060) (lf 16174932113) (lf 16174932113)) (node (lf 7986798679) (lf 8560090972305744085012) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187977) (lf 102265520603180) (lf 1187977) (lf 1187977)) (node (lf 1466419) (lf 131948912148520) (lf 1466419) (lf 1466419)) (node (lf 68725718491165) (lf 1044940129259290680) (lf 68725718491165) (lf 68725718491165)) (node (lf 1007735) (lf 127554489745446) (lf 1007735) (lf 1007735))) (node (node (lf 10330428900450345598984) (lf 981863889644093456) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35737953558553) (lf 1135043453861691436) (lf 35737953558553) (lf 35737953558553)) (node (lf 15906676933) (lf 8559955857719852957704) (lf 15906676933) (lf 15906676933)) (node (lf 3277077) (lf 127556637229126) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221568645) (lf 3227987) (lf 13221568645) (lf 13221568645)) (node (lf 4362346525) (lf 1080947480969347096) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821735768159698950) (lf 1135043453861691468) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194347) (lf 8560036924712169029644) (lf 16175194347) (lf 16175194347))) (node (node (lf 24740957921293) (lf 3506557) (lf 24740957921293) (lf 24740957921293)) (node (lf 31338833158153) (lf 8265123215508996046876) (lf 31338833158153) (lf 31338833158153)) (node (lf 8929206034056095482002) (lf 765693306889125908) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259515448) (lf 8707610890496253411364) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7748434236364146507923) (lf 98966985769012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929061901273753084066) (lf 1117015860944044072) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 778327) (lf 13289119814) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 8707854088174666743850) (lf 2023615) (lf 2023615))) (node (node (lf 1946378251) (lf 8264961079325340647440) (lf 1946378251) (lf 1946378251)) (node (lf 136901614297269) (lf 1116991671687970868) (lf 136901614297269) (lf 136901614297269)) (node (lf 16577781959) (lf 6272640657369000624136) (lf 16577781959) (lf 16577781959)) (node (lf 3408159) (lf 129757136912476) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134560903) (lf 3277149) (lf 10134560903) (lf 10134560903)) (node (lf 319523) (lf 9298239960631389061144) (lf 319523) (lf 319523)) (node (lf 99740291233317385855918146) (lf 105012756471820) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194349) (lf 8117396131735627300876) (lf 16175194349) (lf 16175194349))) (node (node (lf 1140973579) (lf 79169334018064) (lf 1140973579) (lf 1140973579)) (node (lf 129204361715851) (lf 810743593928343592) (lf 129204361715851) (lf 129204361715851)) (node (lf 1108007568553951430) (lf 860280998322323492) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615675) (lf 7305793448880598712356) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268876933) (lf 123151745310784) (lf 10268876933) (lf 10268876933)) (node (lf 12148170901) (lf 1008906378532012076) (lf 12148170901) (lf 12148170901)) (node (lf 942181) (lf 14764728412) (lf 942181) (lf 942181)) (node (lf 17249050865) (lf 7453367412465659838520) (lf 17249050865) (lf 17249050865))) (node (node (lf 15944730714125) (lf 9150593946049359642640) (lf 15944730714125) (lf 15944730714125)) (node (lf 12550758555) (lf 1080963973643763766) (lf 12550758555) (lf 12550758555)) (node (lf 131957033582820) (lf 765686711228645384) (lf 131957033582820) (lf 131957033582820)) (lf 3244331)))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 1138821) (lf 1138821)) (node (lf 14832345237) (lf 1116976278524985368) (lf 14832345237) (lf 14832345237)) (node (lf 516155) (lf 1117010363385823296) (lf 516155) (lf 516155)) (node (lf 9224444023324234301610) (lf 8707809033486695284744) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 684626317392527492) (lf 3342701) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 125356406513826) (lf 1008892084880769052) (lf 125356406513826) (lf 125356406513826)) (node (lf 12249124496039062568972) (lf 1044940126038065160) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16309182643) (lf 8560280119092047478796) (lf 16309182643) (lf 16309182643))) (node (node (lf 1224996691971768328) (lf 4496654376) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 16040452267) (lf 1080966172666970152) (lf 16040452267) (lf 16040452267)) (node (lf 9224371956933029675162) (lf 882810541734133802) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227553884) (lf 8707908128071660404772) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12282159239) (lf 702640709391581200) (lf 12282159239) (lf 12282159239)) (node (lf 135801968418983) (lf 1008919572671741996) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852597349) (lf 8117197971152999383048) (lf 7852597349) (lf 7852597349)) (node (lf 3178765) (lf 8117477227315245695044) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409359877) (lf 3490121) (lf 1409359877) (lf 1409359877)) (node (lf 1564833) (lf 8264952076524132401176) (lf 1564833) (lf 1564833)) (node (lf 1663171) (lf 1008923970718318668) (lf 1663171) (lf 1663171)) (node (lf 1135039063399416036) (lf 6789140486433576091660) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476787339) (lf 3408249) (lf 11476787339) (lf 11476787339)) (node (lf 127005875364007) (lf 1116978477548437532) (lf 127005875364007) (lf 127005875364007)) (node (lf 16107815056) (lf 12818939916) (lf 16107815056) (lf 16107815056)) (node (lf 16712130775) (lf 111060607123476) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570207763) (lf 117658683621420) (lf 5570207763) (lf 5570207763)) (node (lf 32439150206995) (lf 1008919572671741992) (lf 32439150206995) (lf 32439150206995)) (node (lf 139103322218715) (lf 909834889686761540) (lf 139103322218715) (lf 139103322218715)) (node (lf 909407) (lf 8707908129171172032550) (lf 909407) (lf 909407))) (node (node (lf 101715094462601) (lf 810727101253910544) (lf 101715094462601) (lf 101715094462601)) (node (lf 66524279136281) (lf 1008901980485582894) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892455) (lf 6272631650169745866760) (lf 1892455) (lf 1892455)) (node (lf 3408153) (lf 8707908146763358076998) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074183301) (lf 3359063) (lf 11074183301) (lf 11074183301)) (node (lf 6509830169) (lf 981868287690899480) (lf 6509830169) (lf 6509830169)) (node (lf 1035945575395639430) (lf 8265123247394833252438) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943791) (lf 7231889365801174908940) (lf 16040943791) (lf 16040943791))) (node (node (lf 80999653353768227677749252) (lf 3408255) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10920940896786378440712) (lf 9150666010240467468316) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14832672917) (lf 882810540257738772) (lf 14832672917) (lf 14832672917)) (node (lf 136905775456441) (lf 93469494558756) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10182836929063844724740) (lf 1116991671687995444) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1482805) (lf 1135043453861691432) (lf 1482805) (lf 1482805)) (node (lf 1827031) (lf 945866978798223434) (lf 1827031) (lf 1827031)) (node (lf 2105473) (lf 107764085456946) (lf 2105473) (lf 2105473))) (node (node (lf 3959644171) (lf 981863889644290064) (lf 3959644171) (lf 3959644171)) (node (lf 136351858475188) (lf 9150512901047276126260) (lf 136351858475188) (lf 136351858475188)) (node (lf 62129454243881) (lf 8117315064743311228936) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195173) (lf 8707908158857985982556) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 13355835527) (lf 13355835527)) (node (lf 1368227) (lf 85766202261532) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 630578720997998600) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177961) (lf 7453367388276404027404) (lf 16175177961) (lf 16175177961))) (node (node (lf 3154239495) (lf 1080953530431176720) (lf 3154239495) (lf 3154239495)) (node (lf 1053944578863022218) (lf 98961147199528) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 9076798001593970114710) (lf 828752497765449764) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 8707745998485074772004) (lf 16980599027) (lf 16980599027))) (node (node (lf 12147925125) (lf 123156241842252) (lf 12147925125) (lf 12147925125)) (node (lf 101716973625493) (lf 1008908577555300396) (lf 101716973625493) (lf 101716973625493)) (node (lf 106994141370981130044981282) (lf 15839256684) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952545) (lf 108863999754296) (lf 17248952545) (lf 17248952545))) (node (node (lf 10478164982626875818004) (lf 702645109048705048) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 138001260109995) (lf 1116992771199696950) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925227) (lf 801715508247674888) (lf 1925227) (lf 1925227)) (lf 3457325)))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 1138823) (lf 1138823)) (node (lf 270359) (lf 819738698689380376) (lf 270359) (lf 270359)) (node (lf 1564855) (lf 1135026961187029056) (lf 1564855) (lf 1564855)) (node (lf 68727060930637) (lf 9127755784) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 83572548509828) (lf 3441009) (lf 83572548509828) (lf 83572548509828)) (node (lf 1368103) (lf 810733699129049116) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339913230) (lf 860277698176778252) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724936103172250681396) (lf 7305649324896429572116) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 9731956873) (lf 123156241842216) (lf 9731956873) (lf 9731956873)) (node (lf 8781505959233624260750) (lf 123151745286184) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725987057755) (lf 882810542271004722) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050861) (lf 8707628905994274553894) (lf 17249050861) (lf 17249050861))) (node (node (lf 1253401) (lf 702640711807500304) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 1080981565829988396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7315693637) (lf 6051198663690790535176) (lf 7315693637) (lf 7315693637)) (node (lf 3326221) (lf 129755526299716) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483134469) (lf 3342667) (lf 2483134469) (lf 2483134469)) (node (lf 1826971) (lf 819738699360550936) (lf 1826971) (lf 1826971)) (node (lf 15369543813) (lf 1008926169741606988) (lf 15369543813) (lf 15369543813)) (node (lf 138554371817700) (lf 90169349013516) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13624500363) (lf 3506553) (lf 13624500363) (lf 13624500363)) (node (lf 1035927981061849222) (lf 981870486714155036) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12470512453668972421186) (lf 1044912086343999500) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577781975) (lf 8707908119275567382548) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 136350381572140) (lf 10403094675) (lf 10403094675)) (node (lf 92487031301390908245950482) (lf 981902372551442472) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 139103053766813) (lf 13154902084) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105591) (lf 7305793452179133595690) (lf 2105591) (lf 2105591))) (node (node (lf 101715631349897) (lf 1008885487811002384) (lf 101715631349897) (lf 101715631349897)) (node (lf 31339638497305) (lf 837768491032854580) (lf 31339638497305) (lf 31339638497305)) (node (lf 7986798631) (lf 7305649318299359805448) (lf 7986798631) (lf 7986798631)) (node (lf 3522841) (lf 13556940874) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 10805813401) (lf 1134990677303197720) (lf 10805813401) (lf 10805813401)) (node (lf 7047012361) (lf 8855446081551400173658) (lf 7047012361) (lf 7047012361)) (node (lf 13577380161132323242088) (lf 8117333081340843999244) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 86321394720901) (lf 3539327) (lf 86321394720901) (lf 86321394720901)) (node (lf 32438613270539) (lf 4295327784) (lf 32438613270539) (lf 32438613270539)) (node (lf 120960373522580) (lf 909808494965243924) (lf 120960373522580) (lf 120960373522580)) (node (lf 140754200477880) (lf 7305712384087305895972) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 99516071190675) (lf 102265520652346) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638464533) (lf 819754091852234796) (lf 31339638464533) (lf 31339638464533)) (node (lf 1585320401457348640) (lf 1044946171204460618) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 8658067521) (lf 8117477217419641045042) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550643867) (lf 963849490866470928) (lf 12550643867) (lf 12550643867)) (node (lf 1531963) (lf 8855446060660679245876) (lf 1531963) (lf 1531963)) (node (lf 66528037642281) (lf 6789167505832317108232) (lf 66528037642281) (lf 66528037642281)) (lf 3326245))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 29140078370853) (lf 981870486713860124) (lf 29140078370853) (lf 29140078370853)) (node (lf 1053962173196812426) (lf 1004384089891045384) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 17248952553) (lf 8707745985290935238668) (lf 17248952553) (lf 17248952553))) (node (node (lf 11745239183) (lf 89620398571544) (lf 11745239183) (lf 11745239183)) (node (lf 59926403964941) (lf 1080962874132037672) (lf 59926403964941) (lf 59926403964941)) (node (lf 104576584825608357357961290) (lf 945860936114782244) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846315739) (lf 8707755005684329529380) (lf 16846315739) (lf 16846315739))) (node (node (lf 1677910023) (lf 1117005968225271886) (lf 1677910023) (lf 1677910023)) (node (lf 31339772796967) (lf 119852807749676) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876163) (lf 1062970465587028060) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 8707773031077955321912) (lf 3195139) (lf 3195139))) (node (node (lf 86322065875085) (lf 8855139800492854706200) (lf 86322065875085) (lf 86322065875085)) (node (lf 12550840477) (lf 9150593966940080570422) (lf 12550840477) (lf 12550840477)) (node (lf 7449960491) (lf 8707691939896383438856) (lf 7449960491) (lf 7449960491)) (lf 3162419)))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 1204363) (lf 1204363)) (node (lf 221199) (lf 963853888912719896) (lf 221199) (lf 221199)) (node (lf 11806492703664705568800) (lf 1117024657037197376) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 68726792233005) (lf 1044909888126124040) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 2885804043) (lf 3539313) (lf 2885804043) (lf 2885804043)) (node (lf 56628540153895) (lf 819740898383806492) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040714439) (lf 860285394758287372) (lf 16040714439) (lf 16040714439)) (node (lf 2023543) (lf 91269397528596) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 95668450738220) (lf 9731940489) (lf 9731940489)) (node (lf 16107552912) (lf 113254932774952) (lf 16107552912) (lf 16107552912)) (node (lf 68725718605853) (lf 12348547128) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056891) (lf 8707691956389057855526) (lf 1056891) (lf 1056891))) (node (node (lf 84626873552489231146975240) (lf 810727101253877776) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 31339772813353) (lf 1117015860944044076) (lf 31339772813353) (lf 31339772813353)) (node (lf 6778560549) (lf 6789068426640514777096) (lf 6778560549) (lf 6778560549)) (node (lf 3457297) (lf 1062957271984472132) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630814725) (lf 3457359) (lf 4630814725) (lf 4630814725)) (node (lf 1564815) (lf 9297978751853001097240) (lf 1564815) (lf 1564815)) (node (lf 6912860231) (lf 1117015860944044108) (lf 6912860231) (lf 6912860231)) (node (lf 7584210991) (lf 738667312487628812) (lf 7584210991) (lf 7584210991))) (node (node (lf 24740957888523) (lf 3375485) (lf 24740957888523) (lf 24740957888523)) (node (lf 57727112241189) (lf 1134992876326453276) (lf 57727112241189) (lf 57727112241189)) (node (lf 16309215443) (lf 860277698713649172) (lf 16309215443) (lf 16309215443)) (node (lf 2039929) (lf 7453232293481722200100) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 981880387217866798) (lf 14161207443) (lf 14161207443)) (node (lf 133602945179827) (lf 1008926169741606952) (lf 133602945179827) (lf 133602945179827)) (node (lf 16980353181) (lf 1044942878508122180) (lf 16980353181) (lf 16980353181)) (node (lf 2056439) (lf 8707755008982864412714) (lf 2056439) (lf 2056439))) (node (node (lf 828746454143238280) (lf 810727102864588816) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 66524816023593) (lf 963869282075672628) (lf 66524816023593) (lf 66524816023593)) (node (lf 15638257863) (lf 8117306057544056471560) (lf 15638257863) (lf 15638257863)) (node (lf 3473693) (lf 127557442535506) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617368583) (lf 3490139) (lf 2617368583) (lf 2617368583)) (node (lf 15100813465) (lf 8855419023669752184856) (lf 15100813465) (lf 15100813465)) (node (lf 180326886834184) (lf 9150666047623862812768) (lf 180326886834184) (lf 180326886834184)) (node (lf 1657395039200723048) (lf 7231952416195958210572) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 85771571798154) (lf 89619861667856) (lf 85771571798154) (lf 85771571798154)) (node (lf 90068884478223274941366282) (lf 123151745122344) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12618104422856248573974) (lf 990873288258060308) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056315) (lf 101166076067876) (lf 2056315) (lf 2056315))) (node (node (lf 86321931657349) (lf 113260637044800) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416622771) (lf 981883680853491756) (lf 12416622771) (lf 12416622771)) (node (lf 17248821469) (lf 14093639762) (lf 17248821469) (lf 17248821469)) (node (lf 8657969249) (lf 127555295051826) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550627467) (lf 7896134284241535614992) (lf 12550627467) (lf 12550627467)) (node (lf 11585104751532957843482) (lf 837769590544482358) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 136905372803303) (lf 93467615510536) (lf 136905372803303) (lf 136905372803303)) (lf 3457321))) (node (node (node (lf 22541666230281) (lf 3228003) (lf 22541666230281) (lf 22541666230281)) (node (lf 55528894308389) (lf 1134992876326158364) (lf 55528894308389) (lf 55528894308389)) (node (lf 42336231399437) (lf 891817738707189768) (lf 42336231399437) (lf 42336231399437)) (node (lf 8255348851) (lf 111060070252556) (lf 8255348851) (lf 8255348851))) (node (node (lf 11745222791) (lf 1008895936929988632) (lf 11745222791) (lf 11745222791)) (node (lf 1351139264859291660) (lf 100060658843688) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 138003542139091) (lf 990896932388569124) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846119099) (lf 8707773020082839044132) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838659591) (lf 1135039058432458864) (lf 5838659591) (lf 5838659591)) (node (lf 93696104730989123407757334) (lf 138546787123244) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1892547) (lf 6051162634893771505672) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 129754720993336) (lf 3285391) (lf 3285391))) (node (node (lf 14832345243) (lf 810731499300388888) (lf 14832345243) (lf 14832345243)) (node (lf 12483723420) (lf 113254932774976) (lf 12483723420) (lf 12483723420)) (node (lf 16846266603) (lf 8707745983091911983112) (lf 16846266603) (lf 16846266603)) (lf 3408183))))) (node (node (node (node (node (lf 155655) (lf 3391803) (lf 155655) (lf 155655)) (node (lf 14832378013) (lf 981868287690604568) (lf 14832378013) (lf 14832378013)) (node (lf 16912908444) (lf 136347495530560) (lf 16912908444) (lf 16912908444)) (node (lf 16846250187) (lf 8560199052099731406856) (lf 16846250187) (lf 16846250187))) (node (node (lf 84122371432583) (lf 3178861) (lf 84122371432583) (lf 84122371432583)) (node (lf 88255274414894044026257412) (lf 927827290380140572) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 51132458639373) (lf 9127583752) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577880243) (lf 127552744914956) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224988445433233416) (lf 85767007789084) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11142328850567594819598) (lf 1135007169977434152) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 138003407790235) (lf 1062939679261450276) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366109) (lf 11006804004) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429659287) (lf 684626313297985552) (lf 14429659287) (lf 14429659287)) (node (lf 135802102669479) (lf 131948912148524) (lf 135802102669479) (lf 135802102669479)) (node (lf 8929278100447367282850) (lf 7305541231908302716936) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3383707) (lf 108864805060676) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1319067) (lf 810731500105793560) (lf 1319067) (lf 1319067)) (node (lf 680003) (lf 1117005965339246668) (lf 680003) (lf 680003)) (node (lf 110016824881924623227781164) (lf 8559955859918876213260) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 10403029131) (lf 3342709) (lf 10403029131) (lf 10403029131)) (node (lf 88859811084653856798556166) (lf 981870486714056732) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16175079569) (lf 909832137485139980) (lf 16175079569) (lf 16175079569)) (node (lf 7986667575) (lf 101165002326036) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319057) (lf 10939269164) (lf 1319057) (lf 1319057)) (node (lf 32439284441139) (lf 136347495530536) (lf 32439284441139) (lf 32439284441139)) (node (lf 12839492374438441861196) (lf 1044936275599810616) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1007727) (lf 129753513033766) (lf 1007727) (lf 1007727))) (node (node (lf 10330428900450345582600) (lf 1008885487810969616) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 66524816023607) (lf 8043591159733843034158) (lf 66524816023607) (lf 66524816023607)) (node (lf 15906676901) (lf 8707529810309797806088) (lf 15906676901) (lf 15906676901)) (node (lf 3293461) (lf 129755660517446) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000375941) (lf 3277139) (lf 10000375941) (lf 10000375941)) (node (lf 6509830173) (lf 1116976278525181976) (lf 6509830173) (lf 6509830173)) (node (lf 1035945575865442498) (lf 8043744299713359953998) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175194343) (lf 8707610877302113878028) (lf 16175194343) (lf 16175194343))) (node (node (lf 42333143965709) (lf 3539325) (lf 42333143965709) (lf 42333143965709)) (node (lf 57728185999397) (lf 9298140883638609985564) (lf 57728185999397) (lf 57728185999397)) (node (lf 14832787653) (lf 860285395295158292) (lf 14832787653) (lf 14832787653)) (node (lf 13872496543863466164280) (lf 6789167521225479897124) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1220629) (lf 927840490224205876) (lf 1220629) (lf 1220629)) (node (lf 8929043885775664726162) (lf 1135030259721961512) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778319) (lf 13288333382) (lf 778319) (lf 778319)) (node (lf 1958111) (lf 8707908131370195288106) (lf 1958111) (lf 1958111))) (node (node (lf 3959660571) (lf 9150404794865009737744) (lf 3959660571) (lf 3959660571)) (node (lf 136901614297241) (lf 1135006070465888308) (lf 136901614297241) (lf 136901614297241)) (node (lf 16577781927) (lf 6789149491433807593480) (lf 16577781927) (lf 16577781927)) (node (lf 3473695) (lf 129757942218856) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208302727) (lf 3293533) (lf 11208302727) (lf 11208302727)) (node (lf 352291) (lf 85764860084252) (lf 352291) (lf 352291)) (node (lf 99739700883462732043010058) (lf 107764958093380) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194345) (lf 8560117989505461846028) (lf 16175194345) (lf 16175194345))) (node (node (lf 1140973575) (lf 89619861962768) (lf 1140973575) (lf 1140973575)) (node (lf 837765199679471754) (lf 1008901980485435432) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 999917328870719638) (lf 765702102982148132) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255332411) (lf 7453367401470543560740) (lf 8255332411) (lf 8255332411))) (node (node (lf 12147957909) (lf 131952334995520) (lf 12147957909) (lf 12147957909)) (node (lf 99517816152213) (lf 1080963973643681836) (lf 99517816152213) (lf 99517816152213)) (node (lf 942183) (lf 15570821224) (lf 942183) (lf 942183)) (node (lf 17249050849) (lf 107764488110136) (lf 17249050849) (lf 17249050849))) (node (node (lf 18143888187405) (lf 702645107438092312) (lf 18143888187405) (lf 18143888187405)) (node (lf 16845856939) (lf 1116992771199598646) (lf 16845856939) (lf 16845856939)) (node (lf 136355080093924) (lf 7748434226463977652232) (lf 136355080093924) (lf 136355080093924)) (lf 3309867)))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 1204357) (lf 1204357)) (node (lf 14832345229) (lf 1134990677302902808) (lf 14832345229) (lf 14832345229)) (node (lf 516151) (lf 1008926169741606976) (lf 516151) (lf 516151)) (node (lf 1941613) (lf 120955406614536) (lf 1941613) (lf 1941613))) (node (node (lf 79174032212100) (lf 3285391) (lf 79174032212100) (lf 79174032212100)) (node (lf 125355399856260) (lf 1080949679992438812) (lf 125355399856260) (lf 125355399856260)) (node (lf 12249124504285601153036) (lf 1062954524547579912) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68727597867123) (lf 8707854071681992327180) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 79724190736521) (lf 10939269160) (lf 79724190736521) (lf 79724190736521)) (node (lf 11745419407) (lf 5100797992) (lf 11745419407) (lf 11745419407)) (node (lf 9224371956933029609626) (lf 12819185706) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025498824900700) (lf 1044925281288912932) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14429642887) (lf 702640709660016656) (lf 14429642887) (lf 14429642887)) (node (lf 7010591510958326464662) (lf 1080977167783411756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7047258181) (lf 8559919828922833928200) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 8707773037675025088580) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3162443) (lf 2483101701) (lf 2483101701)) (node (lf 1269911) (lf 8855247886883911794712) (lf 1269911) (lf 1269911)) (node (lf 1728707) (lf 1080981565829988428) (lf 1728707) (lf 1728707)) (node (lf 1135039063399416036) (lf 7231862344203410636812) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624270987) (lf 3424633) (lf 13624270987) (lf 13624270987)) (node (lf 819750800901554310) (lf 1134992876326354972) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16107962512) (lf 9396019212) (lf 16107962512) (lf 16107962512)) (node (lf 16712130743) (lf 127553281785876) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570256915) (lf 119857706909740) (lf 5570256915) (lf 5570256915)) (node (lf 63225878454323) (lf 1080977167783411752) (lf 63225878454323) (lf 63225878454323)) (node (lf 123709890977949) (lf 909834883244310596) (lf 123709890977949) (lf 123709890977949)) (node (lf 909375) (lf 101166478721066) (lf 909375) (lf 909375))) (node (node (lf 88520954912905) (lf 819734300642869264) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737953542185) (lf 1008901980485681198) (lf 35737953542185) (lf 35737953542185)) (node (lf 7047274567) (lf 6567779555349635563528) (lf 7047274567) (lf 7047274567)) (node (lf 3424537) (lf 120959835799626) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3408215) (lf 13221666949) (lf 13221666949)) (node (lf 4362346513) (lf 1008889885857775640) (lf 4362346513) (lf 4362346513)) (node (lf 8486466157489704943750) (lf 8855419057754612645974) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040714415) (lf 7305676342096147333132) (lf 16040714415) (lf 16040714415))) (node (node (lf 81000834017446539126980612) (lf 3441023) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10920940896786378424328) (lf 9298239962830412316700) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 14765670596) (lf 891817739512496148) (lf 14765670596) (lf 14765670596)) (node (lf 141303956185273) (lf 8117333094534983532580) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10182836931262867980292) (lf 100066497396790) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 29140480991253) (lf 810743593928343596) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827023) (lf 13557555274) (lf 1827023) (lf 1827023)) (node (lf 8658067577) (lf 108863597101106) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107389979) (lf 1008885487811166224) (lf 6107389979) (lf 6107389979)) (node (lf 1116994424628740248) (lf 9150548929844295155764) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 8121032807) (lf 8560036922513145774088) (lf 8121032807) (lf 8121032807)) (node (lf 3227941) (lf 1062977063193772136) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 11208417415) (lf 11208417415)) (node (lf 1400995) (lf 85767007567900) (lf 1400995) (lf 1400995)) (node (lf 1053962173398212802) (lf 666607515869544456) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175177961) (lf 107761535320076) (lf 16175177961) (lf 16175177961))) (node (node (lf 5301985295) (lf 1116982327450206224) (lf 5301985295) (lf 5301985295)) (node (lf 8633913991695749628042) (lf 927840484519739432) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1794139) (lf 882810541331480612) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 882795694703280164) (lf 16980599019) (lf 16980599019))) (node (node (lf 6641530511650192507012) (lf 981897979403911246) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148056213) (lf 5100797996) (lf 12148056213) (lf 12148056213)) (node (lf 1892581) (lf 15838576735) (lf 1892581) (lf 1892581)) (node (lf 1157563659344281824) (lf 8707755016679445807160) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 10478164982626875817996) (lf 702645109854011416) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 138001260109979) (lf 8265105215404137693238) (lf 138001260109979) (lf 138001260109979)) (node (lf 7449976939) (lf 101164197019656) (lf 7449976939) (lf 7449976939)) (lf 3359023)))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 1204359) (lf 1204359)) (node (lf 270351) (lf 83567179038744) (lf 270351) (lf 270351)) (node (lf 1564847) (lf 1080987063388209216) (lf 1564847) (lf 1564847)) (node (lf 68727060930605) (lf 8560280116893024223240) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1138699) (lf 3457393) (lf 1138699) (lf 1138699)) (node (lf 30239724216359) (lf 810733699934355484) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893198023) (lf 738667311078342668) (lf 13893198023) (lf 13893198023)) (node (lf 13724918087124272316468) (lf 90169885884436) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1187983) (lf 123151745310760) (lf 1187983) (lf 1187983)) (node (lf 16174669969) (lf 131948912050216) (lf 16174669969) (lf 16174669969)) (node (lf 53332555816989) (lf 12819251250) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050845) (lf 97867675353126) (lf 17249050845) (lf 17249050845))) (node (node (lf 13745439023113) (lf 8264843985735028801552) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 1008926169741606956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315693605) (lf 6124985639985762959368) (lf 7315693605) (lf 7315693605)) (node (lf 3375377) (lf 8560280149878373056580) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630618117) (lf 3490125) (lf 4630618117) (lf 4630618117)) (node (lf 1237135) (lf 819738700165857304) (lf 1237135) (lf 1237135)) (node (lf 125357547602052) (lf 1080983764853276748) (lf 125357547602052) (lf 125357547602052)) (node (lf 138554573168868) (lf 8117306059743079727116) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 7453250302387237781643) (lf 3539321) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8486322024707295297670) (lf 1008892084881031196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12470512451469747699730) (lf 1062954524816015372) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577781943) (lf 1044916485195890708) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 138549404860460) (lf 12013707411) (lf 12013707411)) (node (lf 92487031319405306755432466) (lf 1008923970718318632) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16980386013) (lf 13154115652) (lf 16980386013) (lf 16980386013)) (node (lf 2105583) (lf 8560172049193664806954) (lf 2105583) (lf 2105583))) (node (node (lf 6789122479188201341064) (lf 1080943082922672144) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524279119913) (lf 9150422829054728552500) (lf 66524279119913) (lf 66524279119913)) (node (lf 6912794663) (lf 7453223270889304653832) (lf 6912794663) (lf 6912794663)) (node (lf 3375389) (lf 8560280153176907939914) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 1006706695) (lf 1006706695)) (node (lf 10805813393) (lf 7896134288639582126104) (lf 10805813393) (lf 10805813393)) (node (lf 7046995977) (lf 9150593986731289870426) (lf 7046995977) (lf 7046995977)) (node (lf 13577380161132323242088) (lf 8560054939110678544396) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 702640716170477700) (lf 10939293740) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 58827831877675) (lf 5100634152) (lf 58827831877675) (lf 58827831877675)) (node (lf 14765555860) (lf 945837291984273428) (lf 14765555860) (lf 14765555860)) (node (lf 136905708339384) (lf 7453286336677250744356) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10268876947) (lf 927843788759089210) (lf 10268876947) (lf 10268876947)) (node (lf 64325255864357) (lf 837768490630152236) (lf 64325255864357) (lf 64325255864357)) (node (lf 12987084341976450695200) (lf 1062960569982378058) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034801) (lf 909824989048946738) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698127515) (lf 981863889644388368) (lf 14698127515) (lf 14698127515)) (node (lf 32439015923739) (lf 9150593965840568942644) (lf 32439015923739) (lf 32439015923739)) (node (lf 7584161833) (lf 7231889363602151653384) (lf 7584161833) (lf 7584161833)) (lf 3162407))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 24741763391493) (lf 1008892084880736284) (lf 24741763391493) (lf 24741763391493)) (node (lf 8634058124478159274122) (lf 860280996443275272) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974505) (lf 108861046964236) (lf 1974505) (lf 1974505))) (node (node (lf 13892722831) (lf 107212584615960) (lf 13892722831) (lf 13892722831)) (node (lf 59926403915789) (lf 1116991671687872552) (lf 59926403915789) (lf 59926403915789)) (node (lf 104576584825608357357961242) (lf 945846088077295652) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315707) (lf 891802893958037540) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691192343) (lf 1135020366734786638) (lf 3691192343) (lf 3691192343)) (node (lf 31339772796951) (lf 123151745286188) (lf 31339772796951) (lf 31339772796951)) (node (lf 1876131) (lf 127556167565416) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 115461069619256) (lf 3219847) (lf 3219847))) (node (node (lf 10537361557) (lf 9150287705672744402968) (lf 10537361557) (lf 10537361557)) (node (lf 16980074677) (lf 1008908577555349562) (lf 16980074677) (lf 16980074677)) (node (lf 8255266859) (lf 7453367386077380771848) (lf 8255266859) (lf 8255266859)) (lf 3277107)))) (node (node (node (node (lf 1335435) (lf 3260741) (lf 1335435) (lf 1335435)) (node (lf 188431) (lf 1008889885857513496) (lf 188431) (lf 188431)) (node (lf 1441222253865320480) (lf 1135039055815114816) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 110016824881924623630630956) (lf 6051198665889813790732) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5033287691) (lf 3178869) (lf 5033287691) (lf 5033287691)) (node (lf 56627600613383) (lf 819740899189112860) (lf 56627600613383) (lf 56627600613383)) (node (lf 8781650092016033906830) (lf 860288693293219852) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147495) (lf 8707628896098669903892) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715085) (lf 98966985670700) (lf 10805715085) (lf 10805715085)) (node (lf 16107552912) (lf 117653516156968) (lf 16107552912) (lf 16107552912)) (node (lf 68725987057741) (lf 12819300408) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056887) (lf 7453367402570055188518) (lf 1056887) (lf 1056887))) (node (node (lf 10330320810210796666888) (lf 819734300642836496) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 31339772813337) (lf 1135030259721961516) (lf 31339772813337) (lf 31339772813337)) (node (lf 15906709733) (lf 7305577260705321746440) (lf 15906709733) (lf 15906709733)) (node (lf 3490065) (lf 115462009143366) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9463472261) (lf 3490127) (lf 9463472261) (lf 9463472261)) (node (lf 8191210140627507527822) (lf 83567984508952) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6912925767) (lf 1135030259721961548) (lf 6912925767) (lf 6912925767)) (node (lf 7449960527) (lf 6272640659568023879692) (lf 7449960527) (lf 7449960527))) (node (node (lf 42333143932939) (lf 3391869) (lf 42333143932939) (lf 42333143932939)) (node (lf 31338833174537) (lf 8265105201110486532124) (lf 31338833174537) (lf 31338833174537)) (node (lf 14430134419) (lf 738671709124853780) (lf 14430134419) (lf 14430134419)) (node (lf 66528440393833) (lf 91270471270436) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12013756563) (lf 1008901984982138926) (lf 12013756563) (lf 12013756563)) (node (lf 102816485367955) (lf 1080983764853276712) (lf 102816485367955) (lf 102816485367955)) (node (lf 1135030266232520860) (lf 1062957277017636932) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056431) (lf 8560199070791429079082) (lf 2056431) (lf 2056431))) (node (node (lf 828750302635278472) (lf 8264952072126085890064) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 66524816023577) (lf 981883680853590068) (lf 66524816023577) (lf 66524816023577)) (node (lf 15638257831) (lf 8560027915313891016712) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 129756465823826) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4765048839) (lf 3539291) (lf 4765048839) (lf 4765048839)) (node (lf 15100813457) (lf 8855446045267516456984) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 9298240000213807661152) (lf 1663051) (lf 1663051)) (node (lf 1657395039200706664) (lf 7305739392490930634764) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 85771370446980) (lf 89619861700624) (lf 85771370446980) (lf 85771370446980)) (node (lf 90068884532266470469812234) (lf 131948911886376) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 135804116164807) (lf 1044916484390510612) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615731) (lf 8117396144929766834212) (lf 8389615731) (lf 8389615731))) (node (node (lf 99516339658901) (lf 117658683621440) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973740197) (lf 1008905279020367916) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101304993) (lf 990907373118521426) (lf 15101304993) (lf 15101304993)) (node (lf 8657969217) (lf 129754318340146) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698373275) (lf 8265105194513416765456) (lf 14698373275) (lf 14698373275)) (node (lf 12550824107) (lf 8264979114614571089974) (lf 12550824107) (lf 12550824107)) (node (lf 136905372803301) (lf 8117333079141820743688) (lf 136905372803301) (lf 136905372803301)) (lf 3506473))) (node (node (node (lf 1677860873) (lf 3260771) (lf 1677860873) (lf 1677860873)) (node (lf 88253503491431971867082756) (lf 783712100156801052) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 59929625469003) (lf 909801897895477256) (lf 59929625469003) (lf 59929625469003)) (node (lf 7852679251) (lf 8117477196528920117260) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892968591) (lf 89620667007004) (lf 13892968591) (lf 13892968591)) (node (lf 1351139264859242508) (lf 981884780365135912) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 121510733439131) (lf 990882084351082532) (lf 121510733439131) (lf 121510733439131)) (node (lf 9298289549712696230074) (lf 115459727441956) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838921751) (lf 5756068777307456864272) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957927) (lf 113254932774956) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892515) (lf 6124949611188743929864) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 12348981304) (lf 3293443) (lf 3293443))) (node (node (lf 88521223348365) (lf 819738698689347608) (lf 88521223348365) (lf 88521223348365)) (node (lf 16912957620) (lf 117653516156992) (lf 16912957620) (lf 16912957620)) (node (lf 15906726091) (lf 7453376393276635529224) (lf 15906726091) (lf 15906726091)) (lf 3424567))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10537312397) (lf 1008889885857480728) (lf 10537312397) (lf 10537312397)) (node (lf 1564735) (lf 138546787221568) (lf 1564735) (lf 1564735)) (node (lf 16846250155) (lf 8707773004689676255240) (lf 16846250155) (lf 16846250155))) (node (node (lf 84122371432581) (lf 3244397) (lf 84122371432581) (lf 84122371432581)) (node (lf 125906229436549) (lf 963856087935975452) (lf 125906229436549) (lf 125906229436549)) (node (lf 59928551661581) (lf 14966390792) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846315731) (lf 129751768203276) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224996691971784716) (lf 1080953531236483100) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11745452199) (lf 102258876825640) (lf 11745452199) (lf 11745452199)) (node (lf 9224371956933029675210) (lf 105014367256612) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227619436) (lf 8560280132286187012132) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12282159251) (lf 8043465042451602014224) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669463) (lf 136347495530540) (lf 135802102669463) (lf 135802102669463)) (node (lf 1876069) (lf 7453115184498247565320) (lf 1876069) (lf 1876069)) (node (lf 3457287) (lf 8707755023276515573828) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (node (lf 1319063) (lf 810731500911099928) (lf 1319063) (lf 1319063)) (node (lf 1614019) (lf 1135020364117164108) (lf 1614019) (lf 1614019)) (node (lf 139104396091627) (lf 8707529812508821061644) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 88859811120682653817520134) (lf 1008892084880932892) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16107962574) (lf 909804096918732812) (lf 16107962574) (lf 16107962574)) (node (lf 16712130803) (lf 8560181044298291658772) (lf 16712130803) (lf 16712130803))) (node (node (lf 1204243) (lf 10939367468) (lf 1204243) (lf 1204243)) (node (lf 30240126951443) (lf 138546787221544) (lf 30240126951443) (lf 30240126951443)) (node (lf 12839366271999406604316) (lf 1062950674377728056) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 974959) (lf 11141021734) (lf 974959) (lf 974959))) (node (node (lf 84122774184073) (lf 1116971880478474256) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772715033) (lf 8264952088618760306734) (lf 31339772715033) (lf 31339772715033)) (node (lf 15369543845) (lf 666607519426314248) (lf 15369543845) (lf 15369543845)) (node (lf 3326229) (lf 13288505414) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074117765) (lf 3293523) (lf 11074117765) (lf 11074117765)) (node (lf 2214797329) (lf 1134990677303099416) (lf 2214797329) (lf 2214797329)) (node (lf 963883583311200390) (lf 8855401038958056620110) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194319) (lf 747674511742386188) (lf 16175194319) (lf 16175194319))) (node (node (lf 42334217707533) (lf 3359103) (lf 42334217707533) (lf 42334217707533)) (node (lf 57727112224777) (lf 8855446047466539712540) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832787605) (lf 801722103908155412) (lf 14832787605) (lf 14832787605)) (node (lf 13872528070710259417144) (lf 7231889378995314442276) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 29139004497941) (lf 1008905283517022260) (lf 29139004497941) (lf 29139004497941)) (node (lf 8929061900174174208146) (lf 1117024657037197352) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1843423) (lf 14966898758) (lf 1843423) (lf 1843423)) (node (lf 1958079) (lf 101167015591986) (lf 1958079) (lf 1958079))) (node (node (lf 6107144219) (lf 837748699823554576) (lf 6107144219) (lf 6107144219)) (node (lf 136901614280857) (lf 1008905279020564532) (lf 136901614280857) (lf 136901614280857)) (node (lf 15503777959) (lf 7748380183268449107976) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 15570206824) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3342685) (lf 13355786375) (lf 13355786375)) (node (lf 417827) (lf 810733698323644444) (lf 417827) (lf 417827)) (node (lf 99740291179273090748661770) (lf 1564767) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194345) (lf 8707691942095406694412) (lf 16175194345) (lf 16175194345))) (node (node (lf 3154255887) (lf 927831143100301328) (lf 3154255887) (lf 3154255887)) (node (lf 1053944579064422562) (lf 819754091852234792) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1108007568553951382) (lf 860285396368900132) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255266875) (lf 107763145932836) (lf 8255266875) (lf 8255266875))) (node (node (lf 10537312389) (lf 138549404860480) (lf 10537312389) (lf 10537312389)) (node (lf 12416622757) (lf 1116992771199516716) (lf 12416622757) (lf 12416622757)) (node (lf 942187) (lf 15570108511) (lf 942187) (lf 942187)) (node (lf 17249018097) (lf 8117450199120411656248) (lf 17249018097) (lf 17249018097))) (node (node (lf 51129237020685) (lf 702645107706527768) (lf 51129237020685) (lf 51129237020685)) (node (lf 16845856923) (lf 1135007169977516086) (lf 16845856923) (lf 16845856923)) (node (lf 136355549880550) (lf 97865662087176) (lf 136355549880550) (lf 136355549880550)) (lf 3326251)))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 1335429) (lf 1335429)) (node (lf 8117288054694580748428) (lf 783709901133545496) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516143) (lf 1080983764853276736) (lf 516143) (lf 516143)) (node (lf 62129722712141) (lf 127552476479496) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 83572078723204) (lf 3375473) (lf 83572078723204) (lf 83572078723204)) (node (lf 1026919682161262724) (lf 1116978477548273692) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1695823) (lf 105012488208392) (lf 1695823) (lf 1695823)) (node (lf 68727329415221) (lf 8707908114877520871436) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9731956877) (lf 10939367464) (lf 9731956877) (lf 9731956877)) (node (lf 16040452263) (lf 117653516058664) (lf 16040452263) (lf 16040452263)) (node (lf 1810525) (lf 1044928579018416170) (lf 1810525) (lf 1810525)) (node (lf 16980599021) (lf 1062939679798427684) (lf 16980599021) (lf 16980599021))) (node (node (lf 14429905047) (lf 6641530507245635469328) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651925158) (lf 981902372551442476) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7047258149) (lf 8707493781512778776584) (lf 7047258149) (lf 7047258149)) (node (lf 3260685) (lf 120959433146436) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630585349) (lf 3244363) (lf 4630585349) (lf 4630585349)) (node (lf 1269903) (lf 9150395792063801491480) (lf 1269903) (lf 1269903)) (node (lf 1613893) (lf 1117010363385823308) (lf 1613893) (lf 1613893)) (node (lf 131957302051044) (lf 7305649320498383061004) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 11476885643) (lf 3449251) (lf 11476885643) (lf 11476885643)) (node (lf 1035927981531652258) (lf 927827290380402716) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1728595) (lf 990868890211549196) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 129752305074196) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570453523) (lf 123156241842220) (lf 5570453523) (lf 5570453523)) (node (lf 32439284424723) (lf 1117005965339246632) (lf 32439284424723) (lf 32439284424723)) (node (lf 16980353243) (lf 945863686705791044) (lf 16980353243) (lf 16980353243)) (node (lf 115457138689183988937637950) (lf 8560118005998136262698) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 101715631349909) (lf 79169132527632) (lf 101715631349909) (lf 101715631349909)) (node (lf 35737953542169) (lf 819754092523339828) (lf 35737953542169) (lf 35737953542169)) (node (lf 7047274535) (lf 6789140484234552836104) (lf 7047274535) (lf 7047274535)) (node (lf 3473689) (lf 127556905664586) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221798021) (lf 3424599) (lf 13221798021) (lf 13221798021)) (node (lf 6509830161) (lf 1080947480969445400) (lf 6509830161) (lf 6509830161)) (node (lf 7047012421) (lf 8855446079352376918102) (lf 7047012421) (lf 7047012421)) (node (lf 8855513644349823500462) (lf 7453250294686092181516) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 81000834017453136196747268) (lf 3473791) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1400875) (lf 98959536521256) (lf 1400875) (lf 1400875)) (node (lf 14765670548) (lf 891794096455729172) (lf 14765670548) (lf 14765670548)) (node (lf 140754200477928) (lf 8560054952304818077732) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10182836931263069331460) (lf 927841589735833654) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 64324987412517) (lf 95661806960684) (lf 64324987412517) (lf 64324987412517)) (node (lf 1843297) (lf 13556768842) (lf 1843297) (lf 1843297)) (node (lf 8658067569) (lf 891810590539431986) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361555) (lf 1116971880478670864) (lf 10537361555) (lf 10537361555)) (node (lf 136351858475160) (lf 8265123228703135580212) (lf 136351858475160) (lf 136351858475160)) (node (lf 7584161893) (lf 8707610875103090622472) (lf 7584161893) (lf 7584161893)) (lf 3260709))) (node (node (node (lf 13355901063) (lf 3440993) (lf 13355901063) (lf 13355901063)) (node (lf 1466531) (lf 927827290380107804) (lf 1466531) (lf 1466531)) (node (lf 981897982089117834) (lf 860268901815189512) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17248952557) (lf 8117450174931155845132) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731956875) (lf 1134996725959720976) (lf 9731956875) (lf 9731956875)) (node (lf 24741897609229) (lf 963869282075574312) (lf 24741897609229) (lf 24741897609229)) (node (lf 51133398278219) (lf 909832139095752740) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 108862657576996) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237015) (lf 1008919577168183374) (lf 1237015) (lf 1237015)) (node (lf 828761849185206420) (lf 113254932676652) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1925349) (lf 1564788) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 111063023042616) (lf 3162371) (lf 3162371))) (node (node (lf 10478164980977407000588) (lf 8043483061248158040088) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 138001260044443) (lf 8265123229802647207990) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315742795) (lf 8117396129536604045320) (lf 7315742795) (lf 7315742795)) (lf 3408175)))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 778273) (lf 83567984345112) (lf 778273) (lf 778273)) (node (lf 1441187619047669792) (lf 1117015860944044096) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 62129722466349) (lf 8707854069482969071624) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 2885787659) (lf 3482023) (lf 2885787659) (lf 2885787659)) (node (lf 56628003282983) (lf 8264952078723155656732) (lf 56628003282983) (lf 56628003282983)) (node (lf 16040714443) (lf 860280996711710732) (lf 16040714443) (lf 16040714443)) (node (lf 13724936101522781798452) (lf 8560027921910960783380) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 88520417976457) (lf 131952334995496) (lf 88520417976457) (lf 88520417976457)) (node (lf 1425552) (lf 136347495432232) (lf 1425552) (lf 1425552)) (node (lf 68725718605901) (lf 105015306780722) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980484317) (lf 101166210285606) (lf 16980484317) (lf 16980484317))) (node (node (lf 31338296188949) (lf 9150287701274697891856) (lf 31338296188949) (lf 31338296188949)) (node (lf 1515577) (lf 1080983764853276716) (lf 1515577) (lf 1515577)) (node (lf 7852564549) (lf 6272559592575707807752) (lf 7852564549) (lf 7852564549)) (node (lf 3408145) (lf 8707854102468317904964) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483200005) (lf 3359055) (lf 2483200005) (lf 2483200005)) (node (lf 1564823) (lf 8264961083723387158552) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 1135026961187029068) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 8560027917512914272268) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 31338833174565) (lf 1080949679992700956) (lf 31338833174565) (lf 31338833174565)) (node (lf 12470512453668770955282) (lf 1062926485121916940) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577650871) (lf 6272640672762163413028) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161191059) (lf 95668450885678) (lf 14161191059) (lf 14161191059)) (node (lf 102816619602099) (lf 1080981565829988392) (lf 102816619602099) (lf 102816619602099)) (node (lf 15101304989) (lf 14966882372) (lf 15101304989) (lf 15101304989)) (node (lf 2105567) (lf 8707746001783609655338) (lf 2105567) (lf 2105567))) (node (node (lf 720660063086346376) (lf 1116971880478507024) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 66524279119897) (lf 98961147297844) (lf 66524279119897) (lf 66524279119897)) (node (lf 16040927463) (lf 7748371176069194350600) (lf 16040927463) (lf 16040927463)) (node (lf 3391773) (lf 8707854105766852788298) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3440987) (lf 2617319431) (lf 2617319431)) (node (lf 15100813469) (lf 8043708241229526974488) (lf 15100813469) (lf 15100813469)) (node (lf 1477237857080344584) (lf 9298167939321234718810) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 1657386792662171752) (lf 765688910251900940) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 702640716170477700) (lf 734170311808974864) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 58827831894059) (lf 113254932512808) (lf 58827831894059) (lf 58827831894059)) (node (lf 1761367) (lf 12819005460) (lf 1761367) (lf 1761367)) (node (lf 1153058410315186360) (lf 97867541135396) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 99516339626131) (lf 1008908582051905594) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325255864341) (lf 98960341893164) (lf 64325255864341) (lf 64325255864341)) (node (lf 12987084341976450695200) (lf 111063493148746) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034785) (lf 115460666966066) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550627475) (lf 1008885487811264528) (lf 12550627475) (lf 12550627475)) (node (lf 67623924949035) (lf 9150666023434607001652) (lf 67623924949035) (lf 67623924949035)) (node (lf 8121032745) (lf 7305676339897124077576) (lf 8121032745) (lf 8121032745)) (lf 3211559))) (node (node (node (lf 1140924423) (lf 3539297) (lf 1140924423) (lf 1140924423)) (node (lf 55528357437477) (lf 1080949679992406044) (lf 55528357437477) (lf 55528357437477)) (node (lf 51132458688581) (lf 882810539452432392) (lf 51132458688581) (lf 51132458688581)) (node (lf 2105585) (lf 8560181039900245147660) (lf 2105585) (lf 2105585))) (node (node (lf 11745222795) (lf 819744752580083736) (lf 11745222795) (lf 11745222795)) (node (lf 1351104630041640972) (lf 1135006070465789992) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 104576584825608357357895706) (lf 12819136548) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250203) (lf 111061680865316) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838675991) (lf 1080983768276009050) (lf 5838675991) (lf 5838675991)) (node (lf 65424633258023) (lf 131948912050220) (lf 65424633258023) (lf 65424633258023)) (node (lf 1925351) (lf 129755190820972) (lf 1925351) (lf 1925351)) (node (lf 3252619) (lf 120958627840056) (lf 3252619) (lf 3252619))) (node (node (lf 10537361549) (lf 9297861658262689251352) (lf 10537361549) (lf 10537361549)) (node (lf 16980074653) (lf 1116994970222854202) (lf 16980074653) (lf 16980074653)) (node (lf 7181262891) (lf 107761266884616) (lf 7181262891) (lf 7181262891)) (lf 3309875)))) (node (node (node (node (lf 1597579) (lf 3293509) (lf 1597579) (lf 1597579)) (node (lf 778263) (lf 1080947480969183256) (lf 778263) (lf 778263)) (node (lf 565315) (lf 1135043453861691456) (lf 565315) (lf 565315)) (node (lf 110016382146554406048989228) (lf 6272559594774731063308) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 2885902347) (lf 3228021) (lf 2885902347) (lf 2885902347)) (node (lf 56628540203047) (lf 9150404801462079504412) (lf 56628540203047) (lf 56628540203047)) (node (lf 16175079631) (lf 882810539720867852) (lf 16175079631) (lf 16175079631)) (node (lf 8121147479) (lf 7305712375291212873748) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715085) (lf 98960543219756) (lf 10805715085) (lf 10805715085)) (node (lf 16107552912) (lf 119852807847976) (lf 16107552912) (lf 16107552912)) (node (lf 53332555702301) (lf 12348809272) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056879) (lf 107763280150566) (lf 1056879) (lf 1056879))) (node (node (lf 10330428900450345598996) (lf 79169132494864) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524279136309) (lf 1117024657037197356) (lf 66524279136309) (lf 66524279136309)) (node (lf 15638241477) (lf 7453151213295266594824) (lf 15638241477) (lf 15638241477)) (node (lf 3522833) (lf 8707809067571555745862) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10000343173) (lf 3539279) (lf 10000343173) (lf 10000343173)) (node (lf 2214830105) (lf 981868287690801176) (lf 2214830105) (lf 2214830105)) (node (lf 47834057990151) (lf 1117024657037197388) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449927727) (lf 7748380185467472363532) (lf 7449927727) (lf 7449927727))) (node (node (lf 15944059559941) (lf 3416479) (lf 15944059559941) (lf 15944059559941)) (node (lf 57728185999399) (lf 8855401011470265925660) (lf 57728185999399) (lf 57728185999399)) (node (lf 16309248211) (lf 747678908379611156) (lf 16309248211) (lf 16309248211)) (node (lf 66528306077753) (lf 8117315080136474017828) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161240211) (lf 1080959579020197934) (lf 14161240211) (lf 14161240211)) (node (lf 102816619585683) (lf 1135026961187029032) (lf 102816619585683) (lf 102816619585683)) (node (lf 794719) (lf 1062957271447494724) (lf 794719) (lf 794719)) (node (lf 2056383) (lf 127554758180906) (lf 2056383) (lf 2056383))) (node (node (lf 828750302635262088) (lf 9150395787665754980368) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 66524279021593) (lf 1008905279020466228) (lf 66524279021593) (lf 66524279021593)) (node (lf 16040911047) (lf 8707601867903835865096) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 8707908153360427843666) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79187223900077411688054791) (lf 3178845) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1008894837687255184) (lf 9150593950447406153752) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 50033081294923) (lf 9298276037806919712880) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507192107241) (lf 7453313345080875483148) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 85771571798148) (lf 783715955024183312) (lf 85771571798148) (lf 85771571798148)) (node (lf 102816082649227) (lf 136347495268392) (lf 102816082649227) (lf 102816082649227)) (node (lf 118211661586583) (lf 1062954525352886292) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615723) (lf 8560118002699601379364) (lf 8389615723) (lf 8389615723))) (node (node (lf 10537345173) (lf 119857706909760) (lf 10537345173) (lf 10537345173)) (node (lf 101716973740181) (lf 1116991671687872556) (lf 101716973740181) (lf 101716973740181)) (node (lf 1153045214564941984) (lf 115461539659858) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657838145) (lf 11946328114) (lf 8657838145) (lf 8657838145))) (node (node (lf 8043618171440365453450) (lf 8855401004873196158992) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12550824091) (lf 100060658925622) (lf 12550824091) (lf 12550824091)) (node (lf 1117024664621465828) (lf 8560054936911655288840) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3522857))) (node (node (node (lf 2751602697) (lf 3309923) (lf 2751602697) (lf 2751602697)) (node (lf 88255274414894044227608610) (lf 819740897712635932) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 51132458688525) (lf 945860934235734024) (lf 51132458688525) (lf 51132458688525)) (node (lf 7852679219) (lf 8560199054298754662412) (lf 7852679219) (lf 7852679219))) (node (node (lf 7600842263877932630150) (lf 783715955829489692) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1433647) (lf 1008906378532012072) (lf 1433647) (lf 1433647)) (node (lf 138003542139083) (lf 1044940127917113380) (lf 138003542139083) (lf 138003542139083)) (node (lf 2072701) (lf 8707809048879858073636) (lf 2072701) (lf 2072701))) (node (node (lf 10268893331) (lf 684626311150501904) (lf 10268893331) (lf 10268893331)) (node (lf 101717107957911) (lf 117653516156972) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990891) (lf 6272523563778688778248) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 8707854095871248138296) (lf 3318163) (lf 3318163))) (node (node (lf 10805813397) (lf 83567179005976) (lf 10805813397) (lf 10805813397)) (node (lf 138550948823196) (lf 119852807848000) (lf 138550948823196) (lf 138550948823196)) (node (lf 15906726059) (lf 108860778528776) (lf 15906726059) (lf 15906726059)) (lf 3506487))))))
set_option maxRecDepth 524288 in
private def p28333 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40dc796505d82ae3b6c01d82611ff63df42c385750ae60094831881d103e1dec3bf87a30fa24194796903705060d6482e5065807641840938d1d1a420bbc730810d02323a9406a835903c20532830c261050a40ac82ec34f1d4a04d47a341579ff615d402085a51ef6169c7b2858702ae3984243803520ba418c8308288a0c7107c21850618696169c7b285a51ef6121c2ba8573008200940938f7d0b0e15bc40c881b0ee21ddc3f9888706c23d1c133867f066a0f4c1758f2d0be20bcc30f505f8ae615b4227844b1ed54176328905b82460c820abcffb0aea15cc020802502360354144808902ae3f9c828c253037141261758f2c821b045c1038131021a03527fdc5750012412482885a71eca00e47fd8ea4a0a3412476d803320a2398282cc06300c2002408b83e30479415e40d9055914e221a824d04900ca3c5c1408f6500ce414e2278f6aa0a3018c03080091a3a348482841178402045c06a50518232035410081f704790a061318f7d0b0e15d42b785a70b463b6c7bd82bb05020a0c1789045869e4114796504980ce3dac2278f652092413e2d38edaa093005402980671ed6113c7b285a31ef61f243b888790fc21f540328f1704c616b421080091efa161c2ba857105760a9c1b890491e5a17c4178856b0cfe3d1c1a483d305ba025c730904d82320362825c5750ade0ba2824c56f0aea019c7b585ad00ca3c5c3e487710faa014c13182bb054a0bfc1745039a0721f82823c25307f5411617583dd1e8d40de2ba856d057640da820c479090e40f67b780a91cc140c642288a1204e1a5c3828f76905b167c7bc82610b0e15d42b985710ada3474690902b1faa0a1475282c705760d2c02681351bda3c5c1a3834500ca0e2415883df004a03dc11e81ff035a05b23d5cedb05ea18340198f7d04c2161c2ba8571083e10bc24385a9105a1eac81582851e8e3a941a58135068e0f4c1ee8f2d012e17c416e87e10ee22064218482d890e107c2c387d10efe207c21847ab84ce161c2d08edb1efa0bd41a7828488771adc0c78390803f007c7b780b301523cb4730843b0d1f0bcc1778f7b0b4a3b6a21dc01f1ede40f440f877f0fa2206c3bb878d015239843d58587012a40c4066401f8f56107c2c3856d012a007c00990411032206c40f87710eee1dfc4168879110e1f448228f790b42167476d8f7b1efa098481785ef0c460a14233868f091e15ac224843b1ed54116009800b08aa37b4821c12301191eae68e8d21006a00e40178e611d4a37b405287aaa083107c81fc587086140f620f85870152398401a8430a07720b481cc8b7103140de78b9035860e0ac2818c0a91cc200d40598f2d04ca15b400f801320620a0476d85a11ef2113c819cf6b092a1122818c1010026002c03f808d1bd940be17882f51e5a029c73048b98b463dec2d38edb012a40bc75290311cc2120417a85a31ef617bc2118f7d0b0e132c2648f771eea1c14277900d117211a2818c5a71db640bc75285a31ef617bc21182610b3e3de42c380951a3a348405280a70f563cb46f682f1005a0b1c26584c905023ddc7ba87c908fa13bc3b8882d08d140be2d18f7b0bde108c7be8587012a098468d8d1f006e0d648178e61014e3cb4178902b0f921f343e787710eee1dec3b787e1105a221c3d182dd206211f47bb84c520463dd40e2812b00a940c62f7842308ce187c2478651024212aa817c5a31ef617bc04a82f520351eae009800b0146046c0458785835a069c11e47838b2e00e42184055829a052c003823f02e607b43da87b70f0a1e0c3e087ab044601540d1502d82560532815c59906b20a12814c6b7031e139a813c4ed09f23dd4812c4250cfa04ac25b502384c213147be8f7506b204ac1429021829a407e3e7901d911a1e8a80dc5950066098421184811efa0d6414287c90f9a1dc43bb882d0f1a221c23380cd2033187c24781010ca212aa3c5c82d116e1e2a80bc049086940560bb869f2027068c36387b110ea22ca808c40d02ea1a841bd86c70ff22324454500b8dde142a049c5a105150246049800901211896215900a8c4316f41c1806d0565158631285610c41403e098823d035205b2806c5ef08fa188a805c609016611c2804c0a702670c1c1744131826604c411e50078a9a193424e500583060f040da482590d22092447c8c9111d400e45b882ca00322dc3f04fff830a08f27fec77b1089220e2d3828c8eeb1dd44414ffb86da0a227fcc59f1fe11fd63bd87f486d709a41b582889fef168414648b9905a22dc44247d791721f5a7fac6750bc53fce13482889fe3109c21a428d84d20a327f7c8b70fa91f8e45387e2852309a41484fed82163fae438879b912e1e6a31ac25501a6083a0c4c189031a0092318c6350ade18c27f4c18b030e0092284c54901ea03c401284c10a16142430284709fcf06040bf80249fcb1bbc0ea850a9fc7039c0844fe180e20aca7efc40908393f761af813506893dc67b883b107320eb45814f719ee22f941cd8b169ee30e7c1da8af89ec73d8c7b3847b1ee13d8e23f84851ec53f6e129818303793f660e881d508e53dce7ec8f73090e3d8a7ecc48108f63da27ebc44f08aa37fa7eac26105013f4e7e98fd5005200b470e4fd59fa6364c0198d789fa700ac01880371af53f467e88e87090a3f0a7e8c48709063a0a7e7c2510835) (q (ReplayFast.packedGroup 6 0xde27e7c4091f9d0ac61358071061e0ac2811c0a908dd406e0ea81d108dd3fee4058fe191921fb27bac86d0f6f22fc3db4d1f830a06f206fc6ed0dd6161206dc0db0016037a45cc26b0561221e054847090e709ac7f0482d8436041a3f0c1c709ed1f5605484728f5717f431747a390261dfe43a88728ef716843bbc04705191dc637481cd07b11a3e32187488d1b151c29b855e8b0f152420886fb0e9110d6026843485031a2c0a0834482af0d44094814c82670ee41d38bde822f163c14140558236023200fc5710aea161c00f8f790b4216742cf8edb1ef63d947be826100761eac730828100aa40ac14290611d4a0d2c1a78157008a081c7a38819068e1dc41e983dd0fc23cb42f882dd012a037202ac01f1ef2168476d859d1ef6167c7b2828100aa1eac73085750ae615bc68e8d2105e240bc09990491e5a3c5c17483e305720c246f6803d022e416408c823d1fce0222140c01f1ef2167c7b285a10b3a3dec3d58e610502007c7bc87d10efe207c346428188f2120c7b78f77041a410400f8f790b3e3d942d0859d1ef61eac73082811bda00f408d80d68d1b167c7b285a1083e3b6c01d903e8503007c7bc859f1eca15cc2b784510d1d055e00f8f790b3e3d942d0859d1ef61eac730841f1db600ec7be85870aea15cc2b8834b06b20d3c7528f47026a0114103834502da060c2189041004a035c042811f0379015600f8f790b3e3d942d08edb007609847be859d1ef6161c2ba856f1faa0a0c178902f2089007e00f8ded09ba168c7bd81570b463dec00f8ded00aa3c5c02b85af1ff63b6c1638261105a15d42b782f1205e3cb414082e90f920bfc3b887d50549055e00f8ded00aa3c5c02b85af0b923fec76d82c704c21b5441681571ede3df42c385750ae23f543e487710faa21e4153903706e219fc8338f47068a0d241fa8adf0d1a2b8202ac01f1bda20b40ab8f6f20663cb40508ffb1db60b1c2c390310b463dec0998fd50f9e1dec3d187cd0eee221c3e4877110821dbc2f78f7d086622e402a86230902398468dc12101b101562f782610846346c68f87051eee13142658f751d4a19f4095902320360d6402a81c7096d40ce81881571ede15d42b7830711720ba2099c5750ade0bc481781331e5940c600f84dd1bd9409e33884aa9ff7007c6f685a709b91b6637887488dab1b6439986d4905b00bc016904f1ec91a3e7b5849508e115a63b1871882af055c00f8ded0ae615bc23884950acb114c7b544dfa0aa1f320abc01f1bda055c26ec4551ec9055e00f8ded0152398401480b31e5a1a3c13280131efa161c2b9856d0b4e168c76d8f7b058e17c47ea87c90f9a1dc43bb8879110e04347bb84c51eea109433e856b0b5a40ca086c7050912188a00fcf7d0aea15cc2b8856d1a3a0434009801b012a055c2b285670ad219f433f8f751e8e007c7b285a70b463b6c7bd902f204e3dbc05980a91e5a3984019882d0f921dc43ea87e105ba3fec1e98f1706920aec1b882a700ba3dac22584df09ba0e4a813c10d003e22e47b2401f821a40c47bb9027003d40c60ab90311ede3df433e8f7509f215cc2b7846d092a414a818c10d20623984005820d0232037a818c10d08f6007a813c48508ee40f20abd02702ae3dec2d18f65021a40c473084851eee417633890358e2e18c2818c00b015204647b780df08ee08347bb502782ae3dec2d18f65003e04320abc10d02ae3b6c2d38f652082007a0abc60d021a172413885a91172172430682710b5204348178f7d0b0e3dbc0548e610066055c78b8ffb0fc21dc43e4882d20ca0d3c7a34ffb821a3dbc0598f2d0be240bc1308095002615d42b682db05fe0ac20abc10d0152398401980b31e5a17c481782610026161c2b9856d0b5e0aec7ea87c90ee221e42b58421206504367be85870aea15cc2b78ffb02ae3b6c130905d204e3d942d180431ef600940868ea5006e419c81a8f170b5e0a043e487cf0ee21dec43c9031206f108c2f7856aa06b3df47fd85750ae6055c76d905d204e3d94021802520ce043475280370b463dec13085870ade15b481a903705623cb417f85f105e20a143e487cf0ee21dec3f082db014240c68188f6ea0cf19f433f8f7502823d1a82fc7050d2d40d60ab8edb021a3a9401b8f7d1ff64174130858705061f243b888790fc21f3c3bd85750ae6409c7b28043004a168c7bd856d1a4240d479685f105e2417c7b78423014215ac16d85ad05fe3dac15a844b097a40a282fc5870ae615bc818d03108e540d67fd85750ada40d2086cf7d1ff6055c76d905d0aea15cc8138f650086009409a8f470cfe161c2d18f7b20be0432824c5750ade0bc4824410d9a3a3484832810d1cc14196130803305ea0a1282fc7cf0ef6228434b870509963dda82ec5750ae60d641a78ea51e8e00fc09a8024a04f41747be85730ade41943e487711082417c01e803f1cc23a9423d84851ede3ddc8138472a0bf41943e7877b0f4641740ab8edb00763fec2ba85730ada0094093905f1d4a052c22781931ed6022c224811b092a398423d8f6ea0bf049c3e487711082107c7be8135026e3d1c7ba867f096a135c82f506582ae3b6c01d82611ff6161c1418285206e3cb41778e61209b00f4826505d82ae3b6c01d841f04c23fec7be858720ba00f401f8e611d4a0d643c1881f0efe1f44815828305de) (ReplayFast.packedGroup 6 0x28e6135908c8a1303bc28448d384d6421a422c355108910ae215902e91a30eac80848cf8b22417a086c591021923362a3909e919712047cb48c9890e41c2347c6ed0d1d22fe207907a917b27f451c48b788124102457c26120d110c620f8430914f0bd481f48978072416243ac5f71f351f862a087e090d300dc815411784c2045a0abc03902ad015601e805490b709b4804427d84c209f2181c40f06050b6e13282da88d7108c2354817849a3f8a1bdc40d06f50a9e13182a6854b098c1524305881e0c12233c42308cd0a0e130828284ff098413f428584c20a1219ac2670669106e204841a8833102420c44178812105a25ac4250969110e21084428967109425944f78a8213da248c545092113ce2a084f2902b205c40a4801902e20023efc8170fbd1ece40b87b28f3f205c3cf422390ea088a3dec8750f7920d643a8834907b21d441e482b90ea216a3cec8750f39202643a882a8f6321d43d840079012001a3e9c8090fa51e4e40487928efb21a43be486590d221923c8c8690f21211e434884680bf225c02f4895912e225241dc89710751fae44b87ea8fb7225c3ed484f915e213a414c8af1051228645f88bc90ab22fc42a4805917e20123f4c8bf0fd121ee464887a8f0323243c048539192214a425c8c9109520de46488369007232440147f991921fe2446c88d1141218e446886290c3229c430482f914e20ba3c6c8a70f191f1e45b87c68edf22dc3b74841916e2102397c8cf0e5d231e469872e9103232c397487f91a21cba43ec8cd0e5d21ee463872e8ad721f42b5487990f615aa3e3c8790ad51f16440856a8f8321fc2b542238f8e088a3c3c7c504451e063e0822280bf1e1c02f40078f02001a3bec77d000d1de63bc80068ee71dcc003476f8ede001a1ecc40b07b10f6e20583da89eb150427a44d98a86136226dc54309b5124e2a2849288cb108c2324469884611a2231c42308c512de21284b68aab14fc2aa45518a7e15422a9c53f0aa5429e13690a6a01715248054be58a8e2f92842c26b210941ce2a59072851309a414450b5849e155a7e7c75f1f9d41b62fb906ca03710ac80d50238856408a3eac42b0fa91e0e20f8782a0cb1654832468d84ae1a323b8c40b0ee1024e1348092910f10ac4434435884e10d280bc427202d3f962998fe486d7012c1b54313882a0c4a145c269051512762a6849c85cb09b417242e984da0ba2173c26d05cd141e2a4850688eb10ac23a446f885611ba236c42b08d93f761378fdc871f104c1c7439388260e4a1cac41307290fc620883f0856709ac15942af84d60aba15ac26b05690bae13682ea868309bc1a0434584de0d12261c42d09850ab613582ac889710a422544eb8a9613aa274c54b09d1139e2a584e6871b104c1c6439188260e421a4c26f06910d0e1378342868f09bc1a342ed84da0bb2226c429089911262148448888b10a422244478852111a238c42b08e111ce215847289c7152c27144e58a9613922afc5470abd142e2a4850a8a1b15242864fd988563f62859c5a50eed3e8e1368fa2851f09a414750298a9640a2140c26f050110ee209843aa16301247fc462184d61882857c86f0f5b22bc3d650ad97aa14745e450ab82be06da158c5c705611f0e3e18222a15307d411e47d9915e1f62428c87510a11ff645787fca14f0c2405582e8a14b1e9445150a38c4e18a42c250a181f603dc012509f8a6a157a84ec59d0bc9426e122887703d61efe40b87bea133094484545598a7e156284bc5bd0bc9425632286430b09424e2098183071928ce43788ad915e22b24feca33212627fc1d289fca1270ef41d58af894670efc1d483bb1465424601f8088a0a7169c829508f86661fcc40c4b038e661cec38c4a39960628e2846c7630d1e420c2c2508b8a7e1d7c2aa87a31fbd42262a3825b0eca157a0dac225045a06d25f2c25b0abd1f9e40487e696072f941dc83a316052f9658b83a717c928e651c8a0b07422912843d083210b019415950838b8a17043a4433384ce0cca840c25303691a3e3b1868ea0ff1694146478990d21e2283ec2590379223e13585bd055d1fb644787eca0f7039c1824fa38c1202cc17547098e9a1a4438442d984ca025c16c42dd84ca025c16e4f859f463e442298f849f4711542288fa29cfb39840cc8e229cdf2f5c5e8904917b139ae7358e7d1cde11e47464e7d9cd639f423b8e729cfb11f4735ce811cfa120c7355079809605b283bc73b0e621b5a83acc351882144c61c5073830a139a7cbc47f08f63e5a838c035086141be112822d036d41b613280a105b910c62c98430903f21a440f506b844a08b40de428f8b4e013c1475069825600dc1ac902b203f407c0a547a590d21e92833c6730cce1d22144c047051121162cc8261108a210444688b70f9e22741419061877e1a5282cc41f090a079c3c1815710421e9e40487a6a0a7013c146504f8aee15e437e48738b8e21ca824c74f0dc2184c28b870b0cb2411645e88bf112110763a8840904a21072820c7530835155e29f875b0aad40fe2ca85f104ca025c83282db207b40043e450378fe61e82819c0df0ec21d22818c6cb0d9a1d22817c313015a03f42384f9b81420b6a3f9c8b70fe53bb677686150c2e30f2776cb830c262e720dfc1bf0b3216547cd41bf9dd6164477641bb8376089c0df4379881a))) (q (q (ReplayFast.packedGroup 6 0x13ae0c784ea9f6f092c0d14f8b8d3e1b0a09fce6b11963e2c2438fb6827704fc09d823ca2f73ec4743847b1f252e8e30b861317452b1628e851f0a222b128bcca230c26287a531c61714c545de25c84e29fa33f447c751758eae44061259100a2e709243a983af083545c620881d3047945be03e913ea24b0f6c7ef880510193fee7fd8302a1eb094487a4fe38dd22bd22f4c5230c261d3c12291251fc642aa2f3c5e70ada17a2416c2410f3a1ef4416516da24a3fac083516b889612720aac15502c600923c3c787020d42a612790a9021145a601e80d4a2c312e427341d9a2c207641a042a780ae0a9a8b3c07d0345458614091610685459630382eaa2c7091489247ff83461ec43ff51618d12142a41dc83b10e1457e0e78159041d45761928770a2b704d41a05159831e13a2463c18509d1200640088c6a1571d448555157843a04228aac01502d9454e3a782410c2a030c834510da21a20e27f1c8710e4a3f8a8a8c40b10061e041ec816f06460e428a7c03f20f600928a6d07b0111452e3d6880f083545262e1844aa28f060c0dc51458eca42b2825cff30516002c825512ba25612428a1c85510d91fd67ef81ed0f7a204a3bcc0e9020d05c60b9817106661fd43bc5141839e0744012513f82ea068a1c4c23d07120c4a3c3c79b0f0d42fe2ea807f217d222e2ac90af0349188e21b8492819f033c3118793111544f63a99112a2771abc3a4513988be44de32084908d0b1a143a451358c820c0a899c04b052144c63ba87caa25f19fc3e3512d8eca2332895d0c7020d44a60738106a24f1d0418951258a42448e3a88554a243071488fc6e307b544762ff82e69fff152c7ff511b8ea644667ef870b222f22844065115905613d2889c24d018e2f22888c15b02a20092887c6370925443642784daa21701f4084510982be06ea883c24f00fa44062ac90af03452ed63ae8bb4a1fb1eb43cc50fb8fa62082868c07d021642a67f58558a117117c27b4fdb883639be84381a29ca33fa41c94bd981da124a5ebc2430a42422a5eac6a517a305f426d4bcd83060e425e5c04501ad2f267ef8bc39dba041a5dad1031763433c32c47c38f6e1f0a5d4c7bf11892d7e0e686e907b50be672882f51e81044e08982f88f771eec0834af5839a13da54cc229046a06da4dfc183072522fe3a8851d0c3642aa20ec21107b5044e0898af50ed6107454c8bc30ed6151c252849f179226fc5e5807f049a03a408487950f363f8441b8811082e3f7c1d082b70e3e2ec445f84910926104c5d4845f087219245e88bcd0dde1adc3a44a9997b2044c57a84a5093e26fc5e5807f01d22f0c3a9824d21f928be76e8fde929705dc0d149498ea63f7a39bc1d50a191c3603f81088dbf171c22546dd838e146c37084f68227044c17cd0fb17a9044e5e482f90e962f5c57a876517b22f0c3098113137e09347ef88110cab22542e5c5d50cad044e57a8bd705f21d2c39b873917921d942e58bc317b2184c2ea86571136205487f841904920e5c1d08a2f1762060c12b8fdb0372044c85445cb97862f64309894b12922a642919103101a204445088950e1a1c2c39286df0dba172c32a489184a6057c10747b38436197617783da891b1ecc42e42f9891a197417c8a988cbb2bd45eb85d517922f0c8818811112a434432bc65d0e3e195a246caf517ae17545e48bd90e9e184c32e88990efe12345ea851d220112365e48af517ae17545ec86130e9e197444c877f106a2244450848d1532095c5af870b0e4a39bc296855e96bf143c2af448d97ae2f64309874f0a461c2c36d87250dc639bc5da81dd16be0324246845d0a1a14a45ea9105848a1552881c24321fd44062aa8251178543fe3ae8fdea1fb3f7c0848edd8f3a204a20ec41d1dba0be65e1853921f22f5217bc2510ebe3f7c40687e905ee0be4244908aa1f72f0c87cc25121ef1d7c7ef90f190261dfc2ac50e58a9612e47f245398a7243623f5cfdf05fa1fac4084edd95323b745ea90e521e143d63af8fdea1e71dbc3d0814aa1e32a6476e8bd5048a422c5e150ef8376060c1e550ed81d21242875c79b021143a644a865aa1cf07140f650e58a3e2f22871c0a901b9434630b8b5e9dbb434476e50e18dde143286fc63921bb10e424950d184b6157c29a841ca19f205444d4edd95322bd45178edd21ba26fc03d823f17864344409879d219d437628790db84ba157a76eca2f083a2bd485689bf00f62f0c1e883b90a6a37bc8088edca1a30ee420b50ad84ba233220ecbd9083a434485650d984ae157a843c7b1102510765ec8bc30ea643445ea8251210e107286bc43908b1435683d808ca1a714dc10750d18d1a1012867c10b018a2f22866c5d50c72196a865c55521931dfc44c505fa0be0422863c8370f2943160918090a187190418250c18b7a421285fc10920be196a85ec1ed02161eee3cd87baa1773ff440e50b98dc213d285bc235037942ae2aa909f8e162284436508d8836421e409877f0aa91f9e3f387c49fdb093c0638fed0aa941ee030806304791f063be87c0905b20b40f65071844621fa834c1070cb2417e3cf889aa0b3004c04445cb8b161a542e5888d0ad5410628784d4a07f094c855502f8dc21f82815c0e9021140460208ff2a01314842aa4fe3912a19627cdc80307b13e5e0a0868b068d230646087ad0345) (ReplayFast.packedGroup 6 0x19b43174c7f98fe339c64e4c7f98fe32761b18cba98ff15fc8ea8cf30cfa0d2c63f88a30d2e1bfc64e4c7f8cfa31fa64ec4110e0a32368ee8cfa99174754208841322b610441fd820d09a531fe423881f096e1e0c27684790faa33ba63ac41108260d848da4c6f8822104c1b2915a8b1b02742c6858b0b2e34ec676877b193d163604e8d410b1a341c65c877b1ae9027604e859b18c716646a0409d813a47aa630c00d003603623dac5f10c3d19ee00980d88c1f00f48f742ed801a088e00d80d6832f1f4440f9062813b183c04e81211921027615a809d056e0404111803b0c1e0d4c14187d10f9e1e943c4888d1a1232ac0cb82b50076040415b835305061f443c48d091a55065e8ea811918fe04ac33e902d02961a540cb91d50646104420983ab077a2f6c0e284d30a1e07b43da880307b2464c33d8696813b088c01d860f05da4754630812118c632a46488cb906b202741414c61856a0ae46308c91023231ba630c2b5007647541318c611962318c6548c9d18ea32e41ac809d10d131d62088413082a0c643368cb505e2325c1ad8c6585ca006c1a04c61856a0ae46958359056a0ae401d91d50fc20a1408c8c61013a31fa3f0d1bf056a0ae420a81190632322c63a866d05e23232111c60f05da475415a8d3b18ca327c6978ccb006e1f848d78d411abe027414182b91a31027633e812b084a0ad413184070f921f443e788410f4a223425a84b7205a052c34a86970d3e05dc370851b038e08fc3a686c7202a22cc02b882b04461dbc04e84f69abf040401b8c9f056a0adc14187d10f12342468cc11918ed342602b819901051f861ac8d408eeb1054336831c8c1f1044209836322b517662b8857f0c651236208841524190bb615a82630822104c15d85af1a12107c01d82ed18f6456c33c834b06be045c3e487d10f9e1f2c3e3881f111a1dd42468cb908c23272246c5c923d247dc15a85af0bb2418c34a860f1aed118635f869485db335c684803b083e0ad42d782bb23aa098c17681170f921f443e787a5103e223468c878308aa3564420812b0cfa40b40a587c7096a12dc34a8697047e05dc23086e10a321f8435f848d0345346665c8d19237e344268cc03b056a0aec08b92130fa21e9415a85af0822104c095814d03c234641a48d57801a006c09080d69a57046c6474d198cf23462176cd0900760ad42d782bb23aa1044209841506960d641a08343024e006c33c857f05da32e46888d5f1a323f5417883fd1aee1c5c2694d19883e0ad413187c910821f1c25b85f10bee13b46bb91f31aad342620884131a120d2c8ad8d4106b2332a684d1d51a5e109464f82b50b5e0aec131841108261054684834122b60d0c093801b199619e42bf803705da045c68587c910821f1c25b85f10bee13b469e91f31a55342615a82bb1a12045c01b83631995342615a82bb0b5e1f2c3ba8c9f1a32176432881211a1134666a086bf06b6346290bc7fd0f31485617a8fd4821b17c4086520989de11a226fc4df0c3d342620a831c994b169c3bb488f992e482465242b59a12223c15a5213a3aa357a673c1290256339c8ea8cf2a0db0d5414147e78bee1f9c83640bd817a1dba908c3ab077a2d828fdc009051947d617391f505c90ad68fd82b51a1144c62bb862a9a5315b42bb862e98f71044209813506910ad615a8c7b1a5234ec8d6845318ed352689885d898f7352422a8c7a9a930ad46a4520f8c221f1a6a4cd49235a1144645520d814e0bb2905c097019931ee15a844f235a31ea904c411082a481e30480b305d92146428887ea3f734248fd8415082615b415752058bee119a901c57708e147ee68491fb1fe148068f48d6aa3fb1ce4209874323f947fe1ec906ca3fb1b3c1e751fb8826105400482aca3f31df43e842b5882610542e38071056947de68e8d6f0d7e3592447c413082a223a8fac57700260ad28f9c5fd0fa947c62d18434a3df022c8f6c01301ad47ae20a8316a3d3105433891e782420c728f2c675094d478e24a8624a3c3019c22551df8e2e47761068400a3b31f443e787a5111a47628edc66d0c6147660a686970dfe47628e7c1e1239d47660f084110801475e1fc8a80a3ab104420991d382821a2c1a451d180863fc28e7c6ff080147363368318a3971e3406651af882a46ba8dfc411082a46fa8e4c2e705ca471e2b7800b051944765bc83a316cd42960908316a0c3104420a911c8fef19fc09490a506661fdc3f987a5113a41840a550a5874e0ea40a590a50d29471610383fa8f1b1e343e651c388220ff28e0c71707fd46fe05382e4a37b1a0409784b4a3770a148dcc695236f22343e751b586860d042b8800d052146ce0918316a3631ce43a186d2a35f19d418f51ad8826105403282aca3571d745e4c24d17911a163448684a353096c0c2855f0e6613a289bc0ed226d469e0c281b6a34b092c0cf87ad10de15628d1c1dd0df6142a8d0c7610da5467e3b486d2a33b03bc0788024a33714dc3b490d8a33307440e79197810e021401251959dba106a0e1c0bd038607b28c9c1c50dc60f628c8c6b50729463e3af918d849e15628c5c6a502fa0dea8c4c1770d3e13628c3c6c70e4e194a19ccfe9004a0ce41c851818c721962776d1811dda2e628c2c8032241460e1d581750d420dea8c0ceed18ba186c61c517f8ba22d028bec5d11695)) (q (ReplayFast.packedGroup 6 0xeac2a087030346017c8c287a8825b326c2cc80bb06a2099c2f5867d004e10940968869115e1f243e887cf0fe621043e387a5111a0ccc25a902d0d2e1a541d5817303ca1d342d69014825b326c05d835100860bbc7088c9b01d6010c01385ff1bb2324c82e8ddc817702ec423859906b2013c021812d0c7e03ac2bb85eb0cfa10cc0138425109222943e284b50d2a1aec0b985ad088215ac43482ef0bca38642ff8dde8ad715dc3e4876f0132381c84e8e0482e700242bb84d70896010c6ff40bb804e211c2cc8359009e010c096863f0bd619f421287a70fa640b40a58869050607940f382ef0176001c0b986a30ad622347fe86970d2a12dc370874d077e230438546a38aee10cc0218009053a1a8c39788810bfe1f2c70b48819ba21dd46e147cb98ea373c3e1c30711711cbe6f78dd318ea37ca351c67d0086009c0048845096a135c220844b1bfd1a7604c847f241118fe13082651b7e17fc6d5412d8086013c09682611b7104b62c885eb0cfa109431f812d0f8d18fe021804f0f9236e421ec2f510d104b601380eb0aee19f4021804f001210948018841096a135c225812d0ede11046d98dfd02f70bd42c888690fa21f343c887ca825b026421e8dfc81d7211c0bd832300120034013804d009e010c21987c30c1217f42f5867d084a09842cc80eb18e604ac09687c90f9e31c46368da51b2e40043e3888d05ea229c16e86970d2a18fc371874d0d3a2204207c80507b105ee021804d108e03ac097812b1b3103ae2cc8009001a009c026804f008610cc3e1867d0bfa182463987cf111a1a5434b874d04c217ac21287c90f8e21042bb84b7096a150426b86e10896325c6ed805f8d46098404b88a70ede103c31f817b01d60a84220805f0e5d325e6f08e01012e11043b74c73a0ca0a1443cc2ef1bc1211e02780431b711f0e3e187e38fc60d3c1a88d928fc736641ac8dac8f870d2c30485fd0afe15dc33e8425068e0d141e984110fc6364c6df8dab02560d5c13280970f8636bc3f2837d108e1df46d484b500ba135c2258db28fc7182430286010bfa15dc2f5826106b216641aa8c731b4a365c6cd87c306fa1f8c6ca88790b5e325c6d14c9b8086384a64bd0310bc9324e04c812b03ce11fc277814d0f42400c42084690acf159c25b47cba0aa1f2a648c5bb0891323e2bf82ea991b40848324c7f8896367263bc3dd05d531d638b8c748a0f1bbc2834c758bfe18ca634c5ff0c5d318e338862e911f17f423847e185d215dc45c47d78c1211ca3e5c5ef0902119c80c809909020332233c0990bde119a3e1c5f105e60b723dcc4531f491dd61be82b2854f16bc15347738fae1dca233c48108cd18461be83448b57407c83244eb8d6e13aa1eac56f0ada1254224801308e10dce01d828485ab00cc0168d8283871f5c3e541958b3600ec63a409b99ee0b54011809b1936324465c834d0252166c01d841f056a104420a867f032a32d41b9828505060bc464b888f05ca11e42f7809520c60a6c84741958cfe0d3409482b5082a323415d91cd1961026e67b82d5004647a404d409f8822477a04dd1bf0b3600ec20f82b504c608dc3a18775013633146608cdf19c20bc42f8867f050a1f243e887c7103e16ac2da9063199a11e466880a9092a11bc8b0844481371dd48df859b0076107c15a8263080e345409483d51a2231a46bb82f1050a1f243e887a5103e05340a5906303c2064c11f84830f72015c0ca876f0136027c3e181c287ab04a42cd803b0cfe0f548ec828487ab0ad420a87e119190dce33f8129083e098c3e487d10f9e1fcc3d2881f111a055c83186970c221f1c2d783d506e51dd663f8cc506b2345a16accf70046344c64f8ccb18c60b5469e8d41006e008c6898129069a327c8df8d0b05e20a1433f91d885ab04a41a682b51a8219fc64682bb057234ec63b81190ee90b4e16a82d30535323601b859923b20a0a14dc26305320a6c3e047f584861fd2645c12101b50dde3e887cf0f4a22340a691cf0d2d0dce33f8333066a1a5c34a837306ee448438186c7115a201a3dccc8f1a56183a1eac67f02521f243e887cf0fe61e9440f888d06660cd40ab814b20c61a5c34a837306ee0f5411f85230e9a07b436388ad0f7131fe1a7834d19c131ee0978681096d31d615a841505060a143f0c2bb0fc20c5a467c8151169163640a841a891b1d6420d409d83c20fea02dc2630136016c0034023813a31d4683809d18ea324c01191bf19c5008e04e91d518ea33cc33e858d1926322c1a58ced091a31ec65d841108260d240068127003600e4011826f19ce233c68191f309da12dc42487a718fd233e04e91d518ea33cc33e858d1926322c1a58ced091a31ec65d841108260d2400681270036327434b86ff119e3232673ccf30cfa327434a86bb059e107c15a82630e7e1d1c67785f719f615ac67385ab0b5e182c84e8cfe99f700e480e8c7e99cf107c15a8263103a15ac3c185ab0b5e11e42c28cff0b3a340a64ec03911461e9463fc14d0bb3078406e448da3aa33cc33e834b083e15fc2b8848d19c631fc6818ce70bb21a5c44e8841096e13b43ea8cef0bee3272673cc7f1a0647546738cbb0afe15c4679867d0696107c67d86970bb31bfc2ec4cfb913a01142468ce30e7e08c464e85f719de02a48f9850b1953082406e4c9d856a098c3e385af19fe) (ReplayFast.packedGroup 6 0x38142408d8ca427381c23d8d8ea41b16d4221520988f210c23d8c7b1034547fe0c78392a3e73a3c739844f1cf147be7478d8f08a639e27d5ce191f3211447d551ed849e15647f58102a3d71fe41bd51e99f723a3c23d8f989f4b090c45b4deb90aa20326d3ce110fc73e4c2288fa483e309c43f18da7069a37aa0f7c3dd06dd06960f7821103e106860d282130341477e1068404a3bb1d6477a51d994860edc60d51cf877e290a7edc06d05652c065048b1507462c0277ac2491fb53a4e77a8e9306a23b4a88cc0a5223147367758e3908f63bea8dbc367202146d63ab8a32a35f185460351ad83ba0fc28c9c071117143ee03690faa30b185430b8b26a1b341fc86c80da9b831f8c6e0516f8492456620d88cf0d8d408639e873520413f5e7078fd71bed1b0e3a686910d8544e60058013011d41c63a686a102ea41c289ac7572267092c2ac5129801247b21cfc39f16ce0e645bc5121875e2b4a88cc1f701a9088e0228222a0af415c21850fb87060aca82cc00b20b143c66dc8ee708a23bba868c3a514252b5e8688ad6a1d322a445a87f9102a0dec109841aa1cf0f8c17550d188722b6281bc249206d0e7e1cf83b116c1423e21c84daa11b094481b507f841a036a81ec13102d93b9677288b09f0f114c22a8f86a06f1d7c816d0f11f9d408629a8718a03f1afc7e44223840e088c0b650198276130a519ca330ab1405635086c69923019c648487d90fa1b1a7fdc8ad11253b9644a86529c6338c477284811c5938c624384791c613f9605380d89ec32b74591861b16913ad603384489d5304a434e4ea380260ba2284c22f0a1132360198c8c8fef0d5c3fb488b8496222a2c5c24721a111862c584609d3f091c8b748d3a35a234a215c415085535d62db8d749a7b04f469e4ced8b1e33b26fec033242931b601a8c6c8177104405d443d84c210f23f3c0350fcd37be07691389bc3093489442db85e60b6a153c2c1054d0b5601d82d49bbb090c4a448c984b6347a43ac41f11910996132887490d309844344dd980823fda2a4c5491fc9374e1fe8dd1880a074c1f848c18b36230216dc0970be20b6a6d6c4f908e5369635b91589b3f16dc2dc87488f8716f43e14d998a6236626cec6a106f1366e2aa883b0925366625c8d9783aa142a6cac081074e3eda6c9c06f088d35de1168227041d35d62fc859d0b09357e035823c9a8f351c1a7834d1d51351e74f83591e9d35066a08f6106b23a8a6a0c34f069a3ad2691c2b505760adc6914d3d846608c469dc685068d34de2a680f5047934be124819e92fb090c126824912f934ae074863909253466058850108e5230601d88c09a2f029c1754d138e6a1cf438c4d118ec21b3a685c3c70371342612281ea9a0f09140f647bb8486030c07487bb21cd1a7633f83328acf212c45444ef89de159c34e4d0384c221a481e8874904b20943e8477d82461df267dc207179533ce020828c8eeb0df41a280150ee933be1b3828e99db0b1c1414ce7a36e0a0a671c5ff19c30f741734cdf826a31fe0228c7e99a30d9c7f94ccd883e043482b88c885230d2c1484ccb803605b2662c13502d933062d7805705820a9265cc58f1fa932d6025836d1fe532c61b48404993f17fc17544b184a21d7c846443f896210fc3b74c9d81d242a264dc04b1fe5325e2ff862c9927432432c43738b360dca43ec8ad10f931fe103816c98ef1d5c2aa8a3394661b1a639cc3d0a762ad2638c5a3202d31b623d906291871bfc20248c1a0c643ec1b9410d85e6043245dc57f0985220688b8706908f0f741fd47e7890a418a3e5c0ed22691f1607686411ff51df62a3854d09511cbe31f841a8dbf1d6c85a86d9a192196a351c75d083118fe87488108b5711542298d371a8e111c222856b801215b47f845398b4a11061b3828a8603010483f42dd86b20a0a14ec5a506da44ca133c067088d078e3b2853882f71a7c0bb8759077a106c40787ad109e22b40d184db08a61b1a0b9c7530dc24462096c0710dbd03ae3b386d681771d8c36c405f825219fc1a8814b206e0cd2027c847009e326c33e802704c2166402f80bb06b203ac1918173025a0bbc43487c90fa21f3c80088410f4a223425b902d0d2e1a540f181e70e9a1b8438588c3117620ac40191ff09ed05ce1ac867d0086009c00590650f92210425b84ed08e60d6483287c9200609840bd8e02825b03ac0278043001631dc6ed40eb80be326c2cc80bb06b2013c33e84330086002c07582f505de379c6ed82eb07a60cd43f9889d0d2e1bfc3198e1081d7009c2cc835904c219f40218869115e1f243e887cf1fde1fcc42087a5111a12dc25a902d0d2e1a542a0817703ca078c370874d0d3e379c19a833308160eac80a81a30f521fe4401884b0f0221ec8c5912109b60c042d882bb00ba0a9205dc043009a368202fc04d0086017a027c043009a013c02fc12b1b41013e64d80eb0afe17ac33e8043009e0134013800d0012109402f8d931b3e09842cc8099025a1f2405d834b0fc60d541a383451b360f4c1ee837d1b2e365417782dd1faa1f9c3f2829d0ef904b62bb85eb084a21043e3876f096a135c2208c7e817741941428da505de17fc6cb405f908e326c05d835104ce17ac33e8027084a16640969065191a16ac3e487cf03ca1fcc42087c7111a0cd419984b7096a1a5c34a86e902fa)))) (q (q (q (ReplayFast.packedGroup 6 0x3eb2857c24b215d4aee2b892469d8f0ee45284e4b8b6e167c2f144fd89fa077a716ce2d05ea0bcc7634e2d9c960bc471652b585961f64407521b8c0211b27a2cf0b1e8a3a3a047c00f002e023a327c5b70c9d40860d19087082d3ca6116850a9037218440d4dcd8cd2408217cc2f91b99297e1dd8a5e9d7f38646df4bf3a5760e841dd8bf299271d6c649921a9b7736ec75f82c705723ca22e0c5c1055d432e5f083a7148119663ad90cb0cb1385670a92828b1b1d74124858d11354a8e2d085e2a0434afc81092b49c3335fc9518e191e214b3656e85d115bd2bee5008b0d07462bea965c16503754b265698adf074a2b42963cb25161a0e9457d52c595a627e41de8ade9e633b8473382ef1e614a8e17a92a2a587383c6e482bb1b7138661798ec09aff38646bf52a385724a8a765c8a71bb50be617c8ecb05e638ca960cad309622b6a7a0cb0d09622c8270cc2f305ea36aa6e6cf411d0e0bbc7814dbf9b7e3cac78582b91c3136fe6e68dbf0576373a6e6c2c71b994afe39a871721b64ad295ece1521fd4aee60b83a917c14ae65898aff074a2d0a95ad2b9094d4a4e04081a2a40b2b4c8468ada9b0b36142278d8c82f709240bd4e15a19e4a4a6e5c0a1240936ee6e58dbb0576385278cce370572390a3e0c5a3248d017602e87c09df335f415d8d8c9d8338dc1608e289d7f3c1c1608ebe9d77280459283bd16193ae677c82c11d75373676182c11e1536be1dd83a916c136a675c8dcd1b7a36a415f8dae9b9b3b0416282b71b993b0695a8df09d733ae416482bd05863b0275ccf191d720b0476f4f19858e0ae478c52b98c9a0c6295bc36909a94ad615d8dc4a56719fc34b4dc39bbe0aec6e152b18cfa1a5a683c2451a0d4abe2db92ad8b3a178a955cded1db60ae478b52a995b6426456952a79682426458a52a5879e0d6c6a04c3f8bae175461f4f119e220b041638eb69e233b3c15c8f109aff35fc1788d7aa5470bc471e4f4585de3d1243ccd8f10f236fa17cc2f105f14a8639a87410da54a7e74a81991db54a760278e0aa4f3165414152738b2606fa4f8c9f124e51a2e3458a148db31d6c36c463f8eba18fc88150d18d1643445105273a4f249ca804c7592012106a94dc69f24f50376007801d01b94a6690e85d10db14a5e2e8865a9a13071c28a8d08a52b486c864d0c90cad39de2288e76a5271d7432c49f1a4f2092412189f089eb1b840e3851b09e9126e3a0849aa52308b411a80b51fcd3ece300849708d9103e2078d9c9f1b14bc38c4e6b83aa2242465ce8909023eca09fce6b027e232c24484851f19402646786c48d87233c36147fb8e9a4022207c40f0ff51cde296873698331d6460c5257a4ae301a7c5c6910e9a09341d888b7119e3e2a91ad2350d852646124823f13214a3e3ab869f14654a36100825ea41b0174906408b807a022a945c24f236947b63ab807d220e08748f6449b8936231a944c13709994a1e73a84531d0930663a68c18a50b3dac7bc844f1ec94a0e3ae841aa50314bc51f527f8a2a2ffa400c543100149f63ab8759182949ee3ac915881e303c40394029805200ac711516f8eb245ba93cc251048a092c4f551d9a3b22f0293bc5bf088949d6078818b00e549ce520823f154d49c6291851b186549be3008470814b0294051823ca4db04f41ef834080d701ac2244fd78d3e10e47eb84daa4d7180c1745269815e08f291fc7350e82231c2af85bf247d499e7e483551e0510b621684d0a4cb11546c4526380160ba2930c74d0a3a155292fc3bd24bb147c258525b80261122384c6e10a36071c38452598c060b9a92bc51b17fd12fe29884be907710e441d8558a4ab16dc2f1483b90762f62928c0170891425612d86450c8e1cd43a088c7247e157a5d4cb6f16da117c5b9470983d62ea43844a39875e044a3a2c7470e7a1d143a09095147209b4137925087230e441c7818b1171494692883949dcb1d5434886131dca1b02929c22d2015494611683f0a49f12bc8c4524d808a05b2925c5f90c594926135826f071d491e2fc862ea15f42bc0ce44bf897e365a908c1dd080144767bd8f65090e39820c6c4e709c60634224468ba4224472216c26f085a1a2c2c248f591e623d42c250df907a437a922c3a52029490e0c183c520f93bc61a88ed69dd31ba40e684f48e3b3bc42288ee88d4b03a435246c98ba2175c56e44bb897641ca362c6c90e3a1b12920c69f0d8d48fe3a08eb5088a41cc26391a6a4731d4491c523d83aa083a91dc245132148e628e8550a46f06148b052358e461c22683cd070aa548ce2448e6ca46302ac1744d9582ea3652917c0ed0d4b05f4352522d82ee3bd2886c3bd206d1a9621c86a5221948ae91583bd07622842915ca15076e2d5a400c6e31001116e2eb845a834b03240a3851f0349426e29987369eeb1d5c2ac4d47866e10ea6a0c18f072907c66a08d4708a607c2749c7350e821b3a6e0d09b0aa935066a08e9324563c32683cf751a0d07c60f88dc0a4570d441ac8ed8900310343528801231548a6112850aa21b4434249508b838e422a913c2551a6d489629a84d4a44705dc21c92218d3e136a90fc8a1115548763ad8558a4371d6c2a84e939a823a5a6a3cd471d254866295850c9faf08742494f859f0a3f5a771c45508a63b8a7b9cf731cce396c23c8e5ea427484c6fd52159c32) (ReplayFast.packedGroup 6 0x1f1c199833518f646f42da85b307ae2bd44268bd080b70d44094867f0072107c1318819104220743f987c70f4e016c446869d066a16c40ab814b0d2a1a5c0e283d7047e41c22ecc67f008e17c42c9841f056a098c23c84831a9a358405484f908de12546a185b50f8e1e842ec81568ef73334241877a999b10449a98cf7199a32ac1b691c4999b33343bdc4c71ac10a869a98cf726aa345433f84af025e4d3415088750eee32aa150c5f10b26107c15a8263103240043e385af1aca1dec655809705b60a8401a876ea6ab17c42c9842f083e0ad41318c6f23aa008c66b8d59006a025c43a812b0cfa20643b790010f8e0a8416d53538822104c17888c106964d461ac834f19ae4d3e8ad8d14a69b08dc3a184e70822104c2b6856f0ae24d3c6b285a119ee4d34460834b069e0d0c68a534f88aa320c22791e11a854d36208841505e20b9c686513b8a9644ea9a5c68506911fd606487f49b5b13546d684d0911f0f4421d4137892a223c005930e821700fc09b4105820a085408552f18eaa203c40888ad112a4bc43635349845608dc0db53478ea6071c28d87f4a68b03a48d5433b8d620e4c1ca833b07a13a8e15782ad0aee3a8a934c2e5015649a29a1c3bb1f9d4d0635686d6a67f4cfc51c8a50a67f0ec41de8a26a67b06848a5c2492295310e3a98759188543462c085750c6530d630a8c348d174344345478d80660a143c680caa39f0eec8e7533b94c20ee460d4ba397462e7c30d8c5ea5b315f42ba85e08bbf15dc2b785de9e6f09b496c4eeb9b4a464c8ff4e2d882a1dac32487488ee738b479b8eeb05de39ca152c7730549242e14a890aa67319d418c50f384c6015c0cc90f2a66f165426f86f2a45f12542384989849209344c44d3d8306104c35b91ff0e920e541e083ed1a7947ae320922e94671d5c2eb83a9052a405451988a9042647aa99ac04b1fed0176131805ca66715bc0058ff099cf166467392b0a6631674336862c896f19f425b532f84b606e242ac6ab09c5213642a884ca63300f498c532d830a4cae12981b6a6534ca438347298bae1ca2994c8c5102a3f7a993c64724a94c9625c8c32a027165c3f3472981020efc3944c238fa61bca394c729042e087c39090128a4f11940f3883110c6149a443c4b91845198e3e9931a8bef198c3a4446b8152221c25180d8814315142a080a10bee11aa42fc46310be1492991c76725f14c863b492f8a63f02a482650bba1761f22836c2c520d91a06022868099f702a467d531d8152036298dc35919d911962a2854108c912ce33e85410a8612ca292c5410a7e149285dc67d0a82150c85d53198152009285dc841096510c62a085430cfa42ec21845258e0a149285dd0bb0965118e2a285410bde118a232c09908c9217e801885e826f04dc0124681840e438a199c68106654c5e042907c9e6b125403847c58ed22f92076c0ed0f893cce020806501191f5e20986ad0e91171e05987d680e301c42e34ee38bba176c2c24dd5801e007406c4db39e663cd42298dd49b6339b473a844f1d091c766d88ee30e39171e2e384489b6336f46d8844f1b652606040807f13014c5635984e8a2cb0f948b253138aee15bc2f253118d0a0d0a8ddc59923751a0e34386830e914c3e2d18ff0a61b0d9c049530b8b7a0aca984c3e50df94c1e12080c303d9430e37883f08e1b0934386416782b2059c8504d2181da430a68ecd211a3a08f2816c75d04a240b2982c6a90d4e1612981c41b043a203c3d69166a60309341d1914b1d3d46561269194a5ff1ab41e2919ea5fb0f1c2f352fb8d5a063c8ff84e7072a0f0c7cb52f98d561b3a97bc24d00f646568ca8108864f0c9c1bc522182ee48828b3c24722cd421e8439282a5eb1cec68852f38ec21c62978c7270cb54bbe1de8fcea5db1c5c10752eb88260f3c45e8d2319d14ba615a8cf705763592973c27305f94b9635584e8a5c7111493b92e18b861d2296fd06f041d4b763b4855e82a3056c0a88415214208f40e89110a5b7174457952d984d60c4a94bcfa30625449e40a84188fdb449c1ca463b849a3f7a182c63b060a1fb489bc755252d1f1632091370f8a0c127ebc6390eaa174432d88931132213c7eb521fa43e1c1a804c24d20113f5e41e8fd6a5af174436352518afa4942517ca2f02154b566c981b6a26315b4898529980ce0232892c60508d92ec63aa92988fe317742ed80de86070b443ae863b0fe20c0c10a821b22491fc63f78fe1100a202c1ed821121fd1f1641e87f0829f1f1487a41498eba2ec420c4003829e000c0a451f98b3a15dc2fd90310bc109f613082b900ae47e413e44f788be18e43a786130a2e1b843298899105620f427b821b09213e9e7e384531f4d49f61dc83a1146d1f063ad87511839198633087c0a4e718349394c198eae30624c8c247132148663aa927c9bfb1bbc90c48cd84b623325ecc64117b133b60168cec8de716546fe44bf8de612fa84dc6ef213512ee35784baa3ff1adc8ff51938b8e464a21fc421087d0e2620a838882e305d40b852d38c9a191c18c52c7a58e4b549698c04a5ab0e841dd8beaa5a70ea45ef46d98db24872968c50f09614abe7bc8edb05763c5a32fc65f255d3b1e76382c5057e3af2763cf01056e3c8a75dcebb25a23b1c60252d187760efc51e4ec585ea3b12967c7570aa94afe7c78e8308f6)) (q (ReplayFast.packedGroup 6 0x3ac474a834f1d410a8e35691a08283065c0a0902885431d0439a86d6853f3c0435f8f04853b407c7e2429184a605440dc428f882a03dc058823c819b026406640ef81ea03bc238427f933e0e944ce427d830a1aac273420d8b7a07220f2c3a9175d07661278f748393060c7ed41c5838a2664040897e838b01fc03e89f8832f1adc6a041958df20fc20b8c60509fe11ca0abc5dd260904be059860905d1049e27f9124819f19d42f34053890e3d2c02984891d42132c7ac40bd87aa12547f880090016480c22440538902014c00580bd1fe23d441ea8f4c817b014c00580bd11063b5a05ecf5f017a1314029800b04c20d6421e87c90f9e22347f8859f1eb610842d68f570b2219f490792b080af004c005904280a712240678f57025e014c02c9053024d014e7a68053090205c4097805702ad05c62b785771e9e3fc40048449092a3d420abc56f0aee414c7f88ed5001204de24a8448825f1224029856f025e13148e88de5009e3fc2097d1d11bd1014e02980bd098a3d5a094c675095902f62448f5880a7414c0298ff1009e04a4240812f00ae3d549178f4e80af120405e80571e2a3d4479a8f4c825f3b549178ed282530164093c1271ebd014e7af848900a63d5c067c4c51eb1014e21384330aea033c01280530b4e049e76b80bd82561094018826106b210f464680bd0f91033e2d384810912033c7a8812708e613b476b8f5f087a1f2442084b71ead033e26284c108e63d4a04fc24d018628ba04ecedd0209016e34f92d680470e8c89f40078252027c974809d1ac204bc6b58cf7004632ac8df8d0d05e2001c69980490b2a016c20883fb07fa081c37f8cd7006e3f543e69055201a35340548d1a813f008c6558007216234ca04ec0231956083404f4023882a033c6868097025233dc019812f1ad60bd404e81370fa21e4406581010822016c0ab85950f9a415418e86510046187209bc12919ee04bc6b581711add033e0978d6b025233dc17a80330b2a055c04e805b082210549038d4d07fa026424086ff019d04be02d80071a6604bc1478cf6825f35bc097819500b604dc5ac419580b607146b7812f0b324184686805b056a098c20887390456104c287855f032a04dc5ae8b55123e2d4c28882d7053e0a545ad827f03b21f248978d14832b016c11587390a1e157c8308d0d000e34cc2d1873f046210545a68ba705de14446558ba5009214342fe846b0c5d027602d8411013905c6097906482af104420a85f10bde34349038d4c825f016c208841326a1027e02d841107f5016e02d8d15046e08ec39c822b0462104c3a1836306b6027a094c00720a634ca02dc237047608ac118812f19ee016c1b48d1d02ae35ac09482f505e232ac8df8d0c82af04bc67b822b046208dc11d805b06d234740948137a0c234340038d3305de31c465541298e861ce4369841302ca1a2a02dc0071a66016c6b581290842108c6a181371a9904a60ab8cab025e33dc02d8d6b20c234341778097000e34cc2d18cd7025200dc1a582b504fa4744641405b82ae32ac0978cf719ae00dc1a582b50822105483285950f9205c4686920705ce0b946a685eb012a108c02d8d6e82e304bc67b834b02ae32ac83287c90fe6165417a8cd7025200dc15a8097114e17c46b7805b12161a720abccd7025204bc67b8037069610440ab8d6f0cfe21a42cc837682af46fc686812f19ee0bc4900412f846e08ec39c822b0462104c3a1836d06ce027e68e81b90da622f2003c2b5046e08ec1158231083e001c6b5809f20c234340ab8035012e065466b8197069604bc68a812906ce34748798170832f001c6b58157016e0654208822b04620fec97683fc832b001c6b5829d013d05c61808c8282af001c6b5809f216632aa04fccf71ade072404f80071ad6166c6b7812f1a2a0d3c01d90611a1a0bbc14287d1103e1f9c6b087170f9e22343d287c9012e19fc20f82b504c6319c20391bb18da1a5c6a6874d0bfa4cc46b291f70b5e118422a86bd06d21f1c66b85f30bea04a40ab814b10fe07940b887b0813f33dc0978d15069e00ec2cd80071ad610bc655809b013e1a046b08d4d032a11dc0cb41c999ee07241488cab08224712148c12f1a2a0d3c0038d6b0822418468682ef118212146b0820b238107260978d15000e35ac2178cd70136225c0e2cd610e2e470a097d1d5085e1044209812f22b61342097c36323aa10bc2684007800e35ba011c6ff07f9001e2c9841f0822104c20a80231a1a481c6a685ef08f246fc655803510ea026440c8821103a400c3d3888d08d2119c247800719ae04bc1a5835118ca3452097c8410bde0ad41318c67080e016c68a91d51ab219f409584b5256213c421f87c70d2a052c34f92210e0616c4428405b8fe6098c33f81290f8e1dbc151869c800f1f4c15a826318ce101c02d8cf7009631bc68a867f0f8e16d42d785b30b62350c6b28c911906015c003812f0392071434a86970e9a1c04382911510fd07162d0829080b71044209906506960d3c9a7402380461dec6ac82a1090e11e42418cab1a9a358402280a91951008e2f8859318ce0ad42038cd70046121c43a935300b633dc9aa8d148047335c2f88593085e107c63382b5080e32ac04d8023008e345433f812906a2016c3c18479090617646a68d59038a1e840ab81e121c5071613187f31082) (ReplayFast.packedGroup 6 0x9a42ba858104da18bc17c48e781ba00740798f370c6e0c5448b8909121a094495e8617121d236e76392ae89230af475e40d5830a4b9200ec3210922243400b826904d609b400786750ce2249400e80891b7e375470c401d84d609b406e8649062608d411489250ce219d44868269003a003c46d8dbf036e035470c48db802e003c046449189220c8246cc5c90cb5124687a88130f3a42643af825101ba09ac13686490ce219d418980e11baa124408488d911cd124600b800f11b6237446c808d0921239e4849113121d236603a826904d609b43458dbf091238644934879a1860fea3e6c7530c751e1e07491948e6f3c6c7c082bb1dc11ba678b82bb1ef11a062ea872e892309a41368c6686eb093494141cd84de09ac136822d045e1fb2083c0dd11be00742c0826b04da11c43e688790e6e192418980e1045e08a411a81cd020e237446d86e906ea032446c849111da236c2c0801d08e2005c13485750afa09b400792511fe202342f2871d0bae0bbc79e449191b6005c134826b08fe117c474852d0cea1a046dd437591b6375400b800f06e9041e2c0801d08e207346ea8017001e041c492890d018e0dd633a808d11c9041e2c0801d08e209341ba8909018e44f408389190f2a1e6c6fe88371022244422f863b0e3e12421bacdd506ea1ba400b85750afa003c04685e511ca031c499807f1a391ba66ea8581003a11c400b8575001e49447f8808d04d209ac13686710cea36fc47292e51c32121c240892b08723e0a1bac26f002e09ac007839707420ee41c688f7011a06f20e6c26f04d609b4473892912b609340638c6f081244f43ca879b12ea200c4088dfd218625b44aa8541039a1ba431d878707b21d6420b837512e60e5c3c1894e91cb09a413588e18d163be46bd47bba336057c1e8473790f2160446f801d08e215d46ea862f0e6e1eec46b81e311ca23ac47e80c711c123ae46f80c504822384494892d0c7203a422f912a91cb237446c80c911c3185c46f8e8111ca117c473895b049a23848d548e591be25b4474934512bd235e3b2852b0dde1c623ddc7650b020074238826f04da23ac4b889310d1a44b448382251bfa430c4b2897712b214643dd473791be246c46f88e5126e235c0638e810e6e25d49a289668e6f031c46f874f11de256c31c80e90e6e454c48048efa27a0934470c0e1257a18dc79b47378c7203a422f934520d2257c12387370a5a24e447c48d791ce23844778639176a412495e88d911d2092439b852d11ae24e63988be4926f239446f88dd125224d43a791811136205431d8924923723ac4b88965126225ec074913c90f3160446f801d08e20c54090887891cb185c309893490f316042ba862f001e3fc421447cd81ba09a42ba858104d615f413687cd062a18bc493890f0242048c2f18ebe8f9b03746ea88e5002e09a4136800f12361f34487892700fe35fc33888789237237c25548ff87724bda46fc0fd0c9a3cda06ec8df01ba479a46fc91b01ba0c7446f893d127224fc30b85810aea18bc134826d001e128409192511fe21f8c43c48dfa1f224da06ec93711fe237c12680dd21ee24f206ec671123624e447f88df018e03741348575003a1604136800f0cea127c7f8925108e21dcc26091f308f20bc472748ff91fe129449e48ff927224dc00e85812132147c28e8511127623fa06ec9371baa129449e909901ba3754252893d127200742c0851d0a2224ee4a0893b094611c484d4d418a3e4262641c1dd1905192e32583129a3b1d648ca4d158ed21b3a686c25721a5342e00887f120cd212e21c88371096124c393908e9a131d5c80a4cf785820b1c75e4567a482159c9104cd7860e0c62518ca2d0c2a28c2104c209199b02a45e54cab825a109621289be9953010c0464c9181ae2f2c01e91a68d030234021803d0d011be629084b08deb004437a86f91dc516d62da805c991b091412182411399320e137826d0df60fc263dc0fd01ea0c5a397c75d0e5d18ae2ce862a98e33b6c7bd82f11e59109e3ad91a4842b085486f40198ec242b2008c0190022410c2134c6f818e041a636cbd9218e205a633cd7f10f1319622a8f3897a31d9c18e4ba79ec6398a5d2c1c70a321fd25adc24925052d560a38d08969b0eec8464af58bae0ea49454a33877a4772517c3b3077e044a4cec24b24c120ee320883a923f0e94846490b8f2a040a466c22d0371225e07a849c91071d4c8ca485188722f62426c0e921d5206622f902e83d7090c0e381ea8fcf1ab48cf47cd862a02323d8c2330e911e9e17a8e608f4719c419047838d5a0e3a3bdd003103231b23b7c59b18d910a68bd84291f1212047364573a57e15cc7c4847f1cd91ce67a3834f1ef910a623c84288af711ec742457388ee121473d4429890e39ea213c573084e15ec2148ff51f09035610380d48e07166c7ea47018e761cc436945558f3621c42aa46bd870a0aca34ec17722011a2e76082c71e311a06338813e8c3b061427245f58eca23322f9c75f231e1e8c31d45d981fa401a2d9c3c5228d169e309865889e3094c8b844c19c62473225bc253247912d61df83bb148d11ae1e18d4688d30614685446184960944521443f893e3ad2212c5c30d6e478220fc6a11465101e12285151b810dde290824521550db61d7839d15f10cd62fc85fb0e910cce1db8ae88603))) (q (q (ReplayFast.packedGroup 6 0x151c0f9903c92f7151c498844892b32b144ac49798cea4bf2076c29501d91df683280332395151e3be85468b570f1c862454d8af215c42f1454b84961a7c63b4547990e152c2a685470b5635a2203c1c7080d17862b885e092ef040419045478a8e15348f2497580360baa4b9c00922a925c61b18cde89df400c42084ee92df16641a792b292db17442ea8a7892d705a42674969a4fe2a8a4b3d33f180a28f41db8bb692cb42345864961823200f433d808c92bf2c9c2898b1e92bb004c046495b877629b24acc9571576144c55949578a2a148461b49558afe15c43174953968a1a445a1490b848e242a4a8c2c5058648524a7c5110aad23de69188f6929b1d4488345f78cde17da4a3c03d2299251628e84b09287464c6d24941818645b249fc51d213124f65e1841692770bcc7874939a5f21cc46cc49378c263852002c51b000924d63db93069213005c4844933852e06da498c06f1abd24be3ad9104925b1d3c34883b10e0e445c351492b8a3a155a494c0c31791249e47a820e924b43bc81f49238c72185c95e49218782451a48ec0d101a60a5a0a5c4b922c214bc9294005838e42e46f58fa480030004002814a846708cc69e491b87ce0ffa48cc759029e0e9435090e8921703a40bb807d1096242a48bc5290abe089c8b045a78a3a169a489c24700fa417c89b46c38b7a178a2dfc5bf25c10a461d886c3116d0046008829082af00440ab410b8022042a47dc0112631059e008816691eb00448a047f180221fc2479c01126090546008815091bb004472848d980223b8a46ac01125211a1e0088d748bcb00448cb4585802246622bec01123390ce600883388acf0044888415580220552284c011229d0e4600890a285af004481940df8022037a160c0111fd10a5e0088fe684730044284418980220622012c0110049041e008858481bb1a1c27d84c280bb12042438f1c802f007417f8317002e23ec02e83a11249023e35586d280bb23ec02e801d05fe0c64492810711fa090c20b880b1fc2236200bc05d11f609bc00b826b001e248406e891d04720e4484988f30766023c14b88dd01120b5a06ec8fb04d609bc4908197125603742b382c112650b5e03d8dc4858323ec0bd892481bb160c2ba85810afa248448988f4811f037400e405d80ba007414a88fb0aea15f42f2805d003a0a5447d82d700ba09a4135808f058236a22f2c5e51242159e137826b07861e0a16bc9131241017648b801d052a23ec137801704d209ac0078921123a08e48498783072223cc517805d052e02249554297820e0fea02ec01d052a24841c8892304d609bc3c18933212623cc0cb892b11aa0a5c134826d12624b642e987551e5e3d247328edf0ace0b5c04b805c847323ec00e82ff072e08e41e28319062e249449981070eb20fec47e84191906090c409892d0efe12944978515259d245e00e82ff21490b0647d826b04de007414a8921032e24ac48988f302ee0e5c1e1892512660924519869f058249ea489c26f04d60f04849491185e20bd471e490d9c522434761490f9c5224361798eb691f723ec483c01d05fe4ce21c8c01d05fe09bc135857d04da0e42480cf1305de391211cc01d05fe0c5c00e82ff0472041c18c47459e22370c6d542398022007417f83190b0609bc2ba826b07920f441fd84050d5a1d141ca8239017523ee00e82ff062e048400e82ff063209a4135826d11f638643388dbe91f7007417f91b291f309248104391871a0e44116873b07e123de15a8cff057e33a23d8c2310f6110762b8841c9033145c40c48ef8d422bd202dc75500b523b63778f8c900b163c836432782f20c9a386c0e90e190cb612d832c8e0700ec38147fb83024c5a3f7c25113111f2e2a38e2c8f831a9c688471b8ebe1f02216c01105fe0074850441d8af210b2196c49b247d0cae1de916e85ef08fc3fd427b87563a7a0a7c7592489041e090814f020e09a4135826d21a219d40918ebe829f249c083814f126a147484c8924829f12944974107803a041c47284a5029e0b4449290f9125d053e47284a507ee254c87c8956820f007417f831707ee0fe400e84a5094609ec08382f7124a053c49442f787ee129425183f904f6041c00e826904d609b41398eb7052a0bda083c01d12ae25844b783ad0f961fbc7f088051016041c20b871b08390bde251826f002e09a4135857d04da0bdc4a6895b032e11344ae84391d910bde00e90f505ee202c7f087cb12d109ee00e89471286053c4a2405d84f609e4196832b00b923ae3558d1091d31ab468848e78ed61a32472c01d05fe0c5a46fc1d50a62224246ccd21094624a2083c26f04d63f7c20c90f504920e5c48988e911f5037617f8318803b041c00e896101ba236418a8dd511be041c00e826b01ba236418a89130cea239400b826904da003c0468e1891bf041c00e826b01ba236418a89130cea19c400b8269001e02346df48d991ca041c06e88df003a25bc137826b12f218e419081230242244c46c824911f6239c0a4839711d30e84849895091cf007408389790c2e25aa46cc75d020e037446f801d12de18e4472826904d609b487f92bd1022386444a88d891cb041c497801d91ce037400e80f31e6e18dc0908123062a23a449889250eb6094487a9099257a204444a865b0b922394244892691d3037400e8121062a) (ReplayFast.packedGroup 6 0x25446f6416d8246048425184a5062a045433a86690cee049447b816d05f1351e39d8cde82db05b40ccc19908263bc41f18f0892a30204526908d14790fbe209818f0d6e08f41f7874885cf065c0388da48333104c1738d210c0e3c120b6c16d20d635d20b6c6251c923d2c7c38d471e6e3aec4a88f4b08263bac79b844502da3b140cc8e7d1d813b1676289fa9cfb39f417a8d3c9d8b27fc1d88a0a9d8336e417a8d8882db3e1c098804d02da0fdc760861b0f713b0657b8a0d076e2d2a6a3cd47088a3cdc75d83f30f72186c760895192a20b2678082c91b713b061fa8ec08f7338443dc8fc49c9318942148ebb1e6d23de09088f705f115ae157856b055924c659090f916190796498811307760792715cf311c560bcc7624e2b9c560bc472448f7824a19dc33a8123062a048476383cb11ee24c41e58f379ef61e9c76d4ec7824a19dc3348675022a048c18a8121094a128c7634edd917a3dcc7ba48f79b5223dc7c091f507de3b72763cf591d8e0f3c7c18f8d1e963cdc2088f8785ce4ccc1724f379de23cdc3a44f4b8ada15dc7a54f379e6e3e1a7c6c57f0ae23d2a7c3c2e71a4215fc0c286b89d8f3d647638f831f0e01340dd4f879fe205942b78ce106dd3e066d488f71f013d667788f59082216fc7ac83e312f53e0e38e8db305ea3612763cef1117a3b1c6d492eb1f032bd41574ec79de218947ba8f731f02002c17283f507e63b1c30d8f7a9f03007c7f84f7594022c84592910d16193db60c786b7066e0e5206ec0dd09a13d7e15480249eb30b9c172857724b53d5e11a8229037103ee114823501f606f40dc803f01193d5605790e69ea701f44c54f5180fa269a7a7c3690445345e1ee83430afe345a7a5d2631fe13d2600d82e49e2f101478b840098ef31dc2f14f478b3a18ba79ecb090dc62d1279dc7550d8d3c3e2cb859b24e63c3a79cc0a909391a0e34184d09e6f0f8c7ff86b89e6b17fc64b88f30e261b4a797c4771f613c762dd93149e371d0c11b84e89be73da46f984511ed938b67168d209e3323cc36743918ec60e443a44f1786b60fc2778c6071de13c4e09c84ee9e231bec8d64947807a44644a34e35802638d2784c23d1e0b0e1c3a446af801203621c8c5bf08961abc1c84ef3887604b2778c3e505cd3b8e47684729dc33a1435f8e889dbf151c2254edd80da0ab276bc255041d3b5639d83e1072939e63888e7891a71d8c76a870f11a53b5632482ff003a105431387630c521c3c35887489cef37342004e6982aa06da6c2ce691b0a115473b4ed387260e541ad83d09d9b07ec09f4ec98ec21f5a6abcd5724992f361e08bcc9d8f2c645068b451d821f5c81b8b0587462c12760ca7b163228345a58b4524be2c9a75fcaf5056539a67348e7108a6360a75bc3850e91370e89d86b3020d0c061808dc31de23c12754d2871b113a860238fe49d3f092c4c14e8185d639162bb8e44833306647084e798e2a1d22531c61b14c51ad62df84488d631ad435881069cdf0bfc00e841505be0f8c14b823c9ccb0bac72ec57f0691394630287489c9f42bc8994e4d83de3e8a722c57f0d7138f67808ee7089e3bba71ac01b032138c617f801d082a0bac0c48e2c9c5f0f8c1fd4c9f87c602bc64f4e2d87c608f2700c70f0e261d226c0cd811cb6114472e4dd79b9a492a270c06f09c136ce7d58f871bf6113c7004c659b6638b46328dd69c5b113c2288dde8da323cc3684e159d0a499473646bd8b8a1af26fec2d70c5906660cc8eae9bd71adc0c780a5067107e610181f9047937961298ffe85af23cc16b4dd58b4618ba6d5c1b30356029250dc1b3143306ac11e411d823a043c11e4589943238e42c48e369433163c2ca8e8e941f09540e9820e81bf037c38c47a1852e41423c2ca13141e28648f58a1a873f0e7c5a98b57074a044a1a9c35306ae3c1216ec599006e0b72066c03301991df633e91b88deb0bd43be40ad816202b43c244ef8d0a0d120a6c505029911d66d584751cf20bbc79d447585e20bd472641e78cce49520a6c60508e904ae20886f50e9100c609581e7006213bc3d0814c813302643be4dc59466133a6e1c30106b20d347af4dc1824632a26d5ce2f1de60bcc7644d9f9d9a38d41798f089aff076c0eb802489c313848a44567808a069c0d680a50ace035c0f98bc29af702c42394d758826060c11e4d6f84aa2f22216c15302c210b26b5c25901e608f26b4c07b048e0ee473783749acb0f747cb456791ca0294022856701ad35863b2852b0abd357e0c281b89ab310b4189412f860e04ba036c06d00d208f26a6c67520b50d461a88ea89a8702bc11e4d23847a23d46914d3da53e36e2498cf7115ce044c1d28ae88a8f151c49849478a8e251a2dfc5470b7d17de2a385f69a17151c6854d3b8a8e4c42691c54720790a3e2a3828e866b151c19a44f18a8e13c2008c547002134862a3926899ff151c9a54ce98a8e34ea0a8c54702a102962a380a48d07151c3414cdf8a8e4b8a643c54721a9320e2a391f88faf151c3eb47858a8e1e1263bc5471b3d31be2a390668177151c05d46858a8e1a125e4c54722e104ee2a3813a8a13151c28443898a8e0e225e1c54720f51a3e2a3868e95eb151c84148d38a8e234a562c54720610b5e2a382d69567151c80741318a8e04c23a4c5470e9108f62a3823c9467151c34190189313)) (q (ReplayFast.packedGroup 6 0x1d6420c411d82c2054c0124097812e1bd2025cb8321f22db2001c04b094a182c251867502461294001831500961b5408e818320f9047620f811c894719d409184a50946000c18a804b0bca182e56990f915b5179636a82b5023a17948c9837320a63e122f2cda923fe414c78292848a9721e4202441f9b5e2de41d08b6686e73b6c7bc82c71bd90ad615a8b790772288215ac3bb077e28520cccadb15aa4aa428e851f15c20fe4532419195a627e41d18ad081db0b0c15b8dc881970ad457a400381da000c3b1804b12120c54252819104b2128c3388123022a19a406583fb08221bc405d8199030635d435b8385036e076c66f927502a906661cb83cb0d561c642878a450331032e1cb8369078e0f048d380ca8323129407680030ec60c5402589f1094619c409181150cd2049433a837307a20f3c1b4835b128606442b486ef0da106461e883cf08260d9c1cb850f0e2239e471a8cdf03220e146ff8db91b920aec56b4373872e24240888d1126462c0c28787851c6a291451b8b7483231c643a4850f0d36152c93d84b1173503b600183f901da0f441e5804b1212104c305818304aa06dc08a81f51ae903b600183f9094a128c0258909062a04441e48123024240fc1cb81a9030a35dc287853301d9044620986ad1a163442001c04b1212064400184010822044420283c1078e32c412c8397062a12948d384a30197032c0cccb5116c62e448f58b8a82230964088808715da2862001c4a5000504760658b7516a22b6c5b18b9b052a175c48c40cba11a2d845bc8ad3083e2d3a04dc1f70239000e0c88259033219040c28003234e04540ae8bc907f9000e0c281e104b2064c0258909020246dc08c8111010a021c0d8860b15c6249c3a1834b09ce131425e8d330136179401a809501961e3c3c8901d0fa2000c1b98cba8c83064412c804b12120c54003860b0946048408a864107fa0f2c0c18bc88c830e5c1b483c107e641bc10786410a1e2912305c2590222161450c419983220e5c0258909062a0f141e383fd0822074c0cc860b207e057c48e8d770a1e14c425180ed81da29162588a4481db2e0c5a88adb16c62e2c0768b948c1704546f2453d8b7e3b7a0ccc259022206ac5e44191862a06441e883cf06d20d6c30584a5022a19a409286770332233c29e86d18826250c6e2460b83220f441ad8369079e0e5c12a8413062a012c25289430242045433486770c1607ec0ea8dc48c17083c368850f1c6906463058b6b024a19a408a804b121210044008411080a0f0c6588767062a1b3c991873b032207745f68dc4832310042088f17032208f271acd21096228740408ada9a4328540408ad2941f283c1fe4b6b8cea12942518767062a012c0f8932316d60f22305c04b1212182c20088010246128c1ae8f8496e3406c7664b6b872e0f0c1f98641211a29165b88b61169e47ac5b7460b84aa19c418a804b0946048408a86690cea4c8c3b386cf12121cec3a186ad07920da41b383f30b52348478c860b203608f41078e350a6211ba400c7670cce1b2c09546d1847a083c0b7850f0da119065a88b8b0c8220024a1c943032d20065ce8b7516a22b6c5c88b6316d61d4c14a88008da329143688b750ea22dea2a5cb7516e22de42a58a14948b1b445ba910114291b4625888f9143919be288851f14e518a628e8a448c4f18a4313866f0cda1b425f6c4a50a792f9e58c83a717cd28de7988a371d9e2fb27a5cd49022d3cc60ba88f89de3281c58983a315fd2f362028401066e2f3276ecb3b0a3229d2522c52314e9012e338804a945f28bc76e83ad076a291276ec113077e0eec5124ecf82ee23e275cc8f302553956208823c83cb3dc40f24db594f229a41d28a6a92032404761413b826204ec2684d7f8802101419b83f09a130bc417a8e5495df3ae46da4aed810a16146bf840095c70ff420283d1035613c252fd2a507a1233e202840106b63c422dac297004a04c40dc4421884216d2345ce1105863c0a1f7ca5f148105b67e788cf1a11012e33a816d00961d9c0f8c6ad0d9d012e090804a81db117c076404b87de07c41458ff3062a412c2b8800d068a012c33a812302da1d9c36a86cf0e760f2483783f107fa0fec29d8b0287df07c41b386750daa05b20f8c1f105f10d763b386cf0e860fba0f8c35d024619d418a84a302da1d9c36786a9264611147c18f87055e1d0c09286d5079204541f183dd047a06a40f88ae31b7e3b043458cf715cf0bd47804ae395de2b9c57191eb15d9351e71b82f31d9d34861728e351a410d761ae82f891ef2d1487c8b1886bb05b425183150246045433a8669024a1d9c1ae43ef8ece1b3c9918d4686bb3bc47ac8f831f0e10441f1823d0e921aac36a83c7032338d4174856f1fe20024006819082db128c0908315024619d4334867702da414c47b835d05163fcc825856d00121124775435d824a0454091812120a63b740c786b707de3bac038839306ba065a1f7c3ef23913b768298f051f0923de0b688f71dba0d9c1e54f05888a111c2b691fa9dbb048c76e4eeb9b0a31941798db29dbb06ec724c04b02ca3fca47bc8f702420f3c7244ec785163fcc2b7800b08e139f623691c708dd392645e89519e5a3dec1798e6091ef05b40918315209623dc1b392cb209523de0b684a30c4a414c0918121094a22f41e78edd1ee6) (ReplayFast.packedGroup 6 0x2b4a316c2230c5a28445178b6a8c5b088c3168003038a28c46f6462d844628bc00f828b06e61b0c95543538cea03aa111c35306660d4c1118353066625c21b6c321062e03cc8b2831286a7055c36a85c906a60db4578862d0cea2bca316c50f252a185c575436d86a6055c2878c970e720d4c518807d075e4a84380836d133e3b2431643538daa024c39c815706a6216c51586750b92143c51692950c2e289a42dc0810cea36e407685bd0da2178c2ce868b05ea0bc46c4885b1bb50d4e36a80930e72055c139835314623a5415e84c709963af44c090f0992f281c84c89fe9303325c09647398daa007c145898102ae143c39c8af109622ba239cc01f03ce0a2c76d800719361ce43b3876123be0ff41ee85b91c55260676d801f1bda4aac1b982730b7a260400185e29937007c1458edb000e079c3808f7d0e721f5c1ac8685068a04d47524c97a05221cc27184e50b8a3f6a3d3c01f1bda3b6c7bc84550ce23d947bd90170f4d31be35680ea93f7185432b499b940e43e44ff415782ae31bc1118971803e0a2c1b990972555088e6f68f7d1936088c7bd8671003e0a2c76d8f7d000e39541ac87391d4a04d44b88e6105de3cb464b8ce307ba1c4c1858ce8844737b464d801f05163b6c17a8e610242088c752835902262bc44fd91ed1335326e0e28adf00061b242f38f7898df055c1994a319c260d541ab8db9193636820abd2a10daa46c451881571efa37b47bb86d501263b6c950870125e63dec3828f3100061d9c0e287d705e20bd47968e611a2e1ce44c08c6e9e63007c2f185bd25562d245a2902d16311b4e7c086d298df2bc44cd8af713f61d442c5c07d0b1636e417a8e1082af4a848d886d502ae28c633685b882af28c438092f311ca1b548d883fd064231bc18b876702ae3cc41708dd294631c049508a2f23621b5400185b925e618b695086d52362000c2dc80930c5a291c3458a3107722f1430a8bc0948f2bc487c8ae88c5b1b54049862d24cd12462488db88c5b000c31683b3075a291c30a8a428c5b000c7f345b98da2167431685e30b7238027c0c76706413cc68d892a10e021f5c7f04e558bce3e047bc434782720d1a517ce551e6228ba7f4c67506413f9e8c28f609fcb12547c24fe189de0a0409a84ce9fab19d436a4fcd88da140e26884f909a90c6628184ce862f0c6418b4ae79d0a2b9c7e24fab9f2a23047834fa5a2fe2d0a7b1cf6308953e862cc8fcc9f2f15dc842864a9f230f941fe4f8d84e62c4a18cc003063137fe6ff82849ec7413c2df42fb81920bea102c20503f608f2767c503099923d65808615074d09be13788f4971708040fb823c827304e45c54d2384d60e0c6914ecd8ed24d02762c3d107921da40f84e5f83aa3b125d3cf63174e3b3c23b8e5e9b5336a47664ec58a623b5a1b6c3b306d922ee76288ba9f0f39442364f8395d242345784e5596ae28441dc8ace9177289c1dc8bb68687134426a8dad09f222ea09ec13d027239541a14f818226175c96d4c3f987e2c8c2e88b249eb339442394f3187660eb450a46018c02181456285de9d8b0ecc1d68a3c9ca3180472841a1828e0682517d12113f10cce5178ec5066628e61de8a3886670ccc58b4f239d920f22789c7d71d7d3c163eb83c89def34443184ecf9ec6396a6ffc03b1bfd36a62eb8da918353b366d48b149c6b1c9488d4e2191e64682706c49524063ad251dc3b9074228ea582cc1f1e8d0e9e5828b5083230e9c0c84e07943e0ee456e4daf9c0e28246d78b149c0f473c99d46d18aee15bc2f143a78da22d841d38a149bff00cc01b8e208947128c50a4dd78e7a37266e68f169b871cec39886ce95f72e1c50b8b6d221a2e0a2f0c5790bc12b2e87c8a6a826704cc57d496d92da2b2c2eb8a769b5f0ef45a34da98baa174458b45d3956e174c55c4d6b8eb235aa6c3c4d509a214a42614d7f9b9a38022bdcfaf0af63e426b7c7530f0d04ae3b3812a9ad70ef491647bb82d21eea0a8c25302a134ce11b8f129a17000c6eb49578a3e255a3d4c75d219910762bf841c8d131a243d442a5882a35aa065c2930195098e13182a499ef048c18a4cbb85ea4cda641c25325bd307e2fc8c828673492419c4beda42235fa5f3cb83211a2db215ac2b525892e563ce87dc946b134426a853109852576005895c826704cc51a4a47875a0ecc5234b9198321d4460f43ef87de2e4245cc01311710fbe1f783b9077e305a5c8cb1316860ef450348cb91963f2246ed24911b90b5e8d882d692cb25945904b8b827a08f25b5c0811bd928d651e83a114692d9e55583a915352d465f38a46960b2c145064af58fc6484a45bce3309023bda440c753110222da360c74d0d221b02576cbb7178a20645de41898312139a571cfc11f42114c70640998902026256bc24b147928de28e8a36948b29146c384791b1d2916243847b1c0d037606e84d4946f1d4484f9238944348ac5108a3916f128667bc8f6b003e4a142298a13a3a237b24a1cdc30e9124763f88ac49233072412c806d1ad622e243cc36f07ea0d221dac3b50c822de23d4c3e106851e46058846e8f1f034406980248f0b2dec28e8b6c8e870f841ad8ce88deb10146b783fc8da30ee41d08a128c830eb41dd81128bcb0ee484644a5a11a2e6a251d08d14390c569618cf71e460ae4780416182ee068c42587a882a7))))) (q (q (q (ReplayFast.packedGroup 6 0x156c13484d5244a134434685290aba1004519840505c20b7c1f28943050e38c20e1c15505f2033c0aa8f37046e0c5c66b8ebb066636bc17f834b0c2e070a11bc017019e0b240aa8f3700061dac24f868d062e3aec45e830719360e4c7544155802e04a609083210ed64362013c0710725005e0aa86d5002e0554013822b037641ac0b282370e1e1c4c094907d04b2060c0c281e50a7a37b42b28f78825304a41904237825218c400b41298ce2005e013910902aa1b5411b8017004e0c8483e818302522b6c56f8add15a62b441d2902c8253009c11b832120fa060c0dd8cb5076a048409443b5862e009c11b832104b206ec0cc83b4857b39bc1fd429f82ca058c7378402846f009c0dd815f053e000c00b823715b626642f98ad2846f009c0dd8cb5046e0be214fc1550daa009c18b830705fe08dc0aa8017037632d415e909307aa3cdc7b892b9038643e414f8b1687ab2b6c56f8ad3123e2b421c5c003095109fe0748928846f009c0dd815f0d5d05567f4802704fe490c3fd930b02aa19d464b4155804e41ac1158fe904b208dc171827f254206643fd81bb04da479424e80b302a908de33a8027030a41f4190422b845608dc0de42d585520c5a13fc02703764cd42e48199002e19d42f092d9062e0c843fd907d03060614985827f06261a1c090812915b62b7c5698ad115b209441d2928e84ff009c33a83210ff60c5c96c81bb02ca057c0aa82df07f5066611490b682af09fc4d34017802e1b5416a4017804e001c8358157004e06ec16a80fb02be005a07dc0fb0006325a00bc027062e0c2400b825903764b2c0cc40fb862e0c8407d838a876b05940ccc3fb02c639ba00bc3170616009c0dd82d5002e0c842ee85db02ca06621c5c66706250b8e2dd8ede85af43c45b582f51b010b5601381bb1c92033c16442bd86c6211a0abc5bd02ad0ac632083b516ad06661fd840505c20b5a094c1291c55055e48c8fe880bb130415b82c300ba35f2094c16503c9025e1718312804f025c36a8097004e0ad490282c920a61372076c64d0bb203f494b4097812e19b42ce8027121218aa04bc5c9004e242433a85e70da2025c829859f0bc638842de80ed15b627e456e8ae104961d6c2ac8871112a124432b40978cea1b442f3802702ae04a4090811523ca4a840cc80971fee4cd42d0800b0bc616ec6d6849c812f0ac404080971c2237dc2438d888333009c0cc81568563179c4fc8a1f142e44740c882b10e023b2204bc101069603b40408ea31c2236246dc80971bb50ac6345861314460ee45bd40478a023b3a013c2b10daa009c1588047000e16e2013c2b10daa009c2cf90530562011c0ab82bd05f24a8436885e3214e16ec25384351c9a127215ed0b1004d03b607692aa804f0ac436a8027008e167415e826b0c550af602382b1004e4a842ce8a311421009e15886d5004e3a8c02385bd0b164a8c17c402785621b54158804702ae0e2c16a82691fee4cd42d08361004e1e0c36885e31c4216ec6d388f50ae60af46fb8da11c260f546f345739e3e3a6c7938f1507ab164c3fb42d582ae011c1c5858b000e03b417c86d11eaa0b5470887e30b76178c190812507aa3b7c21491ff02650b561a5877705aa165493c82f50fa239b440f857320c51dde7198ee7090e24c22b9c61709064a9a1c5cded1eca007c22885e30b763daa158c047000e055c4c082b120a6168c2b98631086a0e2a2b9c2b11302168c02383211a1628441c7c5ff1ba90ac64c08777008e001c1c78f8510e604b415886b719c50e4e8ff84451b26170c1c9438f871e055c02387771302162c26e90350c623aec6e683f50ae63e8c5084c9b8192031c4c549818eee26048298c9b1f8a384422a8f9299371ddc4c0905309ba011c64d8dae93031ddc02381570696162c17c8f371d4636bc18b82ff1936070a14fc29f05ea3b820e1cfc51c223c947818ced038633023bbc0470bcd162e090838f808e0c82101c64d0405011e7ea804682d7112c009816a808f055c2c590530cea011c1c78ea30ce20d847758ef310e50e3e33a858b02ae414c26e8f8506c222f41c784e1071913766f684dd1ef1011e33a858b20a6000c00381570eee3e14023812c8f4f11e47d647779d42162a357c00301b519ee27f904e8b17162c751867b06e719c417c42c986e60b2416289808cf7162c7518317061a19c4324800302ae31c445e928d01b607dc103838906dd162e0018675062a1e9c1f7867121f22c5c4ff899f0eae162a12fcdb908a63bba101c0fd062505ae00186af0895011e82988e50eee011c2b6867b056605ac6f584d50406097a750c047000619a475080d901460c4c18b4ea3860e0c5a72ac07b13ad05ae472816902d6097c6f54e3b860e3a8a27ec013002a13f42a34d178026077c0364ce39c0218c264dc6171d75325e9508a1096d70adc16182f51af924ee71d893b1da118ae2f386d11c4218aa316c62d149d28c61368f348b734a842dc4a2ba08212c2513d1af18050d2609c834894230c84508831687170dbc38b83f5099e0c848e9838b1afd284608a83128d33048483f469382420c822b1c6990ac61a4a235c46b080126061618e0e92e3081c6ab485b85c20c5a39cc30b24d512463098ad481db03b4248462d8c2a294a2abd0c90aad088e408889513f5055e11181570c5a2b6c517850f0962) (q (ReplayFast.packedGroup 6 0x38443e78ccb111a25bc6f34ccb9b22229c6f14cc1850649e47d04c7784b2048c0db8181153241bc6ba934900060f2c20283fb0ec21bc475f8cc10b3e31da660c31705fe00747498d11142239bc170843311e52dfe5bf8b87170a3f5c5be48af9f763f1c75688af1e0126260c181b692d335d41e547ef8a9e25a428f898889df1fbc27749cb8fde272c12389cc993707447ec8e451eb1325e5a08b210c262d1262bc6690681306e574909915e1304e1788e5693971fbc2778a4088db272c4e6851313a1025e2098f8708de11b41c2809697e715c451a4785a11a1e1225ecdfb1bea12046c14189803612f40c44b6b9c8233046c446b99a52255492386b91c0113be1278e9e86830d0427749bd937212c44de407380a235dc1078073124d2b2678883810b0d25f64be89ea9587384c6f3834f1b71040e123810292b318a45b58a7a923f247c4ac8ab51592145c5614bcb9d0a36241638e3296d7147c5a24a319462044a216c229046a10b40dc4aa5a4fa432a4c4caa70a222a922eec5dd16d5255e118898885db44a4176491f92ae247a3a1c7310e85026617a8098812f03dc04b43118c060c420a6c0b102992dc6287813e96d71d9c75c4b6783ee2dc24c4c22513111d0e39e874296b32fcc95c431d84060c725a8c00b19951ce639c8748961f032406389949603031456a43eb87d61d2257ac0c316b12b663ae8ba4931f031c4c74311862248c254fcc5b211a306a51dc24f24750ea61dd83a9138128c654983bd13d10aee021804f1c1236dc15d8dc6923f49c448f4943a4ae2a8a48dc94312362ab2343c2290d0d02d60e880b49303002c239497f80ca32a2034c8730bb201a2002c4af000925d64b685230fc5250e28c85231825246e28b8aa491f73e9c709434188220d021ffc3ff0822246a176c8e505da23ea48dc23d12361d224a0c4cd1232130a48fcc3d0a32315a48cd28909a924262e3849c91eb1c9432c48d584b639a22e0c22d07be0e521f6c5d10cae3fec79d42ad86fe0e041f687b1047901a68c982ad0b8201a424e466f8cde3b72464c8d5036d211e25590db094d1fee0d4823c87db08f41f683468fef4bc45ad47e78ea64c023bbc7771f551f8e8be8b488d2f1a5c941478384fa40a41e547779f2a3a2c23d8fb48daf3f741a2817f036d1abe06281048d2f433c32b46938bfa35ea09ec13d06891a2e10188730bb116860af908085630ac42d043eb8c0e0fac4ba8cfe8c8319046da4687845e08ec29e466794d603144cf464196ce0eec1d08a9e8c5726cc0628a8a8be7275c0618ab48bc7093c4a045e1862e19a418945b98c361a5a2d0cad315be0ec456740f98a8e08f44bd80f90049164e5ea8b0e8b1b415c2b0458b8156350a2b9c0a51795159609a8ce8850f000c14344ff93ce0e8c53f44df96f642345ce44dd980e423461e44918ea64ca221dcc9b14da030c4d0441f9ca21f52201c07d13fd028e0518f3887ab26bc84689b2876b26bc4db83bd12fd059e1148167041d0e9e5a2908d163106460c883a7090a121c7bf43a79cce120c73142c98de20fea15aca81018a26ba11bc61b0dc628da039c22f00e5070e28a84b083233da47b384891cb503ee2ca84df050901765a18b1307622bc200bc01700ba08dc338805d81f61b540c880fb00ba005c18b81c30006097407982c915be1b2415a906b037635d421a816503ca007a15ac2b51ef10b2607d819120a60b220e1c19100ba005c190876b038606ec10ac25b0996157a0ccc0151a2d064607d86d503220664835801704b635d402e821505bf107c964421583220854190801704b606f446480fb09420b7a0c8c007042a03ec02e801706420e9c3b48ecd20ee1b5c25081910d56337c50c43a781f6017415a84dc873f184c6d943938baa2e7a10ac0fb0daa005c02e82150376096c0cc906b1aea0e4c0b2839e8727005c07d821504b606f424f88c905bf364c50c4215802e03ec001805d038a085476681911bd90a1e8cd80da842b017400181c3838a0ad46f640fb80ba005c48480cf01f6167c33a81c281f7005c067876900ba172418b86750da20c84950825d0942045486d81210726085416f906b1aea1fec98580fb0376005c8cd828685bf1f9c0c842159ee62b545b68b8516fa0b7c3d4863911922264397821516fd0e4e3b480070c4a11c42368a11002613fc78942df95aa2db45c28a1716fa16343d4415595ba1244570405d82aa017436a422b8ce21a4a02ec05d02b7167433686d10c5d01760aa86d502aa005c02e81bb0f8a132c02e80170bea01740dd8017025219d40cc906b04b635d40de8181261608ac46482e3266a056c6d342d796a228ec1d3405d802e055402e859f0cea241c0e1c6d111e6467a02ec01702aa0c5c17f801d0cea04a4368815d233e23cc2d08007002e05543b4919f0d561c0466f86ad038604cc17c8cd70c4a2bd430b805d1601070e003801702aa1da48cf86ab0e02337c190825d1c56335c6f9912d02b70b5c7f34155802e09a40aa81c3037632d417c8017038606640dd831702b60a1a0aec4a1093e0c820adc25b03c6056c0ae829f9cde0ff2143c25b0bea0a7a0e1c017038609a63388237a06a0c8486d87650c61070e0aa8017019e070c829823712a20ccc45e83611f0a10ec013812d093e4b4c5084237838632d48298007002e0c5c185830909aa) (ReplayFast.packedGroup 6 0xdfc023823c8c5b324c0a48b748b7f05243c28b74894b12945bc45858c36185c60e8acd174a31622c1c0010006298c00080030c590e566ef8dbd1c0a368c6818e1a806347bc74c8efb00623bfa1a3c34707290af677684b1057903be72880ee8afb00040018a1f173214165cf910d16ed12f60fa87fa853f0a7c18b444ba1322eda04cc0991e01111e5e587a515c50fa60018dd714210f7e3b290da875b16fc225409981323eba1cdd219168e1d6c5a14393948a12f2058c497015f02c405787b080b32c945918b1d1fae2c6a025cda900b2012a152ce2b0d720afc162890c837f3c3c0df42599c2e3ea42298fca815f14142394085875a0e6c5b04051861e3ada023c0af07d2323c1a340018246048412c804702be469c0008051207e06ec0bf8bf308810146023815f04b2469c000800300a240fc0bf854d14690146000804702be014472f8259234e000c641903f153206ec9a4853b0a6e05fc04283c70eda0c5c2688a351466160c1858fb31191021612c8001008e057c0dd8085207e060c0288c830a762a643458316851f120c79741db8ab61db2023c1210246011c00b41cd839a4b320ebcae10c262b720e6c6c90725058e38e8c6505de3612023c123008d017e2808790808f017c1b5804704b2017c8968cb0808f017c02381a9000607340b18f1d2559058e02f81650352058c02381cd062e03cc15282ff003a10140eb871325f20f2a0e6c05f02ca058c0238259062e1e0c07984c70399011e00181db0da209641ef805f0352000418b82a5062e129c2ec828f008e11ca0edc0030002017c0b281a902c60f7c0ed8115062e0a9417f840507f6075c9368e2f1e220f2c3e08941206a385449990f11b4e229c632441d8ee61ae422a8c6687bf017c0b281a9062e0a9408a8e2f05c704b4189820324ed017e171805f04b206dc0bf91a70002000c18b836705163fcc2b8800b0686361c2ec84a685c7017c12c906f2692469c76f856d08810af65138b6c81bb03747388e8f09063a2a06ec0dd1f3212147e540dd8912121c7ca4085836e060c20e86d680bf021412c81b7234e4d2454c906f00021354268817f01ba0af4001903506b60f1c1a592fd088e017a15ecf171bae1c542978a32810b09640db818320de2a64000805109a20a0404241db920e3e120ebc3fb07c6075c0ed83df1ebe1fb2078c2a9232203c2000c123000109be1338eb50d6641ca000c001002d050e35c8c6708a611d2043c3dd1cba3382042c317057a152a000c2e302320b8c0438085035600040a1826f054a0c5a0a1c2e3010e0964000815f010a06ac8e885750b0a249c26281430afa15e6003823c85c70484000815f04b2397c17193491532469c8378d751a1a0d6c36b85790afe15c412c8003094e3b7c7f8800b08e64b4c24e468b87fa0f2c7378dc31ba10b8e000815f190614ec8378d0d1cbe414c12c8a990006129c8378d75036e469c9a4826d05c61a2c67b81c900d215b42bb89811fe10b8e2cf932705c6242454f468b84b22a6400184a71906143c0db818120de35d48d3934906021e242f3868a8f130f1c60d468b80061db434585c7062e0f2c2ec83f31ec51a2e3458203062d03c622280f08d170e5c66b860b0d161e2435c493391f62acc4998f009567097c1a78de708a63d3254fc59f0d8649545084975958a179a457c8af1d15000608a800102c64c3c0b284cb04b20732499c34f1eb522be7838fcb01323ed20e6c007062e32c41fd8ab30de2076c0e692f307951e96244847f1f6107360e6840507f6344c73781d71ebe0c4a3c4d08d1b511a2e5a18b131682054c142c5d125e109b62d1862f248e34a498785fd001245aa02cc5d70baa2a7a025d08d1f49000663b836704b2048c0db906f00064bf400084471bae09b40018123153209640db8c7706ce4bf4000844720de375c50881c90aee37542b681810d7a469c09683171aea4d247f8800b050a0164253868b08e6233c73c804b0d733d146718d4680972b8c0258bcb09121ee202cc28504b2048c0db8c7706ce0d6c00192fd0002111c8378dd7142207242bb8dd50af2469c7e9817f032644b4467840109860f4c02c8ce3115d0a1612c8123036e31dc1e3836706b6000c97e8001088e41bc6eb8a11039215dc6ea91a7025a0c5c17f834b0d721bfc142825e8d73000c61f80830f71111e54c825920de35d471d83148107175c5d14001800631dc97e835b06ce0f1c1a58259024606dc83780830002375c001826da02e15b40e48a108003048c63b834b078e0d9c1ad800325fa020c54c825920de35d48d393490002168c35c8630800309640db8fd3030241bc8d381930202111c89684a104da0002223c2f90c1509b60018c3f225a3c5c4ba86db1b5225b43f182432236184c7b0408384b209b40418049014e24ca041c003071e017e12c81b7062e0bfc54c906f1aea38ec7e98181234e2dac02f8ae70c15017e7e98259036e06048d38193020244b425080018802111c1e9805919821f440008e0e80b33c3474b805f1db100063d28789010601640008ea696d70b3c0018c3f16d6045c6a184a10c1634247194d43888e097a5b5c003187e09643e48fef16d644b46d4896d0fc6377440687e9259a345e30d82fa96d7182c5b58d09819225b2671cd091e89332e5bc8a8f170e35045cd42859fa60b1c2c78c67050a))) (q (q (ReplayFast.packedGroup 6 0x203c3d6830582ee4a4a0c6c4a9151e13cc4c68a83031a2a342508a8504ba064c5408249060a29f420a839709fe13760138da4882b1d7420d850d10262a4441e8d6109b90c1654084a1150a18e412e8305082a03cc2c284ff0af916163b48da505ce01c40138685055a3db497d44f392ee06362548a8f0d561da4001898d048e01f424f8a8501d213cc0c6855f1502089c972843720561e5441b84930e3e23fc53244f38006263418287490f963c6c53e8a81086e31b20c6c49f0d5613cc0c685db1a2913ce36d850f0006263424f8a85150612bc27d8a8908be13cc42688588a1b18e449b44dd9bde2a22254c4dd0952263227bc49f150913760018a8d0ba22a0425dc3bd0fed12a6540844d848e01f43ac83bd26064652182c44d151e0c1454680030c8e19244c68a8514fa12a44f3807d048e40ac3cc87950f5a213c41b827b24462f6453f8a87086e3692254c305151a192453e8647150a000c4c6844d151e12a454584bb150e1a7c21c8851107220fc427879f09b6084c24d902a89770c1484a8a8c89530c145468003131a11342c28a8e860b113454786370e8244dc44c883d0976263426e89e7060a3f5c2548d2a89bb12ec4c6844d151e18dc89b88990f3a01f412389132056039c26e44bb889a2a3c2e886370002279c5408249077a1cba226c669089a0004255844d0c9a0004334831a893701fc532449781d240ac4258794889b3a4c2e48669151a11345458735092e097425090db225a126c54244979d26279c334898d012201f425580db1c96197c24b83931505113647e854f089a279c000898d049e13dc287850d151a191c3218649150a29f42c98a910ea220ec7498a87097623622c9c7470e7a1d042fb92f28a1b1d042c991a10a19164e2a7844d13ce00044c6824f0c6e0e5c2beca810d022992286c54f089a279c31b8001131a093c28644f78a9e11344f38001131a18dc27b8a8d0dbe175453244f789ee1d7c54044f78a9e11344f38001131a191c54280e90c9229f412786370e8220ec6cd84a9950e10dc463449b8a522a0c54884f715111136545844d151e15f454580030c8e12a2226ca8b09362a34323844d1509126e125863717610c16542864d14fa039c4f3864d14fa191c54686370e82126c54391370ba20c144498293115a016c1cb89bf14fe053c540458583b221dc40a8a8126862992254c54f095115f6546875b049618dc3a0921d10e2225432d85c91a22143654885a71505137653e864d15091136001898d0eae327403d8a64888f01d400b42e985d21d221f4cc1f1bf90e6e8b28738872b22ec5868a01075e2baa19dce1f1c4e0bc470e42bd857a30041248a4c857b094456b42a79fa20a9c9198f9285773fac08242af8122005a153c48509063a1a09bc5bb026d096629484b9122e157c39d9228847b1d241c08d3a811b003400a808c83b71a0c6c341d783c612b20e7c91b1285055603e84a281e30e1415740958b262be2041ca270c361b5a039cea3062901667f381548063075c0f0834b072e0004001810106ce0fe41f983cf02420c5c08a80310eda01642878205070e0e0c039808311c236fc24080f106163e8c3a48aef22ca165417a80950f1903c61898e190c6e16fc2be4083872e01cc001876d0736182c7f388f705f20c2c3a486db0e1628dc4629127162501ce00080031eea0af46df405983ae0fe400180310eda045418b825506ce00041e7812106b60d2c1cb8ed703aa01640398ea30616065c6e240739dae07540e88d7700061db400083cf072e04043f683851eb2076c001804a80b33b5c0ea800100062bec7ba80591d4636ec6df90750c2a137202cc003187e1ae2018c1d7022a0c5c1b38001079e04841ad84a10a6e0dc41fc834b0002000c0808d771dae073c0ea901b00b22d9c0ed81cd00e63a8c7aa8197067646442b780f1089a130c7f880831fce00c412c4083810636fa018cfd300063f9c35186c9054e3fbc3e48117006101ce3f680710285016676b901b03aa073c6bb82ff003a09540008003187e08f4751819706764644078844d16fe016426188e11b7e160c0408927057601ca11ec6b9072a2b540408a1683af0d9c1a5839703ae0fd4090823d07d23e8c0018101009602621f4c23d02420d9c1cb800307d2012c35c43e98002000c2be8ccb039a1d5497884191a42383a11ed14503ad076e3c288ae83af00040018317022a04941e7840103ae1db40ed830b07c60f9478441db80061db42008125094e080c1c1805107ce34da0ebc40100020f3c0928115062e0d6c1b38397000612840eb8ea306160f8c1f28625032e08f41c38d930e921d2c0ed850d062a000c02c87b91ec22e8c2c2868a83af00041e78115062e0d6c1b381d707d208b43f641d7919e12842008001079e049408a8121062e000c1c1838500e20c3c11e81c10f220f9c3d8874b03b60b9c0eb84470d7225b461f8da90c0e1fd2223c003088e2dfa0ebc00300b2050c0eb87b88f4b0e4c16384c08f1305ec59b47858f0a11fc2448fb88f0b39fc23e8e8e8c0f25b429185d70baa317a174c60705d11e0e10383691aad1d9639391b48e3b11f47c44715978e2d745e98bbf152e2b645e746d78c2e3072364d29d1b1d1a8e6e78f2b08a63c8204ccfc501323a12316d0f9150116fe26f86130b7e18b2345c2850ba21a8c5d48fae808f) (ReplayFast.packedGroup 6 0xe4600383908ce7001c35a4603800e3afa2c5c0071bc901b6003806c8afb001c5194565800e25ea2a3c0070a8d14260038cfe897b001c67440a5800e029223ac00719bd0fae0038c8686ff001c284435f800e2b12098c00702610c46003874885c3458425c8f288417091c885419781fe0ff209ac6ad078a000436940238492008a059c00708e901ee51e807b1619011e003836905c2011c3e583cb07a212f47178d74808f001c1b48ea3008e1b2c3668ac50afa0e6c1f28321001602cc1fd83fd055a426c10586eb032e3fe44a040f19d823842023c007026a0d7c1a080470d9a0c4407883eb158a15941bf8ed48623180c1858ce0808f0d7c09a83410f96011c1af83ca808f001c1bf80470b16429c18483110ce6177a3e5c1af07a11d965d885d10ec91f0e9418fcf18711f061de848c8f6b09041218a3d00022722008c18300211ec62ae84d48f4f096c802479f8d5645823c6c76b0d710c66003804323a22574643856f08e6346418c433f808619b2083c33f020e0f2a3c5ce5516410ba617887b481e3001c3e18307002603c4174404b809617f22cec0070b3901360268cc48a7b175c29e478586d20f423bac247210e459a188c00706220ba23b6d14b1a5d17762ee899112f91d5603f808113091d2e0018001141100c600185e700611d1e27c85c6882700040188413079d1d0e12686a10a7917f62fe8c628b3b04642ce471782460a0a049c0930d9d1a3e20986b70d1d1a665818d108d173ebc2408e850d323ebc23e8fc08ae7046c2b385728c1f061405287168ae7424430781690ae516e61ac85910cfa409442488410fa622742dc88688b07160c000800322f108c611782308c9f180c3274573800e1a2a254c0070ae508ee12484a881df08ec0774189801a06222b3c0070acd0d063a0834089df272c2a784ee8e7f1cfc3a145bd800616f2128c2510a9e27c40008a3a8e73104c691471780023242385c9f90002266236fc25d0a524b7235cc25b0a52157a07dc03301f51a1627b91748bc310ec0c68b011331177611f82410486260a2dec04b18d1139e0038b048893139c27285c3089105560aa83d48b6716cc3ae8753188116ce601874f180d15fe08e90908ae30dbc0f791d28a27372c3c586de87d302a4472803d05da022c14b81f884d716f413583e889e301948214475958a005a225c03d263910462408eaa8117022c307806100c607e21f8c6e10a2642aa144c0db02d20a221a2c18b071906de000831e827b1784190412b88962f1a07fc253000210440e9815f027a0d140db84f103722f0c365849b11ca04ac323864912ba03fa1a2c13d02be000447283450376200424d434587e604f40af823504a616cc0e980010356430438092a1068a0fc41898bd11a650d160d592a1027a0004472832110b6177209ec6d5020f074c08381ab09e204f46e183f105c30c2418b413d8002239409e857f0ae23c643b3849a827b041c000825302be16cc1e3808d0689041e0af8a99078e094c20880011d26041c7c0813c853f0a7c59d8b11167e24fc58f429f853e2d1428b8b20853f14444af410787ee057c995817f265a2a641e381d304a60004472849b0ece370c36783f10d521a9c51a8317053e0b842198106889f1ae423a844f0ee5193e185864e846308b41188e2c8987048c26145a7855a005a261c017066b00041e842e382a2012c000868523fa000c4aa87130e2e18bc9238c690bfa0cd487085a706d2133c26186ab05c5130e26180150d7a28422d3c7130b4d1a16003812300062c1400b413d8d0a04f236fc03305de482a36bc23f048628521b0c36120211a8e000868d0ed60c82078c73b0e66032c07843418e660e041a0453d8eb20eec8ac42c3810209243ae85d5256a12a2150d07705423c4a114c3131ab208a411a853c85070e5c00b402d8b3200b41aa82c3050500ae0158359058e339a336c12325311676351904c871f19c41c743e98cda16741f4909c8d93019402a46a39b564162345c97300c200244ab81fd178515ce7a78207035e06a42b9409d813a0dd2340cbb31fc62ef2321c7a71f8518b6583908d1611182e03e89a08c0f150c2a08c288bef206c83145dba0ee1c622d2d0230f22083a2bdc8d91b8514f601f81b880971e8c091804b002d0b8e35b83ce809719c43188317000e049408a81230b4616742b7804b1b8634443b086ab1f0a14f47aa82e2809719c43188007024a04841cb81230002168c2d2859d079e012c67b83851afd012e000912d07163dd40258fe50af516fe5ba8c0101922a9a2d3c00107a207c41e442ad80020f220a8c123002d022601f8089034e054209ec2ad0279164e2b8856d0ee9161602092988afb000c47286cb123a04ac1fe450da2ca4bca1a3cbc9068d13fe3358f46894f157c3b584aa84df09bc30e438b8716129a24dc001064106360c689e700020c84532850d093613fa286ca81031a279c1cb83a114fe14341dd8a8e8a1b1ab41518bcc89372a0424d818d13ce00044c685f5093e2a446b78a84893706344f380010936263227fc62d151513ce3a884f3129913de438821d21d506360c68a8b14ca179454044f3843a42a2254c3b9083510560bb916682c303a40b0418d882a2634540818d150e05dc53283b922ce35a43d78a8d0f361c3427b4415950209240c68a8700062a3453283b916b6)) (q (ReplayFast.packedGroup 6 0x35cc02580390142112c6a84137801e35c40ad8039026d056e01a804b02b600ec67c828919b1056e0078d71026f03346b6411f99ba0a24680404b823e0484019804a823f022c019811f026d03362cb80cc823f00bc08f41378242328208fc121023735c42cb8033001e32dc65780cd890617dc292408b9a6a00d40458c850236056c22884551a8a03346b3411b990a00bc0078d6d08a211546a28d670b7602846a78209092a047c02f8564819b125409b805f071615742a3408b806a046c0458567019a056e0078d6d19b2353c01c80a0819b046c04582ed07d21a8c24c838a8143118c81d9208806b32b4019cd71071e00cc01a84870862356c6b8838f006600d42c8848720c62074431835f1ac635c41c78033019a121c050819d0a52056a0cec5410a7e30cc5c0849f1869033601a8591090e418c40e886306be150429f80cd1ac613e461b8535186504360918f32819b164423d8d4e806700cc69a838f1ae2414c26284c9019a32f466d870506be219c43188650fa622244519065021a25bc1a58cc31aca331a066cd71071e033469a905300661314264819d1ac60e3c0078d710a861c14244835f10ce218c3e98889087a04342328ce4833b33c46a88cd306be201421e40339a6a03341c78d710066352c259884910861f4c430835f1aa2132c8298cd3087a33c2019cd35071e35c42a1853f017a0d5c019819d042e30ac2448d630a8614fc298852f08cd085e8298d5b09ca138c23f822d0e76142c2658cd8833b02f40ce91770e6609620cec00f11ae414c1c78d710a8a150410b821f0442150c1138c21189212243098529188e357467e80030f1a16e44ed819d14a9089e8298543093e1284113839113a6278430989de87231cac10b82210e42150c1c88c31185a1c1429490bf1aba33f485d86f2872303145608613157d089e29682571b2e1cc42af40338a8a15042a1853f0066181c6258c45093e313430b8b8e806702f42a28541075600cc113861d14ad089e2a080bd0756089c82980b7093e12841c884cb09ca18741168a4b130e343406289ee87231cac2a0821704421c846ae91a919fa12cc52d8987109242fc61142278a1e12248d48a4a8067356c829867d0966139427182270e661acc2af84cb08fe32f46678033108a0e4466490fb197d11fe25988490fa610f467c4357a0a6209c41187d31ffa218c259835f06ae357421e84cb19a90eae27590530a8214fc5f7885518aa187452c87291a8a0eac41388230fa63ff437984b319e90eae1d58217043e1c841c888d12306114c3ff446798a22af430980c5189e000c4ee446582b6171c46b84b9186103366b8838f09021514233883110c614940668d391ffa12cc69880a1090215040ad85350a52127c61b8c351701056e2a085430a7e4c9461540cd8a8a119c4188ffd0966400c44288330fa61e4c24085ef0b221cac10b82210e4211940ad82f5019a1bcc85f861e82b7414c0ad446589021514233883110c614946b143918a8a150c906438f801e35b21afc4890a490d5e67e815b898a33d2050c5450a82150c4438c20809f031c61d404b824631aa007cd710456003c0258d35009e32b2025c04b1a9d013e2cb847a801f35c4115800f0096013c1c881450b46150c33091d1261e414c00680a11a0219ac27f91db0bbe25542fd835f0ec20a8c04781bb1a7a33ac43c8357145102861ac80a110d20bbc0ad838f1a1d028633887cf111a1f2480185a31baa18c463486ff0ac61aec2ef8d530142343a1c8c15b1965013e2d1843502b63372007d1f119b235c4115804b261e003c005800920a6168c8e886610a8214fc02783910a4e1194678847f19f9149e2a0853f18fa322423fc47f0a4d119698d8d4f0f92400c232847f1ac50e466538c9518d64c6c3e4900308a602846518c990bfe31a417586330de20e42027c22b0096414c98785a323a2131465685a31ae215040278d5b204a1dec424866319e11dee2a090251092210c3e9882f2636028463a8ce4809f013c640447b88f61dec23248058fa6219a3e6c769011d11e62de87a288c711e42314443904a110a38ec8ef16e90a3e147871d1f25190e3218f8e833b01f410590fd0339196e35f8d49100917b61af93128b2b3a041cd432982be320a111c2230f99068e03e824710de21c43d6879b034608741054327895e13d213cc811112a203c3fe87d900fe17543ae8657232a196c16682cb0b2a087407187270bda09e41bc832706520a6a29ec24d0a7920fe18886ef0e9120f603686028cb3185432c42f386760bcc17a8e90822f045c660483b9d5e388c17a8e9484cb0bbc13242bf85921c6215bc2bf056e0b14795460f8c1e0adc1628e42857f3c2c15f8ec28c1f38dc15f8e28800f001c3074031800e00c241cc00714350d26003834884d7001c135481b800e489a1f4c00707d1022e003808a815b001c0564347800e0d1a150c00705410e6e003839a847b001c11e43ad800e0eb20edc00703b5014600380509003001c64d47fb800e25d220fc007083d07e600381f881f3001c07c47f7800e3d8a0ccc007033113f600384fc8feb001c7ac413b800e04ea09cc0070271081600382048c03001c30047ed800e2e2a3e5c0071ca11d260038f868dd7001c48e46d3800e38022dac0070b69026e003809a8d9b001c73c4683800e1a0a35ac007128d) (ReplayFast.packedGroup 6 0x9943f2881f0edd00f6338801f088e37b40f38cf300ca08a433a86771ef20a841b6803d1e6e0dd41bfc5d7170d0db60f3844709e237b2114cedb0452111c6f686c903cd08a67bd865103ce39841ba8cbb0be217bc796812f1edd079e0f3801f088e284a0f3c22906fe3b6c00f84471bda048c0f386e90f463dec7b287030fa2207c1b688751cc10db6114837f1db6007c2238ded0246079c3748f650e061f4440f803b0f463dec01e931d06d908a61bf84471bda048c3d1838f209a3cda0f3c8e50cea431406781e70da202344ae831b1f0223cc1cd8228871f3cdc0538c7086ff111c6f6801f19e50dd62238ded003e474488e436da4123dba106c20d0c4207fe862801683eb07d40ff857886bf096c8d340338a5200ca1abc7550c1628021a9c25302be469a19dc76111d90bce179833b1d320bbc74e42ed819e19d42cf86c31fe2002c8e88e4b06da02ca172c69f0a790b0606882c10fd90b8618883e109790b561c18a1085673e7c7df84531c150ac624e838a850b3c8c1e8415782ae0ea4142428f881a10242058bda833306641594167845e059a144ca0d1412184c500428792222402142c9a7139e0e844e240a9803e4742024c0a90092346a0cbc197080909e625a8a0d077a2c6212ccaa51de1061e1cb825904f2000c4728627030d09e61cb81510641061e29d87610e32176c47287f10641026e04d81870f1d09661fc83328477002400982d511b908863288321142e185401187b5147a0884113d11b0e4a2ed2110cddd10222254290851b149a292c36f8a510ba227ea0dbc177048e01f424b40238442000c4c98a6d004606dc558869f0a7a2a8a110c0230d7629b42e98ab7044e06dc558869f1e7622d440a8aa3044e0dd45ad82211325089e551895b004506de0118aa3044e0ef40db89ec844f089c55a908d1545089e0118aa3044e27b411d8003089a264a11dcaa30046089c4f683bd0eb2092420d8285156d088600089ec8047008c87c8aa280472ae455a823b0cea000c4c9849f155e08844f6807d01d2008c55d8aa3044227b43a99195072e0962011c22113da000c4c9807d048e127c557902b0f321eb455189ed0006264c03e89030046044454e423b95722ad455b8a6d06422a8c3ae822113da08ec40888950f521284557425987463b3454e4221893629b40008993093e2abc03f8aa30e1a1e543cd8837102208841d092ff153908860008993049a03a420d82210e3e4374558422d8e4a4af20dbc397036e2ae411390f9156906de3558353036d089e00089930936127c5578227044201fc5364227872e0e9426e8a9c836f2adc1168227036d08b60008993120a08b41cb83c7078a0dd45368a9504f22a72116c22d10ee205400089930eba18ea116c00113262ad435590b5246e468448f4227800212ac3e2876904b609f435581850c9a03f426384690bea0ffa110c24d01d21e1c8158d1d0e3e1e5455c88370c46035210fc7592679085e11288cc8197032c87d416b80020f441e486ad07061b4c37a410b800223940c28d1f20e606e4033895d02150366969838b019e466c0018e4b019e16dc956838b024218dc09185c9000205ac10b818d0dae4a841cb872f16da348406c4217800616dc956864f2546048417c416b8006392c06785b7255a193c09092a302460be41c581210002000c5c28a1f15ba020406cc3930dbe3eca022c2bb03b100e633a816b050e00e41c5800301460364022804918c2036c3b38683264628d20b5c6651d25012e1c5809112ba1a8c8b440398cea1d9c001804b0d9e239435481fd007244a2025c6750096405c2b6932302d5012e33a876700061b3c39d86ab03fa1384343804b09a90826334831083fb1cec35583ac83f3018424e41f398321b1a09cc8b71e0504de09b84bd0036056409c41a7889e02120cec5f50715056e4fa89eb076227a20acc30905c9022e508808b062d04de18592588113022418b413587920aac508411f8352069c00b400f801e21f208dc00f22a103e6007878081af003c43f40cd801e21ea050c44d16e9021651782b1014204d40428ad307322b42052c06d056502865678b57145e0ac41d0813516a5022e02883ce80df0a3c321404b83f244a201cc06f002a01140f981fd01f100d63158b8280670964399873105c100be063818c805b14b40ea8257041d003e0198cad005e003c6b8802d098a00d46b68d630072353c025931f1909012e01780bd011500d601790b11acd00b601790b1006a359c016802f1ae233646ad84b310921f4c98d8ca519f100d64b08c84805b04840178573028a42c40248d71006a3214025811f096621243e9802d1a4a081c3c180d7035206bc052404b8ae63214025808b88a63512025c02f001e35c405e84cb1a9e358c01c8d6c806b356c264802f806a012c045800f1ae205642cb802f023604dc144815b0142033467d8d5508ee418c0ce88210fa600b2050c08b02b200d4017811b009604dc022800f1ae6028498e8d50833b35c400780cd0952349a0adc00f1ae233f40668d0482b335c40078d3f011634e401c8d2d006632840258cfb026f022c26a40358096022c019800f1ae200d46508d3f1a7231e401c844b1a5900e623e885e806b00d402588e50116003c09b8d73191200e466d828919fa00ec0508d51015233340f981fd02b20dfa01cc00f0116)))) (q (q (q (ReplayFast.packedGroup 6 0x3e02783c1072e0004007803b15f201fc4e0403b80021a8c0af86a10076267c4e689c711c6175c03c8757236a40541098211116622a4455877f0ff2200c3f4855102f20dec6ce850f05720cc41fc89d108da1b8c25b83db016e0b4c30c82fc80771a8403a86a300fe2c4c3ab918d251621bc229884f06a60252007c04f07820e5c351803b16262f842eb86a1001e0b2c3ed88b103e5003e02786a3078200ec5f08b130bae2fd4007832f06b60c72007c6a300760f045f08b1312c62fd400089cd001e0a3c4bc8293072e013c2eb827504ee1a8435182950bd60a6c0e580b8852b0d9c00082eb12ba0c52147c6a300760f045f08b13052a2eac02785d717ea00044e6839704a619e4198828f06920c764bc8f5a851f03f4147400f8d4600ec1e08be116260a545d58293072e00044e6804f0bae09d413b8bf50406003c147c28f181109d60608275020a2e5416642778bae09dc16687dd0fb62024458845b0b2e1b12147c0e906621b94147831d0212084c207431d9f361e52147c2190422367490b902a801f1a8c01d829307822f8458982951756080c604804f0d42175c4b18bf5051e0e5c18e81cb05361b9c31e83f91832003a18ec6a300762c4c1e08be117ea000402785d70d4227341cb80b9817207ce1fc81f2817322cc45a88ad10121e743ef8459020a0b3405c84210dce0ec201dc04f07820e5c0008757063a267c4e389c111c6175c3509015236a22cc45488b50426084440487f910061f7c6ce837b08b605e416683310b3600ec169800107f2447c4e8431d808a031c58688ef17bd013e1e386a30002054c02789cf00fe0c744e78105018e301218ec6a3182e00044e7879b10e246341fc831c809f054c1cb804f00fe42344f1404f872e42344f1824d082e204c3ce804f02090ec63cc88070cba04120bcc32f02f23672178d2050bae12920d7cd9f035e0bc417a8e5286831cec1a0429d853a007a05dcb0301750ce63248d58847708ec19c431d8ebe2e42161c479024619c418e902682b30ee416140af8f9602ba053c00b014d02ae0558158846308fc3da422584921f020c4c225046100860108188812f486c04b43ab83aa200215bc2b70e6d0e36472857e81631f2c058411982321ad219bc33707190dde00083ce86172bd44dd42218442079a122c02f136e03244cb4221805e03244d541538442054a121ce35257908865928b1704862d1c1108b4303c629e488188130f3a17d45058245134e3d443574245844245145a14153962e090c5a3822116862d2c0a986a3141609245928613257a18e44bb8b2f0942269a121c2211686090c53c81e316961a8c5058b25162e000c4d3824d15be031c4a488130f3a3d44082424395be2c5c00181e101b62c941218b4b134e030c1108b430a6a17d450580911ea2027c0828d8b0e3e1e54338849f106e363c597847d21d9090e00189a7164a09344a488130186148c41642278bc6458c10d893510d9088e18582eb0dda0c42110d0f9162d054e5a38b4b162e29e41218b250a46184c11341339412174450540bd947a02f41d540e5848a148430a86590e4a0dda05ec0bd14a604cc5278153130a28f450b82230ba229448cd822080ef01dc072919482a728f40998a4f0942292431c83b10046466c52891371136205475d8152876310240998a4f0942292431c80bd14a61d3c6ee863f101617242e88a510ed21b7c52586e1019a1a6c36740bd942e28f40998a4f0762078c011910310261ef43da85350eba44b41ef898501b6030c494821b03d205143d880bd05da2c0c6888e850ba229421d8ca3d075743e4526414b8d56052a1d4c8e907910e9637d87d6842b161c1fe4133842a293451e81331d764232099c2150cea28f41d2839718de04ca1d2d08d149908560018985147a09341d28a5114023aec24688130f3a08521d2c003093e29241d28a3d130a0d5c126902b0f36204420b43a58cea0e5c7668132842b1c3424f8a4880c71dac0018dc10122018c10a932e874347446e0838b12ba15bc771806684d30bb436a40bd84d202f21ccc3d10796096c4c440bd8716123c2d19053202e0bb433884ad020216f41cc80bd07420e9497c8c3f1e7e3c047d785131d090e9633887130c610e861c58671095a03d41364399871619c425685a31a161eac44b41fd83fa1b3a1a0c3411ba5029e00d80a71ab10e4e24a838b00be049c2ae855b0a8e19ca1c8d1d9147228b41d88a6085df27d41d78aaa835f3a341778f42832b06547888472835306a40d78578823b02b408e438f857e10121bac6490c8a191c45c926e86db2c8452683b918010c6e82e895086331d441a58319010a068a18cc34b010a092c2a78319243a40b4438889516da184c2e5920486334234174cb77000626ba0d1c1a323190b760a3818c85b7184c3a7869105ba3b94329872305b50b7634887270e4a487c36042dba08a1c1a150c1b300020c620fcc77d05b9019e03381f884cb061408584e8845316042ba862e805f031401741e78046263c0c6403d84a23234553401f888e37b40f380651b82111c6f681e700ca0154114801f088e37b40f38cf3024600f418d830718e23cb417f8f7b0d863de47b28edb0b3600ec730837505b640043e4888519721754174422983ce111c6f6801f007a3d946798edb024617f4751822b06363dbc7968e6105fe) (ReplayFast.packedGroup 6 0xfe402d825302be00ec1908763062e143c02e809d016e171c2d280fd0406031c4488fd90d2615bc376828b25e60eac02882a9036a32ac6548675034e0642063c7d50fda15dc0e440b780b602dc4b0832102be00e449240b780b600ec287815f1906143c18b82ff003a059c19080c7016e04f2063c50f11223d5464f856f23a22dc204ec50f04a6057c18b83210c921d8c17f801d234e357c2ce889102ce074404e80b7046604f41e58c9f0a1902de469897f16e102767ec85c70d1e3e5a02ed09b07f20174000815f11be08ac225833b124901761fc81d500ba02741718d12813b061c3778285003d017618b86ef0642192414282ae8077040c28e809d00b604cc14f89a5064200ec05b805d140e03345898753018d03360b781770f3e2cd2063cb13140e01f477a40b78ece0e5c02e82590cea4d0202ec03911bd00ee02d805d02d204cc081851d00760fbc5ac8253124100ee081851d0266054c02d805d053e0754589809d134a02dc07080c704a635d41f9803b15b5031e0a98b13089a281a05bcb13134a44f456d405d8a1e016c04e81030a3a04cc14f8b130ea626941268af100ba1c8c36d8f3d1b2e366425780b70522054a05bcb351626269407f863b140e203c0bb884f09b1017609981030a3a143c02d809d053e0c845898753081226940ea88e5018e017431d881310161e74066869b029e2b946f08817016e224403e8a06829f1d9c25f864906221bdc2bd405d820604cc04e851d15e22c4c4d2824d00b9031e09981030a3a2bc404e829f06422c4c4d2824d018e01764a9805d029e2202063c51d15e22694063814f8c362b6a063c7670c6e1c9c5898753049a18ec248880f10161ff44018adb018e1fac8898355069e086c10e837907b22bfc1d28b088267027419088e700b5040e04e805b135223dc58c919b02a61a8c2268a0c81c71b540a9409d813a23dc04e829f00b6143c28e8adb000600045038b41192e075407181531626092495e894912461c9c407881116561eb442788951036195c0b785c912722cd426d84d908a612bc4a5850b072e41da071c00316821d3c0008a07192e075435d85d101c6054c112880f101a213c450826323463cf4383895312d62bc204ec0010006016c8cd8153013a2d245068b190fc612ea04ec05b2336054c28780010006145c04e81331b52040c0198225101e213c2e88b371ad6114c910409da336054c0008003013a2cf450284bb162102768cd815304aa0004001803303aa038c04e88f114060a2434f814f13fa0ccc0b4820f0c6a08e4160414f87da1d2a04ec74d044a0ef404e880f10222cdc45688950c26461a071c0030bce054c12a8001162a038c0b4820f016e0842071c15306660b6c574409d8d3e0caa02dc09d12b2016c001800101c6145c2918a7314ee279453586df12da12ec0a940e3813a256402d8001000629ec5068b190a3208fc59f814f0dbe054c34f82790fc649ea02dc09d12b2143c0718a7b0a2e016c53940e3813a256428785230a3226a40a78b3f048203140b087c5141a2c640bc8af701c6070416b893c82c3054c4d48b190eb2072c31d8a0d10221e3444a8b4900b21f8c32b405b931629ac02d89e503ba05841d783a314ce038c534416193160934276816d02c229dc5ad880f0f5a10520b0c4ed02da262c24f8f5302c229ba0eec4ed02da05ec0a9405b94d60934276816d0f8a096c3c6815314ee184c0ee816512421904941880f115a016a0eeca6b14ce08b44964179963213b40a789a9075e05e44858b308383283458c89a901d22cc40e081cb01c6054a0e5c07d1ad5070650682d702f305dc58c89a9093e1dd45a4409d839605e404e850f0cde070419086710dde15a20e0c001140e08fc0018b4116262b6c88180c90c2e248c4078813101a2cac42787fd0f7a20d43f482fb059e09d40e081dd03d22c240a282d115ca3734101829304ee054c131850709a61174217848a84ef1bbc3b0814b0fae2cd412c918b15fd09d60018b412206203c4278001140e402c131815305c60cea131c4af0972462459a409d8a1e0f7c04e421380061d2c3c48b14842317440908e8483e70da401841038ba22cf204ec50f03961464190809d0dde1e8c2b4409d934603144d18103093e2cf458885f5140a01f4226809d02a60e5c1d182a315f9040e4d185f5140a01f44728b29095603a4485810316661e6c4088b11044a054c3e693230cca1baa0e5c17914ea072c8a28153131617d44f2844d14d5072e0bc8a750032262c2fa89e500fa024406d85e11b1105e628f8aca82db29c40198a72829f2cfc0198b3881c71ab41e1919e818312bc2a440bba28a000c2f38001002e0f4431880b986d2104a04ac8bd079e007a03cc3fb0176101203bc88f0799003e1e083c7072e1a8c000800f240a0bc403b8079136626dc0b689ac80f342345cd874316c501de4d78b610e3a2de2027c2bb0aa5003e1f983c1072e1a8c000804f001e1d6403b8419101e22b484689a51386175c0a74077801e013c1e0839700770934246880f115a1ff4427908d0eb21a8c03b803b0d42053c29e85cd0c5a24540bc807900ea114c5ea8353166901e6350824d091a204c3ce880f0ffa347440b8105043a038c060826306f500ee126848d1016200c409879d101e1f648468bdd15fe175c03f853d1a3a0b3408287230f65)) (q (ReplayFast.packedGroup 6 0x3ef2028c12300060c5403980690d7a0494028850100d902e60a8808b05da048c05c833481bb00143098c9709622c6206cc7a501771a2c8f44099862e048c05d80d90246026412e80f3002e000c8a286df01ba1fec368854d0dfa0f94508862107ce15e206ec7690d1a32c409d932103b50266091825d0242005c04592dd0ed21aec04c84a10002000c176905309963b146e193211fa60d2c23a9145098a050c66b80dd11f63aa433e8101022f097c78041018b320bd434a8dbf114a1f4c08b40dd9dfa0acc17a88e100b10266000809902a20d9c9868ec48133048c00b825d01324b74093409981b2000c06e8a11228a14a404c87fb0da2153498440998942048c2ad80991f0a049c6e1932108e902660908123228a128406c800301ba284431285bd008e000408082ed1d8a0d2c09387690d9e4c8435484450132175402c87b8824f048c05d40dd84ba048c00b80dd25ba05240a740dd8246097400b800101ba0bb40458003008e0a4c0ac84a100e2156c265814f03e2370c41e805f228a1ee434585d500b10376091825d0242005c04580010006011c14981590942036406e81630ff6049c2144163824612840388f8481bb022c96e85e7039a03720b0c08b002d056605e8b6d02b22b520adc901050e243a0a7c1230002022c0a740d98246036400080171d8a3a4c04581f2829f00c41e8414b87c63e8a0a4c369066904d60008003017a0af40cf87ad101e1f0c60084271805031e03e80c68267092412141198806267a088caa7028e2efa087c0010b0602f2056c1230322409c0878191174e0b0c256806501220c7c056825b2112085c898809c821f19c40c8404d86c60132056c1ad007e06c400088e5015a12642da4103811a0fac4ae81de81c7182432540e19462056c1db82ee81bf04847b940d39b7238447658d8881a31dac5f240cd86ce0f42003c25b000d031e127913309ee393a060c51d1fd902de12586d881171e8c08a80b7000616f4508816b06d209ac81a80010c621c4c387808b11d613541368846816f17e405b8317061e0bfc0608e7707a6000c32f86370a72000486285bd072e18346ea9035018e011c0a48ad31a4217543a28dbb11c237e470d82d92072404a063c0030bf2375405b8317061e4b4c39a87410cbe1cf429c8001218a16f40b184751d26297a060c0030c624b4c0f1838a816f000c05b80d30c6208a408782c107f20ab205bc7410cbe39dc05b8317061e17047498376816f1cf42de8dc8816b075c33a86710a76370c2b4409d861a35d4052409b86fe2b5202dcadb13f22b3c18c8ae080331484113400586422c5404d8a770e96000404e801902a636bc02d8213228a00cc5a48b3d000a40a204ed0f91681026e04e800103c6061c04d409d813a2c2c3a5824916921b8c5a48b23003a016488d409d813a00640a9409d813a0fdc5a4409d87e61d2c1de8af322e6203c40688ad11422c8c00e9234803300640a8405b83260f3c2f3805a80330e5c04e84a1165a2c8c00c885d0ed2466c85686df14ee2d2440c8b3c813b0e5c04dd08d168100663a58249102a106c7e78753168200645a4408f9f9224ec17a8c1280bb0a74071405b8daa0252028c12503322842023c49b143e014402e8051072e011c5c2849b143e2ddc1d18b650d5a467c02d405d811e2e7a028c49b143e01445c9805d013602744da8019173e05ec5bb409d808e2e1424d8a1f00a22e4c03e84150f5e1e6c357409b9742026c24d8a1f008e08fc0288b9312961eb44078ddd16ed026e56e849b0102287a02ec047170a016e5cc851f00b9011e5bb849b1c0e011c5cf818d0136016c5d0409b831a078c8468b9880b7016c8cd8b98808f06340288b930936287c0bb80471732078c5d0874d16ee09241de848d0eda203c0a28537109e493c267404796ee126c0238ba1030e2e1450f805117264bbc258880f0a22213c5cb80c12311011e24d8a1f170a011c4ce408f877e2b72037c5550d5d0146028849b143d017684c8b7680a301445bb8add0bca2e6202dc9451709014602881e31742095c5bb919b0a6e00cc5cf8b97077a113400f89b509422e145c6851708be3eb43dd85a480a3063411f805117422ddc02d8b6507461be45cc805d1bba204c41593470a3605cc36e84811709016e0288ba1031a2ddc6ee88131056063c0378b9f0f3e016a037c051174206345bb8ddd10261dfc17b83bd173200cc8148005172d01760198b9680b740a41938b9680a306340288b770ec2016c5cc814b011e2e5c1cb81c280b745141904051973e14145cc914516ee11344da404790ee20549778b768077079c110830a804b0a9c20f806e803b143c02d803b00ba01440a883f907ee0c5c07982550002000c17f801d0a1e0f241e886ad0ec2011c1118025013a026c8af404787f200041e883c90d5a0c5c079825505fe0074287800b002603444938739008e16f43698fb30169011e3b0850f1a260c4c02386ce804b00041e887610d5a0c5c079825500060bfc00e850f0fea088c04e878f004a02dc6898b71026a10cc06f40b78006139c77b409d862e062c1548a11068e4aec689405180b6143c01d8051016e1e8c18b8321013a061c324876303c606441d08016816f016c01d83f900a20c5c19082ff003a0f2408883d0813b0c841fc809d00720f4204ec2010232005a028c05b0076) (ReplayFast.packedGroup 6 0x16fc30b80b70132016c5ba8003182a300430b80770b7e00040188bbf00a2355c08a8125026241e47c68e3880ef000c04c805b182a00c45df8b7500b2014401587170a76048460086170166064409f807706d6171c0d78773090a38e4139801c816f0484713405b8002016c05e80b70002016c50a80031486185c3ad805900a200c401580b90e2e14ec0908191027e01dc1b58a3f0b8e14440d740b9828a28544f58d570a3e03247468407250102de000805b142a000c52186170062289405989eb0a3e0324497886d0fd24b9c4ff40b380b20144015812300061c5c29d8121032204fc1fb8ed71cbe3e8c7ec8fb30ade1bb422087fb0839016e090805b006202cc5498b5700062f0412580510056048c5db86170a3e032406c8e7308aa363a059c0030062016c5e0824b00b201440158717024214ec5db819100ee04fc5de845d0a22253c1fb91430d0101de028803106760cd202dc059016e092c03b80b300b601643b0805100620afc356876103e2172436c86370d9901de125800300ee303c05c8aa916aa14543db886d0aa502e602c80b78a76014402c805b022a095403b80b30056020401584cc8103344c3b0857d031e07d426a407780a2016c19d805880b7016c001800100620e441e8801e80b7016c12580590062000490e886d0f6e02e4040824b243a21ac401886f0f5a1d6c0598059006200043b28fb70d3a068410e821918162aac35b90e507ee30445fb8b5f0ee20f5c191807702350206125921d10da1edc02d80590062000404080b70173061c4b381a501c102de3b28152816700c409185a680b700c402d8b61073a0ab400f405b80620214001804700b618dc05b85d515a5016e001804704964874435880310de1f6402d875b00b200047648ad31a421bbc37885d5059a222c5b98b69069a1dc202dc003008e092c018800114421d945bc405980b2016c01880010729016e018840500b202640008003057a016c05c850f016612c40418c07180623d485540b3980202cc61e40b9824200c45078059017102ce2588c391dda090a039c0310985016e02c809917cd01660a8800300b2011c1cb805100560264091812100b60e2c03980bb092a0e7c26f407381320e2c969800100620f2400180730ff5016e000803100b2026400180470baa016a02cc12100b2014401582a680b3000c02c8051006214c409080dd0b8e3ecc17c828b1fe60ff40fd8a110b26002c0ca4073822a00c400186f51f220b5202cc40500630164091807300a200c404c838b1b9a00ac06e849501ca1c440598f8481cb00ac09082a680b3048c00b8051024607ca028c12302c100c60398dcd0056048c0a883690062014436586cd09a90146079815102460da401883c300e64bd407292f30d520d9c1cb807307ea373402c8099071601447a040f38246005c287802b256d0396688807281bb00ac090842881b3185c2ab407380060364039809918ba0164563800114ba08fc60a87531fbe204c415880f0f5a00141dc802b01020c1462780dd01ca11ac5f840e5847e05d40cd814509a212bc25c84f518a5037604c80010006297400280810772048c62d85e70bae087c6f88145011600c206cc07300b2026400089f10246000c3188eed01b203745898a410b7e02040908d8e81bb1d747ef8811112a172c5a28629048503664f8836d164230042ea869680e7037402c80f501e6458c43787ad01ca148484c800301b200146ca8be322c621b43f4852121320394000809913e2000c60180831a2e22fc03982cf0db62fb2079c001013227c400180f314d62aa430a80231256195443840f381e6426206ec0590002040406e810f13ee179455640dd8006037460e410f80b20404000809913e203d4001871b0ab221c443b8895102a440c04185ca820329ec58c8d41164d03d602c818d01ea2b845bd800114460ee4258851f171103d602c818d22c621dc40a8ddd16da063400185e9008d037606e90990a4203ce28e802281bb000c5668d411881036604c8001000627cc52e8bd71485016600180d901ba0fe402c40dd87f20fcc0a8839701b202640008003000a0e9c4b2862d240a007411b8b130266281a06cc123002e02640b481150002036415e80bd0e2e00ac00183f90b661354287820502de02048808eed187a30041218c3881b305a4045802b01b204841f98115062e10a4015825500063e8c3008fd90af208341018fcc81b304841b3808b0056048c06c808b02460fcc7d184130786000c06e88731d26284206ec02b02463e1205cc145022a02640fa816f0269021e1b781ef1e92021a039c0010006118460e83f1181d01b613882f518ce3a8c77c402b82a2000417680b91b863a4c015828501160e5c04c800300e600148298f8300da007406e8f031f923f0c1ac84cb1d5d01ce0a8800105da02e46e18e93024600ac14283c901320e2c07a9053062a0e0c37a402b82a2048c05c808b20a60bb41a583c3024200ac03983150ad621cc18382ff0f72034c040810e80e70544001800505da414c05c8121005602641a586bb01160e5c036801d01ba3f0c7e28f031f92132c2e78eaf03f213147de406d964240b4586402b8786370c749812301160e5c04c838b00061bfc68888eb0ec24bcc354836907ea0fe40288005240a24c430b883b0f723f147088f031f92049401583ad09fa))) (q (q (ReplayFast.packedGroup 6 0x39600289a081c700144cf40e1800a26ca06fc005135d037600289b681b700144eb40d9800a2762067c005134902ee00289d2817300144ca40b7800a2722059c005136102be00289d4815b001447240ab81160cea006c359001902a686280a9236e376436a40a980823344086800506c237642c29093064200dc16f8a18814319d402e40038006036c048803903c60c5c10081f707f20f2c1e88d75013303f41c540918006005c00880da811f13bc25283d50946055405080898d0a44d2031c18300c5021e33a88e880c700442d0405f8a6a0afa02ec0050641015600284ac80230144001895d002219c4054867500ba01540568f730726286202ec05f02be000c47280090f4100467ea805f04a6057c008914703c9014601b8ad500963f5403b4011806e3f54025801100a2007a008c0371faa000c008805d076a007a02ec003006e3f5400889b70ca20ba40c9908d07761c2a008c0371faa004416f805f04a6057c490401180963f5402f8037049e004403a84a5211a01743ab81d9084a0fcc64e887116de1e6c076810901ce2d3a02ec4a5211a2d84477920480a32b6c5cd83bb16e9004602f8253062e000c4728065011206e4008867503921714075801f00c60b7a01bc6750daa018c33a8051006e054c46d805f003e19d4028800312ba2584472804120a632d43d0809080a3018c02f909306c2026201bc00312ba014433a801f00be012c472807503ca055c5ac8037008a3c040618041196a1e8432040518096017c33a806300a2021c001895d1faa258400f88e500ba010482983610f42424c048405d8096017c0318051010e000c046895d1faa007c04c805c810f000c01f81ad25320fac0c483e301da0e2a02ec1e506de07bc73240519faa007c02f867500c6258402e86bf0ce2000c0a98051054901764b0806300be19c4001808f00a332d40284037803e0174162803704e202644b08671000602ac75882f306de021c0f786bf0c9202340a987670a1102ae0b2805e80bb00dc4b0867500be19c40b28e2505ea3aca01bc27100c619d4338803705ea0adc338805c806f09c404c896100c619d400f86710c1e00dc721815b028a09c41a58e470ae21afc0068e3e806f19c433a896104e2162400f80630c1e00dc32880ab0b5e196c74440ab8cea2584742409980be060c03189bf01320cdc057804b0e8210940558fa305610266031805f137e1ccc8498099015f19c44b082f881330f7482383dd026d024e175813c812316140ab8641018636c2031c06500aa000c0318065060e25743f040638ce2043417c405f80060242028cf57027900c6001803102ad012e7ea80cf0006127c02580911faa024c351825b12ba018c028805f143236c404c82df0c82030c0ab4099800623943388921007e0e3411d8065068a1ac41b285a880bf000c048825b093e10fc13385c30215014624f85771d6a286424f80030122096c068856f0ce20c5c0258fd5012610b402f8cf30aee3ad435180631c7a36c42f082c501760144963405f8aee017c04e80e28127000c04886a30bea1012040c2e916f604141278feb224501de5b68b87169a2e0a039c99f2132269202dc9b100fe2b5202cc0c50ef101460c1804782ca4cba018d2c70c8203146d8402b8b1e3d2a012c6890e3100362cc81f88003126c015801502fe370481f802b001a1d9c00a8dc102fe006c00088e511aa0bb46e1802504d20f1c749823d1b82132c54c83c5050209f4045838b075a3fc424e856f08e60cec1ee88ce80571d9c0128269078a0f1c62b4025899609a4677830104d2022c0128001078e126c3b382ed0056014401c8cef072e143c0188047016a0d7424f8c1b025626f401788e080a300042fa83a0808f000413483c709360bb401c802b072e143c2fa80b5025626f40178ea88063000401580b504d20f142b58307078e41bc2a5402b84d20f1c0cb402585da3a4a002c0730e2e016c02c8051006200ac3b080050962143c58182bf23420cec2668255055a0454040400580b21d840008717000a02f402d8051006200ac04c8003178e30e45c18b5b1016200c012850f1a264bcc15f83f70db61bbc12a8bf9060630cc08a8bad22ba2d7c5f482cf0102007c18984d3070607d2012c71700b6000400280bd0006026461c8b5b1016200c409882b17060164028802b004a0fdc0908bf90a764bcc3778c3316be3ba416784af003e06bc1b584d2804b1c5c02d8001000a02f4001809918722d6c40987bd00622f1c02c80510046051c0f5833b1865001602c805100620004023801f004a14ec5a880dd02e20012012c0310056014402c801f055a0cd4356833b0ec20092023c07700b20144018802b0132000400180471d4a048406f81910a7614bc38a85c706360b7450e4047824200c41568051066a1ab402c833b0ec201dc0158099000602cc15380dd09a2024c38a874701de3ecc0578301024a0e2418b4005800200c40598d57013227c403b805b00b201440158003055a0cd4142836b0ec207c419d86370b921c547d9872f0982011c13980048167016402880310056000c29d8121022a344c26a83f7032204fc0fa8fa305aa0ab203bc05b00b20144018802b000212c428784cd1232135463f8191022a049415683350ec20cec04082be80b70264000805b148200c403b8111000630545ba80511802) (ReplayFast.packedGroup 6 0x2f424f8bfb000e1e345ff4007800e2ff421c80b701d22c3403f8019004202f43518023046240ac3ca883709261cb43cc8829038e03e40be8bdf21ae4bfc2eb8c048043017405b8019000e2ff40db8046800f017401080bd016e001c35b80190ed600cc6d28437093e2fec013807105ce03a41e1814104161e5441b910f05c100ce00c80b7000e1adc0c78b0d004230140198047893e2fea019c5d7017a3aec03f80e904161e643ec82cb05263b4a010c0070d6e006412d8265065a01743b5849f06220b9c010873e800f0064019804d000e1e5c3db804f17fe011c05b40078032001c011804f91ce0172003c007016e01ec0618105016d013600380b700060252023c023039e071c9838b6c800f00640198bff0d46096c0c285f50046301c118804f180a001c6af8047028a1c2402640078032001c0278c05006617d435181cf04b62c345ef839701160f2c1a5836702ca0d7c2eb805501a204848d480a725fa125419f80830eed01565868019000e013c602835f00ea175c2fa8c070e9a1a843518023046200cc0e78bff09ae02dc02a815d04dd015637081c7081a12bc26284f5037e215c42c885d105620a43ec879b0f7e035c16682cb20564c1c2d888c11bfe0a642218456809f1f1413e86ab098e34546a6835e8033015405b805f0006301c600804f004600645b6404f80be01640af80c9009d017e60080b7180a0164586807f11de011402a8bdf00be008c007806280bf030c05b4059817a02dc600824f00f601646028ebb0111016605e80b7180243140018c07050603b2026c05d00b201340758059144a127c33a8bb9036e2eec99080eb00b2289403e8247093e2ee4815879510a61e643d681b717762edc334876b022609ec5d786b70622239c36d8a9300be00cc5de405f8a32422a02cc05f00b2127c5dc405981d6017c3518a9300da2edc02c879510a61e34576405f80da2f140758bbf00be2a4c00c8b5680db17d402f8a93177e03ac024811303b221c43cd8bb701d601b435740a18a6639aa036c07f15d1017e052815f00aa013e00881ba809b2efc02780eb144a4634438879b176e082c02780eb144a01f4026918d10de1eb410e9167030e2f140608b56809f03ac3ab87510226000c5e2404d81d62a4c0928bb70a3e013a017c65100b9000e05086d51a22022c581853500921b542d58367078e23ac00180b5017a00e40178ea9025a23844cd40498092017c0368003004a02f40268039004a02d4862802f1c29017e012804d05da0ea2024c0b5009a022c3b0805e804b17d40268087009202d45538a6b00fe02ac1e2808b0072008c3f78025000201b42148393005e36c2036c67500a9009654d8a930ec22c0c38c80250d9e1bc4083832515410126026808b0676021c05f806d16220124569406d817e021c05a803d009a01fc063806d0a1e154c438879b0d5e2ffa083cd4d1bd1031e04380bf038e02d401e807f0a2a42f406280c381862db205fc087016a00f4026808b072e303458981c700fe02fc2e48d111606143c85e80c316e902fe5df8761071e2dd428780c304e620b43ee82cc810f015405a803d009a0e5c20b88130f3a022c33a8d111606041c28780bf010e20b205fc0b50dfe31cc53a807f005e0412036c08b0ec20afa026c6d50cea1d8408a87010e3214d402a400380ba0134001807d032602d4862806d1b12021e017810f006901b633a86711a2214d4581404d822a01f405a81930dfe01b40438147018e1d6c1a590c51c2236844b88d89018a030c05f858d1bee414c0268ac2810f01b408a807d03261aec37f90c51c22384c2b1889f20aa017437f86510006362406280c30ac101b687c811500fa02d40c980871526475c53590c503fe38441b3805d1b72000c33a806c810f43e40c980b5069629ac1d981a3003e1d6c1e48087155101260618048809f03140274107822a4264287869880b3090402c40c18ea2030207fc08b11ad001e351800681fb0cf408340f582be249203dc07b016d03b603e84f2814b0174007c6a304a6003c0fd838b0c8e03d41e083f907e60c5c07e82050b16060433b80ff093a03b4052867b0c0503fe29887f681eb1a8c1c58c7b0192003c0fd825312d1032e2eb9008819303fc1e380b507f902e633b8208801f003c0af86a30172000c3b1838b0c8e0ca408a813309a902e60af825307fa074c01c820e814f179c7e54049838e1454683403d81ea0944024803c81473b8473040998262008c5c380c301b101a6064810e8093093405c40398252017418b86490b3a322c0fb8207040219dc01c8099026a1fb42c58d75124a0fcc1c580a7019621cc0348605014601246d640a78246029c2ca4135813216746458235207d026602e80390cee04a418b8c8b079e026402e83170c921fb41c183870246029c1cd40938d163f12002c005012504760028b0e811f0014047405b800a016a039c00500e5040e00281028233001408c40b5800a02d2056c0ad023904ce00283a082630014122403d800a00f201dc005007504ae002878a806b001401a4127800a1782092c0050bb9048e002813c82430014253408d800a023208dc00509dd045600287a28223001421d410f800a17ca086c0050ccd042e00282b4821300141ea4101800a0d5a07ac005191903ce00281c481df02b414b40eb800a26e2073c0051331)) (q (ReplayFast.packedGroup 6 0x39406c80bb0bae4902013c017000a00840a28009072e19d4003800f004643e400a82311886106c018835f093e204c3ce8027006a00b47c5869101962c72018c0db164230ec2eb807f1c1d00560048017072e003c018849f002900c60ce8016805b002400b8007001e008c118839700420514002838b005a106c409879d06be00d40188b1b05ca3082018c009002e001c007802304620e5c20d88130f3a1c343c3803100b500d60a9870d184900b61af871f0eb203646128c2f02261a943d38bea8043005c00380210ebe1d6462185f51875009e613870d164d008600b8021004e00b401a8009062e00e4338836b05f20da41848e2f035100d6010802d0012001c01183170c920e5c01c86711076388c1b3806925a201e2016c0210012005c01c867102be20ec1b391b701e9009e0108009002e001c1cb849f0d460064002802306be08c4013803100fe00b406c929b017500c658d827f01c900b603f85d701b1009e00286750072368c0138d788043002400b8675072e2f9c00c800500b6026c6d14017802e00844738022802f02f40048397000e00c4003811b017a00241cb80168043002400590c500420d2c1b38101007219c40164021804200241e486ad03c202e4164840480634234095402182020014004800b007219c406683d101e20d2c010402d81e20082013c1270bae0262010c0390ce219447088d891c0636e42f780fa803f3eb474184811f85006e01c86710041002e00580088027043400e807321f2031453a400b8026006c1e383c30016127c1cb801f0212000c25184df01da2dd43f38b628037004c005801f093e006c1e4800f072e009c0c6865115a6001c06f8b750216147c024807f0101009e461908d01c2021c5ce401b872e0f1407981090092128c26f80ed16ea220c10e88f8802f105c409879d211a23e48ab80da802b001c011908d1642036c03f80588027002c24f8397003e023c005849f003e004c03b8ad48027007c005800f031a19d424f8397000a00e4009801524ba00d45cd85d71d09005606f8b79021601fc2eb8d8c80270074960400b862e0e2c00280090c4a00e4324800b08e211bc2bb856f0c0a03fc01385ed1f0a10d401688ce8017192417f838b0ed6001400480150696005c312801f007219c400580130036356435e87490d7203cc069401580120c5c3248625002a10ac30280b90e6600dc18980f708de08bc33a803100760f2c1c0854a8077189418b8649002a10ac302831301ee11bc05c8733006e19c419d8196806f3c141e84031807202846e983fd01fa0d0200ac3750c4a0c5c00a83d107921d9c018401586ea19c400a87910a02406c03c401580760f2c18b8625007a1aa435e86a7006e0054308854a807b00ec1e5876706ea1d2441f821480770c5c312838506fa0aac01b80b9029a152a01bd01b04a6027200bc01706ce3b1a00bc0171d8e39f48298041051a15bc2388013227202b4281401f803e0022018c0970fae2b2437783fc803f19c400f803905f2007c01c867120a646dc1b3930d05163fcc2b7800b08e21254775401f8062007c3128fa30b8e1bec24f91e30cee19d409780b90d36002401b81f100760f241b380050ce2045c17a87b88077001400783c7022200ec7c2827319de045a01bc005006e003c088803d0132175c8da811d021d00de06683d107e60c540884031800a0a0a00fc00523c600e433a8ea88023038c25880ce8013005c002c005003e0024002804b1faa00dc008803116ea01d45bc80df02160112018c0750022001402580371faa002401f8043077600c2021c75f009600f403a818d01ba147c037403f800a3f54025803717360eec56d400980a20016862808d00ae0044002803f0086011c0268009009e001c011839700ea28ac02c404f9c1a03541a1400980220014004804f00aa1d9c33a81fc80ab013400380110046011c1cb807500b201542584059800e30ec59080db0eb2027c03b40558a1e00440028043007e1352027c0470716191c63d849c809b00e40088005008619c421490c5008e0e2c24c8839002200140048677029602c435e8122808f431400880570ed6127c5f280470c4a11bc29588ce808f011c0088005008619c401c8428808f0c5c0088007093e0e5c03a8047009a2df405980e91a3a220c04c80031711013600890c5036602a402b808d009a0c2441c83e3080235840ef404d80720dca023c011072e43143b58be50a1e19d400380230462127c0d580050086002401c8db104ce19cc22484fb082e204c3de882d03da071c05740058cea0012018c153024e039c0228ada800b013c01b866d000a021450c4005a08643140028047071619b402680551f46013c7ea806500ae03bc01c83370062286202ad04300c20194091404f808e0e2c8218061009a019486288390296048a023c317218a410c032808d0672096c3c6904300c243147378102800b410c030806500ae023486291d10ade0c5c19c8005008e0e2c12d8e6e808f0c5c33680470bb101363238066808f410c03290c50152011c46d90c5008e3f5401c8153024e028a023c1b105410046862800f002100e601c80908067388c2088eae805f006412d835f25a9009e038806b062500867018d890902384200cc0190d4617d4658401984b6006408f81bc803306c4025805c800f00bc60180190042) (ReplayFast.packedGroup 4 0xba002c01c8671000e10a4001800919de001c33a800b007219c4049801704c2163c002801b058e00041a583c106b633b422988cb014a1f2409380390ce23a1c73d8e591cea108c2f7867f10e61f1c2d78e408003001c338800b0072001446586710016001c01c800919de005c33a80930006000400d80f5058e0034019839906b2291a006c007003a00e400180190996004a001c00919de00040038675001600e433883d1079e43143c2834b06b60dc40498017003600cc4658ced0f921fcc1a88e5900a63d72000c0070cea19c40058093001200e42148cef002e001400d82c7003a00341cb801100fa000c1d38015001e0004009c0131d05005650389450231003600280070cea002400580390ce210a4049801b19de005c163800d003a007a006c00b000e001400d86750ce2024c0048039085233bc00b82c7002a127c35d8651099600cc0148ec506ba232c1a5802b001a16b42628f9c802f00e43388138802b00e433887c5000210a2003c675002e0054003849f0f8a0014000802f1f09001e0048017002a0f1c003800f004a1012003c009000e0e5c84680da802b005c0028021028a00241cb8675000e003c01190f9002a08c4621841b101e22b4018835f004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28333 : (runProg 6 (evenMask 217) (s28333,get4 s28333 0) p28333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h84 h86 h88 h94 h96 h100 h102 h104 h106 h108 h122
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28333 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3579,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u94 Z711 94),(R (R Z4928 u84 84) u102 102),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R Z5721 u96 96) u102 102),(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨(R u113 Z2738 113),Z6854,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u36 Z161 36),Z3774,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z887,(R (R Z5077 u86 86) u96 96),Z887,Z887⟩,⟨Z1934,Z6007,Z1934,Z1934⟩,⟨(R u49 Z2932 49),Z7014,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z353,(R Z4146 u96 96),Z353,Z353⟩,⟨Z1141,(R Z5244 u84 84),Z1141,Z1141⟩,⟨Z2330,Z6223,Z2330,Z2330⟩,⟨Z3182,(R (R Z7284 u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z543 79),Z4737,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1371,(R (R Z5385 u86 86) u102 102),Z1371,Z1371⟩,⟨(R u113 Z2536 113),Z6719,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3327,Z7685,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z739 15),(R Z4950 u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5790 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2777,Z6891,Z2777,Z2777⟩⟩,⟨⟨(R u1 Z213 1),Z3847,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z936,(R Z5127 u96 96),Z936,Z936⟩,⟨(R u104 Z2065 104),Z6063,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z3025 63),(R (R Z7102 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4262 u86 86),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5281 u84 84) u102 102),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2364,(R (R Z6476 u44 44) u108 108),Z2364,Z2364⟩,⟨(R u63 Z3235 63),Z7368,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4775 u84 84) u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1399,(R Z5416 u86 86),Z1399,Z1399⟩,⟨(R u113 Z2571 113),(R (R Z6743 u44 44) u108 108),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3412,(R (R Z7787 u44 44) u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3697,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u15 Z760 15),(R Z5008 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1785,(R Z5815 u102 102),Z1785,Z1785⟩,⟨(R u63 Z2826 63),(R (R Z6927 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z259,Z3876,Z259,Z259⟩,⟨Z980,Z5182,Z980,Z980⟩,⟨(R u106 Z2116 106),Z6110,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3093,Z7185,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z452 65),Z4366,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1282,(R Z5307 u84 84),Z1282,Z1282⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6566 u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),(R (R Z7481 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z618,(R Z4827 u96 96),Z618,Z618⟩,⟨Z1423,(R Z5539 u96 96),Z1423,Z1423⟩,⟨(R u113 Z2633 113),(R Z6763 u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3460,(R (R Z7843 u44 44) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3745,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5054,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1879,Z5875,Z1879,Z1879⟩,⟨(R u104 Z2888 104),(R (R Z6977 u44 44) u108 108),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z300,(R Z4006 u96 96),Z300,Z300⟩,⟨Z1064,(R (R Z5207 u84 84) u86 86),Z1064,Z1064⟩,⟨Z2235,(R Z6166 u122 122),Z2235,Z2235⟩,⟨(R u63 Z3127 63),Z7236,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z499,(R Z4538 u96 96),Z499,Z499⟩,⟨(R u94 Z1319 94),(R (R Z5341 u86 86) u96 96),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u49 Z2510 49),(R (R Z6674 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3291 127),(R Z7631 u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z671,Z4893,Z671,Z671⟩,⟨(R u94 Z1480 94),(R Z5604 u96 96),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2695 u84 84),Z6791,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z715,(R Z4934 u84 84),Z715,Z715⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5728 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2745 113),Z6871,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3814,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z5083 u86 86),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1944,Z6015,Z1944,Z1944⟩,⟨(R u113 Z2956 113),(R (R (R Z7030 u44 44) u108 108) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4190 u84 84) u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u88 Z1158 88),(R Z5254 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2343,(R (R Z6274 u44 44) u108 108),Z2343,Z2343⟩,⟨(R Z3200 u30 30),Z7288,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z551 79),Z4747,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1381,(R (R Z5389 u86 86) u102 102),Z1381,Z1381⟩,⟨(R u49 Z2542 49),(R (R Z6726 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3357,(R (R Z7743 u44 44) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3654,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z744 79),Z4973,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5802 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2790,Z6901,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z227 65),Z3858,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z960,(R Z5145 u96 96),Z960,Z960⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z6078,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u127 Z3049 127),(R Z7144 u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4282 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1239,(R Z5287 u84 84),Z1239,Z1239⟩,⟨(R u106 Z2375 106),Z6534,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3242 63),Z7392,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z594,(R Z4783 u84 84),Z594,Z594⟩,⟨Z1403,Z5429,Z1403,Z1403⟩,⟨(R Z2593 u122 122),Z6748,(R Z2593 u122 122),(R Z2593 u122 122)⟩,⟨Z3432,Z7792,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3706,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u15 Z764 15),(R Z5021 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1814 u100 100),Z5827,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2841 127),Z6934,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z267,Z3881,Z267,Z267⟩,⟨Z990,Z5189,Z990,Z990⟩,⟨(R u106 Z2171 106),Z6123,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3097 u44 44),Z7193,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z482 u42 42),Z4413,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1287,(R Z5311 u84 84),Z1287,Z1287⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6590,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3263 127),Z7575,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4850 u96 96) u102 102),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5557 u102 102),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨Z2647,(R (R Z6774 u44 44) u108 108),Z2647,Z2647⟩,⟨Z3488,(R (R (R Z7848 u44 44) u108 108) u122 122),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5060 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1896,(R Z5951 u122 122),Z1896,Z1896⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6992,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z309 15),Z4030,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1072 u86 86),(R (R Z5224 u84 84) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2240 u108 108),Z6186,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3140 63),Z7254,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4590 u102 102),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u94 Z1326 94),(R (R Z5352 u86 86) u96 96),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u49 Z2522 49),(R (R Z6680 u44 44) u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3296 127),Z7650,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4907,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1490,(R Z5621 u102 102),Z1490,Z1490⟩,⟨(R (R Z2699 u84 84) u100 100),Z6814,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z726 15),(R Z4938 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5745 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2761,(R (R Z6876 u44 44) u108 108),Z2761,Z2761⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3827,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z915 u86 86),(R Z5087 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z2001 u40 40),Z6030,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2978,Z7038,Z2978,Z2978⟩⟩,⟨⟨(R u88 Z385 88),(R Z4234 u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1171,(R (R Z5263 u84 84) u96 96),Z1171,Z1171⟩,⟨Z2350,(R Z6346 u122 122),Z2350,Z2350⟩,⟨(R u94 Z3213 94),Z7304,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z562,(R Z4757 u96 96),Z562,Z562⟩,⟨Z1390,(R Z5404 u86 86),Z1390,Z1390⟩,⟨(R u49 Z2546 49),(R Z6730 u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3378,(R (R Z7760 u44 44) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3666,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z749 79),Z4978,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1737 u42 42),(R Z5806 u102 102),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6909,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3862,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z966 u84 84),(R Z5159 u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2096,Z6090,Z2096,Z2096⟩,⟨(R u127 Z3057 127),(R (R (R Z7166 u44 44) u108 108) u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4302 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1248,(R Z5291 u84 84),Z1248,Z1248⟩,⟨(R u106 Z2381 106),Z6547,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3248 127),Z7432,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z605,(R (R Z4790 u86 86) u102 102),Z605,Z605⟩,⟨Z1407,Z5519,Z1407,Z1407⟩,⟨(R u49 Z2607 49),Z6754,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3437,(R (R Z7810 u44 44) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z87,Z3722,Z87,Z87⟩,⟨(R u15 Z768 15),(R Z5027 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1822 36),Z5859,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2859,(R (R Z6941 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨Z275,Z3885,Z275,Z275⟩,⟨Z1025,(R (R Z5195 u84 84) u86 86),Z1025,Z1025⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z6138,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨(R Z3119 u122 122),(R Z7201 u122 122),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z486,Z4454,Z486,Z486⟩,⟨Z1298,(R Z5323 u86 86),Z1298,Z1298⟩,⟨(R (R Z2475 u40 40) u44 44),Z6615,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3267 63),(R (R Z7607 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4858 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1446 u84 84) u96 96),Z5579,(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u36 Z2664 36),Z6780,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z864,(R Z5067 u84 84),Z864,Z864⟩,⟨(R Z1920 u102 102),Z5959,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6998,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4054 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1083,(R Z5231 u84 84),Z1083,Z1083⟩,⟨Z2312,Z6203,Z2312,Z2312⟩,⟨(R u127 Z3154 127),Z7262,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4638,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1341,(R (R Z5367 u86 86) u96 96),Z1341,Z1341⟩,⟨(R u113 Z2527 113),(R (R (R Z6687 u44 44) u108 108) u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3318,Z7663,Z3318,Z3318⟩⟩,⟨⟨(R Z697 u30 30),Z4917,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1499,Z5647,Z1499,Z1499⟩,⟨(R u49 Z2707 49),Z6826,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z731 15),(R Z4944 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5749 u96 96),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2771,Z6881,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z201 1),Z3831,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z925,Z5113,Z925,Z925⟩,⟨(R u104 Z2007 104),Z6043,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2991 u42 42),Z7051,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4250 u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5267 u84 84) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2357,Z6454,Z2357,Z2357⟩,⟨(R Z3224 u122 122),Z7340,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z579,(R (R Z4768 u84 84) u86 86),Z579,Z579⟩,⟨Z1395,(R Z5412 u86 86),Z1395,Z1395⟩,⟨(R u49 Z2550 49),Z6735,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3394,Z7766,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3683,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z753 79),Z4989,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1770 36),(R Z5811 u102 102),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u63 Z2814 63),Z6915,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z250,Z3868,Z250,Z250⟩,⟨Z973,(R Z5163 u102 102),Z973,Z973⟩,⟨(R u106 Z2110 106),(R Z6098 u122 122),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3068,Z7176,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z446 65),(R Z4334 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1264,(R Z5302 u84 84),Z1264,Z1264⟩,⟨Z2390,Z6555,Z2390,Z2390⟩,⟨(R u127 Z3252 127),Z7458,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4815 u96 96),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1411,(R Z5534 u96 96),Z1411,Z1411⟩,⟨(R u113 Z2622 113),(R (R Z6759 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3454,Z7815,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3738,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u79 Z789 79),Z5047,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z5867,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6966 u44 44) u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3978,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1044,(R (R Z5202 u84 84) u86 86),Z1044,Z1044⟩,⟨(R Z2212 u44 44),(R (R Z6151 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3123 u108 108) u122 122),Z7224,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u106 Z492 106),Z4502,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1308,(R (R Z5331 u86 86) u102 102),Z1308,Z1308⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6654 u44 44) u108 108),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3271 63),(R (R Z7623 u44 44) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4874 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1470 u30 30),Z5586,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2669,Z6785,Z2669,Z2669⟩,Z3510⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3765,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z878,(R Z5071 u84 84),Z878,Z878⟩,⟨Z1930,Z5991,Z1930,Z1930⟩,⟨Z2912,Z7007,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z341 79),(R Z4078 u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z5236 u84 84) u96 96),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2326,(R (R Z6215 u44 44) u108 108),Z2326,Z2326⟩,⟨(R u127 Z3165 127),Z7269,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4710,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1364,(R (R Z5371 u86 86) u96 96),Z1364,Z1364⟩,⟨(R u113 Z2531 113),Z6713,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3323,(R (R Z7679 u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨Z706,(R (R Z4921 u84 84) u86 86),Z706,Z706⟩,⟨(R u94 Z1545 94),(R Z5676 u102 102),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2727 113),Z6845,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z712,(R Z4931 u84 84),Z712,Z712⟩,⟨(R u94 (R Z1551 u86 86) 94),(R (R Z5722 u96 96) u102 102),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u113 Z2739 113),(R (R Z6858 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z162,Z3794,Z162,Z162⟩,⟨Z888,(R (R Z5079 u86 86) u102 102),Z888,Z888⟩,⟨Z1941,(R (R Z6010 u44 44) u108 108),Z1941,Z1941⟩,⟨(R u113 Z2952 113),(R (R Z7027 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4154 u102 102),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1153 u24 24),(R Z5245 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2339,Z6226,Z2339,Z2339⟩,⟨Z3188,(R (R Z7285 u44 44) u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z544 79),(R Z4740 u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1375,(R (R Z5386 u86 86) u102 102),Z1375,Z1375⟩,⟨(R u113 Z2538 113),Z6721,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3331,Z7733,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z741 15),(R Z4951 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5791 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2778,(R (R Z6896 u44 44) u108 108),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z221 65),Z3848,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z937,(R (R Z5139 u96 96) u102 102),Z937,Z937⟩,⟨(R u104 Z2066 104),Z6067,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z3035 63),Z7104,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4266 u86 86),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1235,(R (R Z5282 u84 84) u102 102),Z1235,Z1235⟩,⟨Z2368,Z6482,Z2368,Z2368⟩,⟨(R u63 Z3237 63),(R (R Z7389 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4779 u84 84),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1400,(R Z5417 u86 86),Z1400,Z1400⟩,⟨(R u113 Z2573 113),Z6745,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3417,(R (R Z7788 u44 44) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3701,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u15 Z761 15),(R Z5009 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1791,(R Z5816 u102 102),Z1791,Z1791⟩,⟨(R u127 Z2834 127),Z6929,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z261,Z3878,Z261,Z261⟩,⟨Z984,Z5183,Z984,Z984⟩,⟨Z2135,Z6111,Z2135,Z2135⟩,⟨(R Z3094 u44 44),Z7186,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z455,(R Z4378 u96 96),Z455,Z455⟩,⟨Z1283,(R Z5308 u84 84),Z1283,Z1283⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6582 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),Z7484,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4834,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1424,(R Z5540 u96 96),Z1424,Z1424⟩,⟨(R u113 Z2634 113),Z6764,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3462,(R (R Z7844 u44 44) u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3746,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5055,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1892,Z5879,Z1892,Z1892⟩,⟨(R u88 Z2889 88),Z6978,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4007 u96 96),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1065,(R Z5208 u84 84),Z1065,Z1065⟩,⟨(R Z2236 u108 108),Z6174,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3128 63),Z7248,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4539 u96 96),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u94 Z1320 94),(R Z5348 u86 86),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u49 Z2511 49),(R (R Z6675 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3292 127),Z7644,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z676,Z4899,Z676,Z676⟩,⟨(R u94 Z1481 94),(R Z5605 u96 96),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6792 u122 122),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u94 Z716 94),(R Z4935 u84 84),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5741 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2750,Z6872,Z2750,Z2750⟩⟩,⟨⟨(R Z189 u100 100),Z3817,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z5084 u86 86),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R Z1947 u40 40),Z6018,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2958 113),Z7031,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4191 u84 84) u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u88 Z1159 88),(R Z5255 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2344,Z6310,Z2344,Z2344⟩,⟨(R Z3201 u30 30),Z7290,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4751 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1382,(R Z5393 u86 86),Z1382,Z1382⟩,⟨(R u49 Z2543 49),Z6727,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3372,Z7744,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3658,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z745 79),Z4975,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5803 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2800 u102 102),Z6905,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3859,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z961,(R Z5146 u96 96),Z961,Z961⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R (R Z6082 u44 44) u108 108),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u127 Z3050 127),(R (R Z7147 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4290 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1241,(R Z5288 u84 84),Z1241,Z1241⟩,⟨Z2377,Z6538,Z2377,Z2377⟩,⟨(R u63 Z3244 63),Z7395,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z599,(R Z4785 u86 86),Z599,Z599⟩,⟨Z1404,(R Z5460 u96 96),Z1404,Z1404⟩,⟨Z2594,Z6749,Z2594,Z2594⟩,⟨Z3433,Z7794,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u15 Z765 15),(R Z5024 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1815 u100 100),Z5853,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2847 127),Z6936,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z268,Z3882,Z268,Z268⟩,⟨(R Z995 u24 24),Z5190,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u106 Z2180 106),Z6130,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3106,(R (R Z7197 u44 44) u108 108),Z3106,Z3106⟩⟩,⟨⟨(R Z483 u42 42),Z4415,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1288,(R Z5312 u84 84),Z1288,Z1288⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6607,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3264,(R (R Z7592 u44 44) u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z632 15),(R Z4854 u96 96),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1442 u84 84) u96 96),Z5564,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2654,Z6775,Z2654,Z2654⟩,⟨Z3489,Z7849,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5062 u84 84) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1897,Z5955,Z1897,Z1897⟩,⟨(R u104 Z2897 104),Z6993,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u15 Z317 15),Z4038,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1074 u86 86),(R (R Z5226 u84 84) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2241,Z6187,Z2241,Z2241⟩,⟨(R u127 Z3151 127),Z7255,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4606 u102 102),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1328,(R Z5359 u86 86),Z1328,Z1328⟩,⟨(R u49 Z2524 49),(R (R Z6682 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3298 127),(R (R Z7655 u44 44) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4910 u96 96),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1491,(R Z5623 u102 102),Z1491,Z1491⟩,⟨Z2700,(R Z6817 u122 122),Z2700,Z2700⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z727 15),(R Z4939 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5746 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2767,(R (R (R Z6877 u44 44) u108 108) u122 122),Z2767,Z2767⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3828,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z917,(R Z5104 u96 96),Z917,Z917⟩,⟨(R Z2002 u40 40),Z6034,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2988 u42 42),Z7044,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4238 u84 84),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1181,(R (R Z5264 u84 84) u96 96),Z1181,Z1181⟩,⟨Z2351,Z6410,Z2351,Z2351⟩,⟨(R u94 Z3218 94),Z7305,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z565,(R Z4759 u102 102),Z565,Z565⟩,⟨Z1392,(R Z5405 u86 86),Z1392,Z1392⟩,⟨(R u49 Z2547 49),Z6731,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3380,(R (R Z7761 u44 44) u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z750 79),(R Z4980 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 Z1758 106),(R Z5807 u102 102),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z6912 u44 44) u108 108),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3863,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z967 u84 84),(R Z5160 u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2104 u42 42),Z6091,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3061 127),Z7170,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4306 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1259,(R Z5298 u84 84),Z1259,Z1259⟩,⟨Z2384,(R (R Z6550 u44 44) u108 108),Z2384,Z2384⟩,⟨(R u127 Z3249 127),Z7444,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z608,(R Z4795 u86 86),Z608,Z608⟩,⟨Z1408,(R Z5521 u96 96),Z1408,Z1408⟩,⟨(R u49 Z2609 49),Z6755,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3439,(R (R (R Z7811 u44 44) u108 108) u122 122),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨(R u79 Z785 79),(R Z5028 u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u36 Z1828 36),Z5863,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2880 u40 40),Z6942,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z284,Z3886,Z284,Z284⟩,⟨Z1031,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1031,Z1031⟩,⟨(R (R u106 Z2187 106) u122 122),Z6139,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R (R Z3120 u108 108) u122 122),Z7218,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z488,(R Z4470 u96 96),Z488,Z488⟩,⟨Z1302,(R Z5327 u86 86),Z1302,Z1302⟩,⟨(R (R Z2476 u40 40) u44 44),Z6619,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3268 63),Z7608,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4870 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1447,Z5581,Z1447,Z1447⟩,⟨Z2665,Z6781,Z2665,Z2665⟩,Z3496⟩⟩,⟨⟨⟨Z139,Z3762,Z139,Z139⟩,⟨Z875,(R Z5068 u84 84),Z875,Z875⟩,⟨(R Z1922 u102 102),Z5960,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u88 Z2903 88),Z6999,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4058 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1086,(R Z5232 u84 84),Z1086,Z1086⟩,⟨Z2316,Z6210,Z2316,Z2316⟩,⟨(R u127 Z3162 127),Z7263,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4642,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1343,(R (R Z5368 u86 86) u96 96),Z1343,Z1343⟩,⟨(R u113 Z2528 113),Z6695,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3319,Z7665,Z3319,Z3319⟩⟩,⟨⟨Z702,Z4918,Z702,Z702⟩,⟨(R u94 Z1532 94),Z5648,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u49 Z2713 49),Z6827,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z732 15),(R Z4946 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1629 u30 30),(R Z5750 u96 96),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2773,(R Z6882 u122 122),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z206 1),Z3832,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z926,(R Z5116 u96 96),Z926,Z926⟩,⟨(R u104 Z2009 104),Z6050,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3018,(R (R Z7063 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u104 Z392 104),(R Z4254 u86 86),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5277 u84 84) u102 102),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2358,(R (R Z6473 u44 44) u108 108),Z2358,Z2358⟩,⟨(R u63 Z3232 63),Z7341,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z586,(R Z4770 u84 84),Z586,Z586⟩,⟨Z1396,(R Z5413 u86 86),Z1396,Z1396⟩,⟨(R u49 Z2551 49),Z6736,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3395,(R Z7768 u122 122),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u79 Z754 79),Z4990,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1771 36),(R Z5812 u102 102),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u63 Z2815 63),(R Z6916 u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z255,Z3873,Z255,Z255⟩,⟨Z974,(R Z5164 u102 102),Z974,Z974⟩,⟨(R u106 Z2112 106),Z6102,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3071,Z7180,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z447 65),Z4350,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1265,(R Z5303 u84 84),Z1265,Z1265⟩,⟨(R u106 Z2393 106),Z6558,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3253 127),Z7459,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4817 u102 102),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1412,(R Z5536 u96 96),Z1412,Z1412⟩,⟨(R u113 Z2623 113),Z6760,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3455,(R (R Z7834 u44 44) u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3739,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u79 Z791 79),Z5048,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),Z5869,(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6972,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z3982 u84 84),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1046,(R (R Z5204 u84 84) u86 86),Z1046,Z1046⟩,⟨(R Z2214 u44 44),Z6155,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3124,(R (R Z7233 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨Z496,(R Z4522 u96 96),Z496,Z496⟩,⟨(R u94 Z1315 94),(R Z5335 u86 86),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u104 Z2494 104),(R (R Z6655 u44 44) u108 108),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3272 63),(R (R Z7624 u44 44) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4877,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1471 u30 30),(R Z5587 u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2678,(R (R Z6788 u44 44) u108 108),Z2678,Z2678⟩,Z3512⟩⟩,⟨⟨⟨Z158,Z3769,Z158,Z158⟩,⟨Z879,(R Z5072 u84 84),Z879,Z879⟩,⟨Z1931,Z5994,Z1931,Z1931⟩,⟨(R u49 Z2917 49),(R (R Z7011 u44 44) u108 108),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4106,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z5238 u84 84) u102 102),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2327,Z6218,Z2327,Z2327⟩,⟨(R u127 Z3166 127),Z7270,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4726,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1366,(R (R Z5372 u86 86) u96 96),Z1366,Z1366⟩,⟨(R u113 Z2532 113),Z6714,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3324,(R (R Z7680 u44 44) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u94 Z707 94),(R Z4923 u84 84),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R Z5717 u96 96) u102 102),(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,⟨(R u113 Z2731 113),Z6846,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3591,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u94 Z713 94),(R Z4932 u84 84),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R Z5723 u96 96) u102 102),(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96)⟩,⟨(R u113 Z2743 113),Z6860,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z172,Z3810,Z172,Z172⟩,⟨Z889,(R Z5080 u86 86),Z889,Z889⟩,⟨Z1942,(R (R Z6011 u44 44) u108 108),Z1942,Z1942⟩,⟨(R u113 Z2953 113),(R (R Z7028 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4155 u102 102),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1154 u24 24),(R Z5246 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2341,Z6227,Z2341,Z2341⟩,⟨Z3194,(R (R (R Z7286 u44 44) u108 108) u122 122),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z545 79),(R Z4742 u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1376,(R (R Z5387 u86 86) u102 102),Z1376,Z1376⟩,⟨(R u113 Z2540 113),Z6722,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3341,(R (R Z7736 u44 44) u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z742 79),(R Z4968 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5794 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2779,Z6898,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z225 65),Z3849,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z940,(R Z5143 u96 96),Z940,Z940⟩,⟨(R u104 Z2076 104),Z6070,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 Z3037 63),(R (R Z7113 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4270 u86 86) u96 96),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1236,(R (R Z5283 u84 84) u102 102),Z1236,Z1236⟩,⟨(R Z2369 u42 42),Z6483,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3238 63),(R (R Z7390 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4780 u84 84),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1401,Z5426,Z1401,Z1401⟩,⟨(R u113 Z2574 113),Z6746,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3418,(R (R Z7789 u44 44) u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3703,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u15 Z762 15),(R Z5010 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1812 u100 100),Z5823,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2837 127),Z6930,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z262,Z3879,Z262,Z262⟩,⟨Z985,Z5186,Z985,Z985⟩,⟨(R u106 Z2167 106),Z6118,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3095 u44 44),Z7190,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z459,Z4390,Z459,Z459⟩,⟨Z1285,(R Z5309 u84 84),Z1285,Z1285⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6583 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3260 127),Z7486,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4836,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1430,(R Z5541 u96 96),Z1430,Z1430⟩,⟨(R u113 Z2635 113),Z6767,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3464,(R (R Z7846 u44 44) u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3747,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5057 u84 84) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1893,Z5915,Z1893,Z1893⟩,⟨(R u104 Z2891 104),Z6979,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4014 u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1070 u86 86),(R Z5218 u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2237 u108 108),Z6175,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3137 63),Z7249,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4542 u96 96),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1322,(R Z5349 u86 86),Z1322,Z1322⟩,⟨(R u49 Z2515 49),(R (R Z6678 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3293 127),(R (R Z7647 u44 44) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z682,(R Z4904 u84 84),Z682,Z682⟩,⟨(R u94 Z1482 94),(R Z5606 u96 96),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6812,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u94 Z717 94),(R Z4936 u84 84),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5743 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2753,(R (R Z6874 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3823,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5085 u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1948 u40 40),Z6022,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2966,Z7032,Z2966,Z2966⟩⟩,⟨⟨Z380,(R (R Z4210 u84 84) u96 96),Z380,Z380⟩,⟨(R u88 Z1161 88),(R (R (R Z5259 u84 84) u96 96) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2345,(R (R Z6330 u44 44) u108 108),Z2345,Z2345⟩,⟨(R Z3203 u30 30),(R Z7291 u122 122),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4752 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1388,(R Z5394 u86 86),Z1388,Z1388⟩,⟨(R u49 Z2544 49),Z6728,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3375,Z7746,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z747 79),Z4976,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5804 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2801 u86 86),Z6907,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z233 65),Z3860,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z964 u84 84),(R Z5147 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R (R Z6083 u44 44) u108 108),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u127 Z3051 127),(R (R Z7164 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4294 u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1242,(R Z5289 u84 84),Z1242,Z1242⟩,⟨Z2378,Z6539,Z2378,Z2378⟩,⟨(R u63 Z3245 63),(R (R Z7429 u44 44) u108 108),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z602,(R Z4786 u86 86),Z602,Z602⟩,⟨Z1405,(R Z5477 u102 102),Z1405,Z1405⟩,⟨(R u49 Z2597 49),Z6751,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3434,(R (R Z7808 u44 44) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u15 Z766 15),(R Z5025 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1817,Z5854,Z1817,Z1817⟩,⟨(R u127 Z2852 127),Z6937,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z270,Z3883,Z270,Z270⟩,⟨(R Z996 u24 24),Z5191,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),Z6134,(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,⟨Z3115,Z7198,Z3115,Z3115⟩⟩,⟨⟨(R Z484 u42 42),(R Z4426 u96 96),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1296,(R Z5313 u86 86),Z1296,Z1296⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6610 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3265 63),(R (R Z7600 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4855 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1443 u96 96),Z5575,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u36 Z2655 36),Z6776,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3491,(R Z7852 u122 122),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5064 u84 84) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1918 u102 102),Z5957,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u88 Z2898 88),(R (R Z6996 u44 44) u108 108),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u15 Z320 15),Z4042,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1075,(R Z5227 u84 84),Z1075,Z1075⟩,⟨Z2295,Z6194,Z2295,Z2295⟩,⟨(R u127 Z3152 127),(R Z7256 u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z506,Z4630,Z506,Z506⟩,⟨(R u94 Z1331 94),(R (R (R Z5364 u86 86) u96 96) u102 102),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u113 Z2525 113),(R (R Z6683 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3316 u96 96),Z7658,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4912 u102 102),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1492,Z5639,Z1492,Z1492⟩,⟨(R u49 Z2701 49),(R (R Z6824 u44 44) u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z728 15),(R (R Z4941 u86 86) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5747 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2768,Z6878,Z2768,Z2768⟩⟩,⟨⟨Z194,Z3829,Z194,Z194⟩,⟨Z922,(R Z5106 u102 102),Z922,Z922⟩,⟨(R u104 Z2004 104),Z6035,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2989 u42 42),(R (R Z7048 u44 44) u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4239 u84 84),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u88 Z1218 88),(R (R Z5265 u84 84) u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2352,(R (R Z6430 u44 44) u108 108),Z2352,Z2352⟩,⟨(R u94 Z3219 94),(R (R Z7327 u44 44) u108 108),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z567,Z4764,Z567,Z567⟩,⟨Z1393,(R Z5408 u86 86),Z1393,Z1393⟩,⟨(R u49 Z2548 49),Z6732,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3392,Z7763,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3677,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z751 79),(R Z4982 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5808 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6913,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z244,Z3864,Z244,Z244⟩,⟨Z969,(R Z5161 u102 102),Z969,Z969⟩,⟨(R Z2107 u42 42),Z6094,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3062 127),(R Z7171 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4310 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1260,(R Z5299 u84 84),Z1260,Z1260⟩,⟨(R u106 Z2386 106),(R (R Z6551 u44 44) u108 108),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3250 127),Z7450,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z612,(R Z4796 u86 86),Z612,Z612⟩,⟨Z1409,Z5530,Z1409,Z1409⟩,⟨(R u49 Z2610 49),Z6756,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3451,Z7812,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u79 Z786 79),Z5030,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1834 36),Z5864,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2881 u24 24),Z6943,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z294 u86 86),(R Z3911 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1032,(R (R (R Z5199 u84 84) u86 86) u102 102),Z1032,Z1032⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),Z6147,(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7219,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u106 Z489 106),Z4482,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1303,(R Z5328 u86 86),Z1303,Z1303⟩,⟨(R Z2477 u44 44),Z6623,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3269 63),(R Z7611 u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4871 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1464,Z5582,Z1464,Z1464⟩,⟨(R u36 Z2666 36),Z6783,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3498⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨Z876,(R Z5069 u84 84),Z876,Z876⟩,⟨Z1923,Z5970,Z1923,Z1923⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z7004 u44 44) u108 108),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4060 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1095,(R Z5233 u84 84),Z1095,Z1095⟩,⟨Z2318,Z6211,Z2318,Z2318⟩,⟨(R u127 Z3163 127),(R Z7264 u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4646,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1344,(R (R Z5369 u86 86) u96 96),Z1344,Z1344⟩,⟨(R u113 Z2529 113),(R Z6706 u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,(R (R Z7673 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u94 Z703 94),Z4919,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1533 94),(R Z5659 u96 96),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u49 Z2718 49),Z6840,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3637,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z735 15),(R Z4948 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5751 u96 96),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2775,Z6884,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z207 1),Z3842,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z927,(R Z5118 u102 102),Z927,Z927⟩,⟨Z2029,Z6054,Z2029,Z2029⟩,⟨(R u63 Z3023 63),Z7080,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4258 u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5279 u84 84) u102 102),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2362,(R (R Z6474 u44 44) u108 108),Z2362,Z2362⟩,⟨(R u63 Z3233 63),Z7354,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4771 u84 84),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1397,(R Z5414 u86 86),Z1397,Z1397⟩,⟨(R u113 Z2568 113),Z6739,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3397,(R (R Z7782 u44 44) u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3686,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z757 79),(R (R Z5003 u96 96) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1773 36),(R Z5813 u102 102),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u63 Z2820 63),Z6917,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z256,Z3874,Z256,Z256⟩,⟨Z978,Z5179,Z978,Z978⟩,⟨(R u106 Z2113 106),Z6103,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3073,(R (R Z7183 u44 44) u108 108),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z449 65),Z4354,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1267,(R Z5304 u84 84),Z1267,Z1267⟩,⟨(R Z2398 u102 102),Z6562,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3254 127),Z7465,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z616 u108 108),Z4822,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1413,(R Z5537 u96 96),Z1413,Z1413⟩,⟨(R u113 Z2624 113),Z6761,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3456,(R (R Z7835 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3741,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u79 Z793 79),Z5051,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1871,Z5870,Z1871,Z1871⟩,⟨(R (R Z2885 u24 24) u40 40),Z6973,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z3986 u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1048,(R (R Z5205 u84 84) u86 86),Z1048,Z1048⟩,⟨Z2229,Z6159,Z2229,Z2229⟩,⟨(R u63 Z3125 63),Z7234,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z497,(R Z4530 u96 96),Z497,Z497⟩,⟨Z1316,(R Z5336 u86 86),Z1316,Z1316⟩,⟨(R u104 Z2495 104),Z6659,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3273 63),(R (R Z7625 u44 44) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4890,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u94 Z1478 94),Z5594,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2684,Z6789,Z2684,Z2684⟩,Z3514⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3771,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z885,(R Z5073 u86 86),Z885,Z885⟩,⟨Z1932,Z5999,Z1932,Z1932⟩,⟨(R u49 Z2920 49),Z7012,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4126 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z5242 u84 84),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2328,Z6219,Z2328,Z2328⟩,⟨Z3175,(R (R Z7278 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z531 15),Z4733,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1369,(R (R Z5382 u86 86) u102 102),Z1369,Z1369⟩,⟨(R u113 Z2533 113),Z6715,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3325,(R (R (R Z7681 u44 44) u108 108) u122 122),Z3325,Z3325⟩⟩,⟨⟨Z708,(R Z4924 u84 84),Z708,Z708⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R Z5719 u96 96) u102 102),(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96)⟩,⟨(R u113 Z2732 113),Z6848,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3593,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u94 Z714 94),(R Z4933 u84 84),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1553,(R (R Z5724 u96 96) u102 102),Z1553,Z1553⟩,⟨(R u113 Z2744 113),Z6861,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z178,Z3813,Z178,Z178⟩,⟨Z910,(R Z5082 u86 86),Z910,Z910⟩,⟨Z1943,(R (R Z6012 u44 44) u108 108),Z1943,Z1943⟩,⟨(R u113 Z2955 113),(R (R Z7029 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4178,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u88 Z1156 88),(R (R Z5247 u84 84) u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2342,(R Z6230 u122 122),Z2342,Z2342⟩,⟨(R Z3199 u30 30),Z7287,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z550 79),Z4746,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1377,(R (R Z5388 u86 86) u102 102),Z1377,Z1377⟩,⟨Z2541,Z6723,Z2541,Z2541⟩,⟨Z3345,Z7739,Z3345,Z3345⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z35,Z35⟩,⟨(R u79 Z743 79),(R Z4970 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5795 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2781,Z6899,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z941,(R Z5144 u96 96),Z941,Z941⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z6071,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u127 Z3045 127),Z7142,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z406,(R (R Z4278 u86 86) u102 102),Z406,Z406⟩,⟨Z1238,(R (R Z5284 u84 84) u102 102),Z1238,Z1238⟩,⟨(R Z2370 u42 42),Z6487,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3241 63),(R (R (R Z7391 u44 44) u108 108) u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z593,(R Z4782 u84 84),Z593,Z593⟩,⟨Z1402,Z5427,Z1402,Z1402⟩,⟨(R u113 Z2577 113),(R Z6747 u122 122),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3420,(R (R (R Z7790 u44 44) u108 108) u122 122),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3704,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u15 Z763 15),(R Z5011 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1813 u100 100),Z5825,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2840 127),(R Z6931 u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z263,Z3880,Z263,Z263⟩,⟨Z986,Z5187,Z986,Z986⟩,⟨(R u106 Z2169 106),Z6119,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3096 u44 44),Z7192,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z471,Z4406,Z471,Z471⟩,⟨Z1286,(R Z5310 u84 84),Z1286,Z1286⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6584 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3261 127),(R (R Z7573 u44 44) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4838 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1436,(R Z5555 u102 102),Z1436,Z1436⟩,⟨(R u113 Z2636 113),Z6773,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3465,(R (R (R Z7847 u44 44) u108 108) u122 122),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3749,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5059 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1894,(R (R Z5935 u44 44) u108 108),Z1894,Z1894⟩,⟨(R u88 Z2892 88),Z6980,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z308 15),Z4018,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1071 u86 86),(R Z5222 u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2238 u108 108),Z6182,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3139 63),(R (R Z7252 u44 44) u108 108),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4550 u96 96),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u94 Z1325 94),(R Z5350 u86 86),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u49 Z2518 49),(R (R Z6679 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3295 127),Z7648,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z689,(R Z4905 u86 86),Z689,Z689⟩,⟨(R u94 Z1483 94),(R Z5607 u96 96),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R Z6813 u44 44) u108 108),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z719,(R Z4937 u86 86),Z719,Z719⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5744 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2756,(R (R Z6875 u44 44) u108 108),Z2756,Z2756⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3826,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z914 u84 84),(R Z5086 u86 86),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1977,(R Z6026 u122 122),Z1977,Z1977⟩,⟨Z2972,Z7034,Z2972,Z2972⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4218 u84 84) u102 102),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u88 Z1162 88),(R (R Z5262 u84 84) u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2348,Z6339,Z2348,Z2348⟩,⟨(R u94 Z3212 94),(R Z7292 u122 122),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z557 79),Z4754,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1389,(R Z5403 u86 86),Z1389,Z1389⟩,⟨(R u49 Z2545 49),Z6729,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3376,(R (R Z7759 u44 44) u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z748 79),Z4977,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1712,(R Z5805 u102 102),Z1712,Z1712⟩,⟨(R (R Z2802 u86 86) u102 102),Z6908,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3861,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z965 u84 84),(R Z5157 u102 102),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2083,Z6087,Z2083,Z2083⟩,⟨(R u127 Z3056 127),(R (R Z7165 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4298 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1247,(R Z5290 u84 84),Z1247,Z1247⟩,⟨(R u106 Z2380 106),Z6546,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3247 63),Z7431,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z603,(R (R Z4788 u86 86) u96 96),Z603,Z603⟩,⟨Z1406,(R Z5510 u96 96),Z1406,Z1406⟩,⟨(R u49 Z2598 49),Z6752,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3436,(R (R Z7809 u44 44) u108 108),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u15 Z767 15),(R Z5026 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1821 36),Z5857,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2855,Z6938,Z2855,Z2855⟩⟩,⟨⟨Z272,Z3884,Z272,Z272⟩,⟨Z1023,(R (R Z5194 u84 84) u86 86),Z1023,Z1023⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),Z6135,(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨(R (R Z3118 u108 108) u122 122),Z7199,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R Z485 u42 42),Z4438,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1297,(R (R Z5316 u86 86) u96 96),Z1297,Z1297⟩,⟨Z2454,(R (R Z6611 u44 44) u108 108),Z2454,Z2454⟩,⟨(R u63 Z3266 63),(R Z7604 u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4857 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5577,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u36 Z2659 36),Z6777,(R u36 Z2659 36),(R u36 Z2659 36)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3760,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5065 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1919 u102 102),Z5958,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u88 Z2900 88),Z6997,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z328 79),Z4046,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1082,(R Z5229 u84 84),Z1082,Z1082⟩,⟨Z2300,Z6202,Z2300,Z2300⟩,⟨(R u127 Z3153 127),(R (R Z7260 u44 44) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z512,Z4634,Z512,Z512⟩,⟨(R Z1338 u122 122),(R (R Z5365 u86 86) u96 96),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u113 Z2526 113),(R (R (R Z6686 u44 44) u108 108) u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,(R (R Z7662 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z696 u30 30),Z4916,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1493,Z5643,Z1493,Z1493⟩,⟨(R u49 Z2706 49),Z6825,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z730 15),(R (R Z4943 u86 86) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5748 u96 96),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2769,Z6879,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z200 1),Z3830,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z924,Z5111,Z924,Z924⟩,⟨(R u104 Z2006 104),Z6042,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2990 u42 42),Z7050,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z390,(R Z4242 u84 84),Z390,Z390⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5266 u84 84) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2356,(R Z6446 u122 122),Z2356,Z2356⟩,⟨(R u94 Z3223 94),(R (R Z7338 u44 44) u108 108),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z577,Z4766,Z577,Z577⟩,⟨Z1394,(R Z5409 u86 86),Z1394,Z1394⟩,⟨(R u49 Z2549 49),Z6733,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3393,Z7764,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z752 79),Z4987,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1765,(R Z5810 u102 102),Z1765,Z1765⟩,⟨Z2806,Z6914,Z2806,Z2806⟩⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨Z972,(R Z5162 u102 102),Z972,Z972⟩,⟨(R Z2108 u42 42),Z6095,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3063 127),Z7173,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4326 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1262,(R Z5300 u84 84),Z1262,Z1262⟩,⟨(R u106 Z2387 106),(R (R Z6552 u44 44) u108 108),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3251 127),Z7451,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4797 u86 86),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1410,(R (R Z5533 u96 96) u102 102),Z1410,Z1410⟩,⟨(R u113 Z2621 113),Z6758,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3452,Z7813,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3737,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u79 Z788 79),Z5031,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u36 Z1841 36) u40 40),Z5865,(R (R u36 Z1841 36) u40 40),(R (R u36 Z1841 36) u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6945 u122 122),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z295 u102 102),Z3974,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1038,(R (R Z5200 u84 84) u86 86),Z1038,Z1038⟩,⟨Z2189,(R (R Z6150 u44 44) u108 108),Z2189,Z2189⟩,⟨(R Z3122 u108 108),(R (R Z7222 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z491,Z4498,Z491,Z491⟩,⟨Z1304,(R (R Z5329 u86 86) u96 96),Z1304,Z1304⟩,⟨(R Z2478 u40 40),(R Z6626 u122 122),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3270 63),(R (R Z7618 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4872 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1465,Z5584,Z1465,Z1465⟩,⟨(R u36 Z2667 36),Z6784,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3500⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3764,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z877,(R Z5070 u84 84),Z877,Z877⟩,⟨Z1929,Z5990,Z1929,Z1929⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7006,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z340 79),Z4070,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5234 u84 84),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2319,(R (R Z6214 u44 44) u108 108),Z2319,Z2319⟩,⟨(R u127 Z3164 127),(R (R Z7267 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4698,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1356,(R (R Z5370 u86 86) u96 96),Z1356,Z1356⟩,⟨(R u113 Z2530 113),(R Z6710 u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3322,(R (R Z7678 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u94 Z705 94),Z4920,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1536 94),(R Z5661 u96 96),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2719 49),(R (R Z6843 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3639,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z737 15),(R Z4949 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5752 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2776,Z6886,Z2776,Z2776⟩⟩,⟨⟨(R u1 Z211 1),Z3845,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z935,Z5125,Z935,Z935⟩,⟨(R u104 Z2064 104),Z6062,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z3024 63),Z7098,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4259 u86 86),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5280 u84 84) u102 102),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2363,(R (R Z6475 u44 44) u108 108),Z2363,Z2363⟩,⟨(R u63 Z3234 63),(R (R Z7357 u44 44) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4773 u84 84) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1398,(R Z5415 u86 86),Z1398,Z1398⟩,⟨(R u113 Z2570 113),Z6740,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3399,Z7785,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3688,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u15 Z759 15),(R Z5007 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1783,(R Z5814 u102 102),Z1783,Z1783⟩,⟨(R u63 Z2824 63),Z6926,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z258,Z3875,Z258,Z258⟩,⟨Z979,Z5180,Z979,Z979⟩,⟨(R u106 Z2115 106),Z6107,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3086,Z7184,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z450 65),Z4358,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1273,(R Z5306 u84 84),Z1273,Z1273⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6563,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3256 127),(R (R Z7480 u44 44) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z617 u108 108),Z4824,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1414,(R Z5538 u96 96),Z1414,Z1414⟩,⟨(R u113 Z2632 113),Z6762,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3458,Z7840,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z113,Z3742,Z113,Z113⟩,⟨(R Z810 u96 96),Z5052,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1873,Z5872,Z1873,Z1873⟩,⟨Z2886,Z6974,Z2886,Z2886⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3990,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1063,(R (R Z5206 u84 84) u86 86),Z1063,Z1063⟩,⟨Z2230,Z6162,Z2230,Z2230⟩,⟨(R u63 Z3126 63),Z7235,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4534 u96 96),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1317,(R Z5338 u86 86),Z1317,Z1317⟩,⟨(R Z2503 u108 108),(R Z6670 u122 122),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3274 63),(R (R (R Z7626 u44 44) u108 108) u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z669,Z4891,Z669,Z669⟩,⟨(R u94 Z1479 94),(R (R Z5599 u96 96) u102 102),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2694 u100 100),Z6790,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3515⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3773,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z886,(R Z5075 u86 86),Z886,Z886⟩,⟨Z1933,Z6006,Z1933,Z1933⟩,⟨(R u49 Z2921 49),Z7013,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z349,Z4130,Z349,Z349⟩,⟨Z1129,(R Z5243 u84 84),Z1129,Z1129⟩,⟨Z2329,Z6222,Z2329,Z2329⟩,⟨Z3177,Z7281,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z539 79),(R Z4735 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1370,(R (R Z5384 u86 86) u102 102),Z1370,Z1370⟩,⟨(R u113 Z2534 113),Z6716,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3326,Z7683,Z3326,Z3326⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4926 u84 84) u96 96),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R (R u94 Z1549 94) u96 96),(R (R Z5720 u96 96) u102 102),(R (R u94 Z1549 94) u96 96),(R (R u94 Z1549 94) u96 96)⟩,⟨(R u113 Z2733 113),(R (R Z6851 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3578⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28333 ok28333)
