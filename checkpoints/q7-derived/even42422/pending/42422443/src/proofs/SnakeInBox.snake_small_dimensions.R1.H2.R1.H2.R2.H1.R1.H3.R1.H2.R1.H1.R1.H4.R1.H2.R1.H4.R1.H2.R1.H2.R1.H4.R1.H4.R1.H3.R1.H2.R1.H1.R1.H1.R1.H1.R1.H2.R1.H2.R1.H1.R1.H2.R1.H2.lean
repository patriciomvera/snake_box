import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s25285 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 117660831105040) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553314) (lf 1135009369000722476) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 981897982089117834) (lf 990866690986770440) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1933520) (lf 134152767569976) (lf 1933520) (lf 1933520))) (node (node (lf 5033287691) (lf 123158389325876) (lf 5033287691) (lf 5033287691)) (node (lf 7315365933) (lf 105012487815176) (lf 7315365933) (lf 7315365933)) (node (lf 8929206034056095482002) (lf 909804095509397516) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615707) (lf 120959835799626) (lf 8389615707) (lf 8389615707))) (node (node (lf 116558232961156) (lf 1116985074618007568) (lf 116558232961156) (lf 116558232961156)) (node (lf 11437512781245968597014) (lf 105014769516586) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 8389369941) (lf 7748542319452104507412) (lf 8389369941) (lf 8389369941)) (lf 3277077)) (node (node (lf 121508719730829) (lf 819740897712635932) (lf 121508719730829) (lf 121508719730829)) (node (lf 8389107765) (lf 13960208464) (lf 8389107765) (lf 8389107765)) (node (lf 7047258149) (lf 6936741474914936373286) (lf 7047258149) (lf 7047258149)) (lf 3162451))) (node (node (node (lf 4630585349) (lf 119859854393368) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241189) (lf 1008923970718318636) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436383245) (lf 666609715228344332) (lf 5436383245) (lf 5436383245)) (node (lf 2007157) (lf 120958896275516) (lf 2007157) (lf 2007157))) (node (node (lf 3020038157) (lf 981894683016511560) (lf 3020038157) (lf 3020038157)) (node (lf 3154485265) (lf 105012756250636) (lf 3154485265) (lf 3154485265)) (node (lf 134705007206549) (lf 114358605185036) (lf 134705007206549) (lf 134705007206549)) (node (lf 114852675792889672658419804) (lf 14764802140) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 31337759285257) (lf 927837185984806928) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655849) (lf 945860937054306354) (lf 3825655849) (lf 3825655849)) (node (lf 9298167940976811344028) (lf 747687705076613156) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3522847)) (node (node (lf 1826977) (lf 8265096193911231774748) (lf 1826977) (lf 1826977)) (node (lf 499769) (lf 129755190755432) (lf 499769) (lf 499769)) (node (lf 6912794663) (lf 7305757423382114566186) (lf 6912794663) (lf 6912794663)) (lf 3375457))) (node (node (node (lf 2617368583) (lf 1116999920441557020) (lf 2617368583) (lf 2617368583)) (node (lf 101716168335497) (lf 1116992771199516724) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912858267791) (lf 8707601870102859120652) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298276040563618513108) (lf 1098989367538040900) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 13892968591) (lf 1117012567442522202) (lf 13892968591) (lf 13892968591)) (node (lf 837769598262853778) (lf 891817739512496148) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798001593970114710) (lf 738671707312914452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1139544861982818492)) (node (node (lf 12550627475) (lf 1008922871206674448) (lf 12550627475) (lf 12550627475)) (node (lf 136351858475176) (lf 122608163520572) (lf 136351858475176) (lf 136351858475176)) (node (lf 106390194929471084095471648) (lf 7674674287159932289060) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3326259)) (node (node (lf 2214797329) (lf 9298059825442386935848) (lf 2214797329) (lf 2214797329)) (node (lf 98531217821732469624815622) (lf 9002677715489687502856) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449960491) (lf 103366038880306) (lf 7449960491) (lf 7449960491)) (lf 3195253))) (node (node (node (lf 40134926016521) (lf 119859854393388) (lf 40134926016521) (lf 40134926016521)) (node (lf 1053937981793255562) (lf 9298113886230101524552) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15101206729) (lf 6936804511016068513804) (lf 15101206729) (lf 15101206729)) (node (lf 16577880279) (lf 1099008059235991620) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013707411) (lf 85764859985936) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286613) (lf 945860936114782244) (lf 33538930286613) (lf 33538930286613)) (node (lf 1810525) (lf 101165002326036) (lf 1810525) (lf 1810525)) (lf 1056893)) (node (node (lf 85837127663781805736230924) (lf 109955994976280) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138001260109979) (lf 129755190755396) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925349) (lf 1098968476817063972) (lf 1925349) (lf 1925349)) (lf 3506497)) (node (node (lf 1351717) (lf 102258474123308) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 801715505026449416) (lf 44535120453641) (lf 44535120453641)) (node (lf 16980484325) (lf 8707709980683172020280) (lf 16980484325) (lf 16980484325)) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 138551552344080) (lf 1597573) (lf 1597573)) (node (lf 96218610196615) (lf 981894675969933356) (lf 96218610196615) (lf 96218610196615)) (node (lf 5436432453) (lf 108860778528776) (lf 5436432453) (lf 5436432453)) (node (lf 8255332403) (lf 103361072889916) (lf 8255332403) (lf 8255332403))) (node (node (lf 10403029131) (lf 954870335600754742) (lf 10403029131) (lf 10403029131)) (node (lf 1433647) (lf 12818907144) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 990868890010025996) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599019) (lf 8707854105766852788298) (lf 16980599019) (lf 16980599019))) (node (node (lf 1677910035) (lf 100059182366736) (lf 1677910035) (lf 1677910035)) (node (lf 101717107859607) (lf 945860936517435434) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890978005) (lf 115458653700116) (lf 123709890978005) (lf 123709890978005)) (lf 3408153)) (node (node (lf 8117414157133615939724) (lf 954848888547016732) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 33538661785629) (lf 1004423677276291154) (lf 33538661785629) (lf 33538661785629)) (node (lf 7852564549) (lf 828753597881057318) (lf 7852564549) (lf 7852564549)) (lf 3490133))) (node (node (node (lf 2483200005) (lf 89620667007004) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999399) (lf 1135043453861691436) (lf 57728185999399) (lf 57728185999399)) (node (lf 6241689613) (lf 666609717644263436) (lf 6241689613) (lf 6241689613)) (node (lf 66528305913909) (lf 8707854098070271393852) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9463480452) (lf 1008919579315667022) (lf 9463480452) (lf 9463480452)) (node (lf 368657) (lf 14966423564) (lf 368657) (lf 368657)) (node (lf 1098999269653364884) (lf 115458116829196) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 114852675792886373586534460) (lf 16375513192) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10330428896601853558792) (lf 1008901980485435408) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524279136281) (lf 105015306682418) (lf 66524279136281) (lf 66524279136281)) (node (lf 794719) (lf 765702103586127908) (lf 794719) (lf 794719)) (lf 3260709)) (node (node (lf 1826971) (lf 92362466754600) (lf 1826971) (lf 1826971)) (node (lf 581699) (lf 5460866824533992112136) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 936842186350690346) (lf 16577781927) (lf 16577781927)) (lf 3490145))) (node (node (node (lf 10134560903) (lf 954870334661230632) (lf 10134560903) (lf 10134560903)) (node (lf 101166412513416) (lf 1135009369000722484) (lf 101166412513416) (lf 101166412513416)) (node (lf 8781650092016033906830) (lf 91268860657676) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135041812513980628) (lf 1062963868517138500) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1140957193) (lf 1135043458626453624) (lf 1140957193) (lf 1140957193)) (node (lf 8929061901273685835922) (lf 12819005460) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357961242) (lf 9002749779680795328532) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2056439)) (node (node (lf 14698373275) (lf 1135026961187029008) (lf 14698373275) (lf 14698373275)) (node (lf 16644513960) (lf 14966816828) (lf 16644513960) (lf 16644513960)) (node (lf 1013431976714698912) (lf 846766894463025188) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3424567)) (node (node (lf 6509830161) (lf 95661001654316) (lf 6509830161) (lf 6509830161)) (node (lf 127008023109831) (lf 6789140484234552836104) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726091) (lf 1098976173398458418) (lf 15906726091) (lf 15906726091)) (lf 3252619))) (node (node (node (lf 79791760605869320014209028) (lf 136352529055788) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 4094009387) (lf 8265123247394833252438) (lf 4094009387) (lf 4094009387)) (node (lf 102158438002440724053245970) (lf 828739304229896204) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577650871) (lf 115462009143366) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 954848888546885648) (lf 1220629) (lf 1220629)) (node (lf 64325255864341) (lf 1004423674189283364) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332555816989) (lf 7748479269057321205780) (lf 53332555816989) (lf 53332555816989)) (lf 3162371)) (node (node (lf 103914386186381) (lf 138546786959384) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227824150619963546) (lf 13289119814) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925351) (lf 7748542328248197529636) (lf 1925351) (lf 1925351)) (lf 3195205)) (node (node (lf 88255274414894044227608610) (lf 119852807651372) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729259970569) (lf 101164197019656) (lf 57729259970569) (lf 57729259970569)) (node (lf 1958123) (lf 12348588088) (lf 1958123) (lf 1958123)) (lf 3539327)))) (node (node (node (node (lf 1204363) (lf 13086654488) (lf 1204363) (lf 1204363)) (node (lf 6715398561535624495238) (lf 954876376337989676) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6241738821) (lf 9002947931467330224136) (lf 6241738821) (lf 6241738821)) (node (lf 16443662547) (lf 891816087292264508) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624270987) (lf 1135014320695902262) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971431) (lf 1099000913752653832) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045637) (lf 8707754992490189996044) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315707) (lf 120960238452816) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159251) (lf 116553870049296) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 1098983323848310826) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733455517) (lf 9932963860) (lf 121510733455517) (lf 121510733455517)) (lf 3391773)) (node (node (lf 270359) (lf 1116978477548273692) (lf 270359) (lf 270359)) (node (lf 12685099164) (lf 14967079004) (lf 12685099164) (lf 12685099164)) (node (lf 15906676901) (lf 11140628518) (lf 15906676901) (lf 15906676901)) (lf 3539287))) (node (node (node (lf 10000343173) (lf 878301993364799516) (lf 10000343173) (lf 10000343173)) (node (lf 7046766629) (lf 7822239238048180518958) (lf 7046766629) (lf 7046766629)) (node (lf 1695823) (lf 6567779557548658819084) (lf 1695823) (lf 1695823)) (node (lf 112434676557187076642734132) (lf 13288128580) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3154255887) (lf 981901280086278228) (lf 3154255887) (lf 3154255887)) (node (lf 32439284441139) (lf 1098983321835044876) (lf 32439284441139) (lf 32439284441139)) (node (lf 12618104422856248573974) (lf 129751768203276) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 139104664527069)) (node (node (lf 1946378251) (lf 109955995041808) (lf 1946378251) (lf 1946378251)) (node (lf 31339638497305) (lf 860290895269298232) (lf 31339638497305) (lf 31339638497305)) (node (lf 1843423) (lf 801730898189238308) (lf 1843423) (lf 1843423)) (lf 3211559)) (node (node (lf 1564815) (lf 963862685005742120) (lf 1564815) (lf 1564815)) (node (lf 1663171) (lf 6936606350433440595976) (lf 1663171) (lf 1663171)) (node (lf 13282196222757368004680) (lf 936842187961401386) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3260771))) (node (node (node (lf 13355835527) (lf 13086654508) (lf 13355835527) (lf 13355835527)) (node (lf 58827831894059) (lf 1135020364117164084) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465169) (lf 765688907030675468) (lf 5436465169) (lf 5436465169)) (node (lf 8121147495) (lf 1098993765584617540) (lf 8121147495) (lf 8121147495))) (node (node (lf 82209907356971112272592904) (lf 95660598820880) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 64325255864371) (lf 1062954525352886292) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733439131) (lf 801722102096216084) (lf 121510733439131) (lf 121510733439131)) (lf 2023647)) (node (node (lf 33537319477269) (lf 85765396856856) (lf 33537319477269) (lf 33537319477269)) (node (lf 67623924949035) (lf 122608834625604) (lf 67623924949035) (lf 67623924949035)) (node (lf 942181) (lf 846766896878944292) (lf 942181) (lf 942181)) (lf 3391803)) (node (node (lf 303139) (lf 927837185984806956) (lf 303139) (lf 303139)) (node (lf 8486430125394151096454) (lf 90169080578056) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846250187) (lf 11946229810) (lf 16846250187) (lf 16846250187)) (lf 3539321))) (node (node (node (lf 109960357789828) (lf 1135014320159031342) (lf 109960357789828) (lf 109960357789828)) (node (lf 24741897609229) (lf 134153237332063) (lf 24741897609229) (lf 24741897609229)) (node (lf 118211795902611) (lf 7305757406889440149516) (lf 118211795902611) (lf 118211795902611)) (node (lf 13872528070710259515448) (lf 9003002008747719229510) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 46732801187861) (lf 92362466721808) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987297813) (lf 122606687125542) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389369947) (lf 9002857866071852417044) (lf 8389369947) (lf 8389369947)) (lf 3318163)) (node (node (lf 103914654638229) (lf 136347495333912) (lf 103914654638229) (lf 103914654638229)) (node (lf 4094124077) (lf 1098987173548294214) (lf 4094124077) (lf 4094124077)) (node (lf 1925315) (lf 9002947946860493013028) (lf 1925315) (lf 1925315)) (lf 3162439)) (node (node (lf 92370051022980) (lf 900819985864507436) (lf 92370051022980) (lf 92370051022980)) (node (lf 114362699792520) (lf 7305757404690416893960) (lf 114362699792520) (lf 114362699792520)) (node (lf 16040943791) (lf 111063023042616) (lf 16040943791) (lf 16040943791)) (lf 10939105296)))) (node (node (node (node (lf 1089541) (lf 113262784528408) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 981901273039798316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241738765) (lf 134149546344456) (lf 6241738765) (lf 6241738765)) (node (lf 16846315731) (lf 8707773033276978577468) (lf 16846315731) (lf 16846315731))) (node (node (lf 7453250302387237781643) (lf 981891933633462330) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 860280996711710732) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12544308438262509764628) (lf 8117477196528920117260) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9298289549712696230074) (lf 120960372670546) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429905047) (lf 136347495268368) (lf 14429905047) (lf 14429905047)) (node (lf 1515577) (lf 105015306387506) (lf 1515577) (lf 1515577)) (node (lf 139103322218653) (lf 6789149506826970382372) (lf 139103322218653) (lf 139103322218653)) (lf 3522845)) (node (node (lf 1319067) (lf 837755296490618908) (lf 1319067) (lf 1319067)) (node (lf 16912982172) (lf 16376127604) (lf 16912982172) (lf 16912982172)) (node (lf 7986815079) (lf 6936804527508742930474) (lf 7986815079) (lf 7986815079)) (lf 3473755))) (node (node (node (lf 11074183301) (lf 954870333855924252) (lf 11074183301) (lf 11074183301)) (node (lf 7046897705) (lf 8265123225404600696878) (lf 7046897705) (lf 7046897705)) (node (lf 100949364644900102929432590) (lf 7453223273088327909388) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104933028069) (lf 945866977925742660) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745222795) (lf 981902379597906006) (lf 11745222795) (lf 11745222795)) (node (lf 92487031319405306755432466) (lf 860285395295158292) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1108007568553951430) (lf 9003074034455920082956) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1139548161054703836)) (node (node (lf 10537361555) (lf 1116992771199516688) (lf 10537361555) (lf 10537361555)) (node (lf 8120639513) (lf 12819300408) (lf 8120639513) (lf 8120639513)) (node (lf 1843297) (lf 9002812838871671652388) (lf 1843297) (lf 1843297)) (lf 3244337)) (node (node (lf 2214830105) (lf 7379481348182792060968) (lf 2214830105) (lf 2214830105)) (node (lf 1630279) (lf 6567707497755597504520) (lf 1630279) (lf 1630279)) (node (lf 13282196222757367775272) (lf 1062942977796407338) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3342697))) (node (node (node (lf 1122313) (lf 109964249595948) (lf 1122313) (lf 1122313)) (node (lf 102816082649227) (lf 7822257256844736544822) (lf 102816082649227) (lf 102816082649227)) (node (lf 6510223377) (lf 8707628891700623392780) (lf 6510223377) (lf 6510223377)) (node (lf 16712130803) (lf 16375513156) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570207763) (lf 116553869885456) (lf 5570207763) (lf 5570207763)) (node (lf 29140480991253) (lf 105014366863396) (lf 29140480991253) (lf 29140480991253)) (node (lf 8191345281055680184474) (lf 9002812830075578630164) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1827007)) (node (node (lf 85837127537679366701088780) (lf 1116985074618007576) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138001394393267) (lf 122609640030276) (lf 138001394393267) (lf 138001394393267)) (node (lf 942147) (lf 11006410788) (lf 942147) (lf 942147)) (lf 3350935)) (node (node (lf 1351843) (lf 1008901980485435436) (lf 1351843) (lf 1351843)) (node (lf 44535120453701) (lf 91268592222216) (lf 44535120453701) (lf 44535120453701)) (node (lf 8389501035) (lf 7305757431078695960632) (lf 8389501035) (lf 8389501035)) (lf 3391869))) (node (node (node (lf 109962438189188) (lf 116553870237748) (lf 109962438189188) (lf 109962438189188)) (node (lf 4094009381) (lf 860280996443275272) (lf 4094009381) (lf 4094009381)) (node (lf 8929206034056162730178) (lf 8117414146134136815628) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905708437688) (lf 8707800062571324244042) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 117108525670533) (lf 954855485616750608) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772796967) (lf 1004423674323501094) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057749) (lf 990873288056537108) (lf 68725987057749) (lf 68725987057749)) (lf 3326217)) (node (node (lf 121508719763613) (lf 1117009263874179096) (lf 121508719763613) (lf 121508719763613)) (node (lf 33539064438813) (lf 1004423676739420234) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876069) (lf 129753378816036) (lf 1876069) (lf 1876069)) (lf 3440975)) (node (node (lf 1368103) (lf 1008906378532012076) (lf 1368103) (lf 1368103)) (node (lf 7181295691) (lf 891787497708224520) (lf 7181295691) (lf 7181295691)) (node (lf 15973843152) (lf 9002956965054864048184) (lf 15973843152) (lf 15973843152)) (lf 13086654480))))) (node (node (node (node (node (lf 1106053) (lf 119859854393360) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 927851479636181036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053955576127045770) (lf 74773770567688) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1990771) (lf 909830483788464188) (lf 1990771) (lf 1990771))) (node (node (lf 2885902347) (lf 138551552344116) (lf 2885902347) (lf 2885902347)) (node (lf 7315234829) (lf 122604673859592) (lf 7315234829) (lf 7315234829)) (node (lf 1744981) (lf 936825693676273676) (lf 1744981) (lf 1744981)) (node (lf 8389615675) (lf 13556842570) (lf 8389615675) (lf 8389615675))) (node (node (lf 954848892909928580) (lf 1134999473395925008) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957927) (lf 122606955561002) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241820701) (lf 111060607123476) (lf 6241820701) (lf 6241820701)) (lf 3293461)) (node (node (lf 6936696433977169445004) (lf 837755296490553372) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4094009373) (lf 14966980688) (lf 4094009373) (lf 4094009373)) (node (lf 7852630117) (lf 8707628905994274553894) (lf 7852630117) (lf 7852630117)) (lf 3342675))) (node (node (node (lf 1409392645) (lf 123158389325848) (lf 1409392645) (lf 1409392645)) (node (lf 3825541159) (lf 1008926169741606956) (lf 3825541159) (lf 3825541159)) (node (lf 6241787917) (lf 7453151215494289850380) (lf 6241787917) (lf 6241787917)) (node (lf 68727597867123) (lf 12617318460) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3020136461) (lf 1008916280780783688) (lf 3020136461) (lf 3020136461)) (node (lf 385065) (lf 891817738975625228) (lf 385065) (lf 385065)) (node (lf 134155184283858) (lf 8117504218126684389388) (lf 134155184283858) (lf 134155184283858)) (node (lf 114852675792889672658419772) (lf 129757136912476) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 84626873552489231146975240) (lf 954858784151683088) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3825655833) (lf 12819251250) (lf 3825655833) (lf 3825655833)) (node (lf 1135030266232520860) (lf 6789167521225479897124) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3178789)) (node (node (lf 1269911) (lf 9298113862040845713436) (lf 1269911) (lf 1269911)) (node (lf 1441222253529727008) (lf 134153237332072) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16040911047) (lf 103365502009386) (lf 16040911047) (lf 16040911047)) (lf 3408225))) (node (node (node (lf 2617434119) (lf 1135014318951071772) (lf 2617434119) (lf 2617434119)) (node (lf 101716168319113) (lf 900822184887795764) (lf 101716168319113) (lf 101716168319113)) (node (lf 8781650092566125297862) (lf 9002749775282748817420) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135043461982863588) (lf 13959299140) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 927837190347636870) (lf 1135026965952036954) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1089973376620322978) (lf 909832138022010900) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1794139) (lf 7305649324896429572116) (lf 1794139) (lf 1794139)) (lf 1007735)) (node (node (lf 14698111123) (lf 1117009263874179088) (lf 14698111123) (lf 14698111123)) (node (lf 16644513974) (lf 891817742196850748) (lf 16644513974) (lf 16644513974)) (node (lf 12987084341976450596896) (lf 101166076067876) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3391797)) (node (node (lf 270361) (lf 9150539916047970631720) (lf 270361) (lf 270361)) (node (lf 118211393167559) (lf 6125057697579801018376) (lf 118211393167559) (lf 118211393167559)) (node (lf 7181262891) (lf 9002857882564526833714) (lf 7181262891) (lf 7181262891)) (lf 3277173))) (node (node (node (lf 40134926082057) (lf 123156241842220) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053944578863022218) (lf 9298276015816687157320) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 123159329751240) (lf 828739301813977100) (lf 123159329751240) (lf 123159329751240)) (node (lf 16577880247) (lf 114362497499206) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161191059) (lf 783712100156669968) (lf 14161191059) (lf 14161191059)) (node (lf 64325524332597) (lf 12819136548) (lf 64325524332597) (lf 64325524332597)) (node (lf 53332555817045) (lf 9002839851673342902292) (lf 53332555817045) (lf 53332555817045)) (lf 8658034785)) (node (node (lf 86322065875085) (lf 116553870049304) (lf 86322065875085) (lf 86322065875085)) (node (lf 7010609527555859234970) (lf 134153237332036) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990885) (lf 108862657576996) (lf 1990885) (lf 1990885)) (lf 3522881)) (node (node (lf 29140078370853) (lf 109955995041836) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259986953) (lf 97865662087176) (lf 57729259986953) (lf 57729259986953)) (node (lf 138554371817700) (lf 9002857885863061717048) (lf 138554371817700) (lf 138554371817700)) (lf 3383707)))) (node (node (node (node (lf 1138823) (lf 107212852920344) (lf 1138823) (lf 1138823)) (node (lf 127005338443943) (lf 1008916274136809516) (lf 127005338443943) (lf 127005338443943)) (node (lf 6241787979) (lf 891787499989942280) (lf 6241787979) (lf 6241787979)) (node (lf 7718199347) (lf 1062952873400762428) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476770955) (lf 981891933365026870) (lf 11476770955) (lf 11476770955)) (node (lf 3154468903) (lf 14966390792) (lf 3154468903) (lf 3154468903)) (node (lf 64327135158341) (lf 1062926485121695756) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599003) (lf 9003002010946742485066) (lf 16980599003) (lf 16980599003))) (node (node (lf 3691192343) (lf 102258474057744) (lf 3691192343) (lf 3691192343)) (node (lf 135802102669479) (lf 12819185706) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218715) (lf 8117513229723985657876) (lf 139103322218715) (lf 139103322218715)) (lf 3424537)) (node (node (lf 8117414155484147122316) (lf 963856087935975452) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570810909) (lf 115461539561554) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852564517) (lf 846767993974652966) (lf 7852564517) (lf 7852564517)) (lf 3359063))) (node (node (node (lf 4630683653) (lf 107212853051420) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241161) (lf 837765192095268910) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315431437) (lf 8707529812508821061644) (lf 7315431437) (lf 7315431437)) (node (lf 68727329169461) (lf 9003002003250161090620) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10470137994) (lf 1117005970372755534) (lf 10470137994) (lf 10470137994)) (node (lf 335889) (lf 990896930777956364) (lf 335889) (lf 335889)) (node (lf 134155184283796) (lf 9002956940865608237068) (lf 134155184283796) (lf 134155184283796)) (node (lf 139105067245805) (lf 134156257230956) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10330428900450345598984) (lf 1116988373152940048) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3825639465) (lf 1062954527366152242) (lf 3825639465) (lf 3825639465)) (node (lf 778331) (lf 8707628904894762926116) (lf 778331) (lf 778331)) (lf 3309861)) (node (node (lf 1237135) (lf 819747494782402600) (lf 1237135) (lf 1237135)) (node (lf 614467) (lf 6051162634893771505672) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 11409063978) (lf 15503777959) (lf 15503777959)) (lf 3514795))) (node (node (node (lf 11208302727) (lf 95668450738220) (lf 11208302727) (lf 11208302727)) (node (lf 101166412497032) (lf 954873077803057204) (lf 101166412497032) (lf 101166412497032)) (node (lf 1712209) (lf 8707610877302113878028) (lf 1712209) (lf 1712209)) (node (lf 1135043461982748884) (lf 1098992666072973380) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 2214731789) (lf 85763786211344) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286643) (lf 14966489108) (lf 33538930286643) (lf 33538930286643)) (node (lf 104576584825608357357895706) (lf 6936741465019331723284) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2056431)) (node (node (lf 1286173) (lf 1117015860944044048) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 105015977771068) (lf 1531963) (lf 1531963)) (node (lf 123709957996704) (lf 7674692301558441803812) (lf 123709957996704) (lf 123709957996704)) (lf 3506487)) (node (node (lf 794657) (lf 819750793317302316) (lf 794657) (lf 794657)) (node (lf 118211393151111) (lf 6936714436824497684488) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906726059) (lf 108863597101106) (lf 15906726059) (lf 15906726059)) (lf 3424633))) (node (node (node (lf 110512261111943) (lf 927848737299611694) (lf 110512261111943) (lf 110512261111943)) (node (lf 3020251149) (lf 105012756471820) (lf 3020251149) (lf 3020251149)) (node (lf 102158438020455122562727954) (lf 8707691942095406694412) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9150697582724241866934) (lf 120959567364166) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 29139004497941) (lf 1116978477548142608) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538661720085) (lf 105014367158308) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241869909) (lf 103364025614356) (lf 6241869909) (lf 6241869909)) (lf 3187075)) (node (node (lf 121506572230797) (lf 100059182432280) (lf 121506572230797) (lf 121506572230797)) (node (lf 9224227823600260169882) (lf 14966898758) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 111061680865316) (lf 1990887) (lf 1990887)) (lf 3260741)) (node (node (lf 88255274378863047984037892) (lf 123151745187884) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874249) (lf 828737105206640648) (lf 57729796874249) (lf 57729796874249)) (node (lf 1958119) (lf 1098979471933341752) (lf 1958119) (lf 1958119)) (lf 13086425104)))) (node (node (node (node (lf 1597579) (lf 107214597963800) (lf 1597579) (lf 1597579)) (node (lf 8486322024707362447522) (lf 1008919572671741996) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7315480645) (lf 8117513223126915891208) (lf 7315480645) (lf 7315480645)) (node (lf 16443662515) (lf 7748542341442337062972) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476885643) (lf 900827140340645946) (lf 11476885643) (lf 11476885643)) (node (lf 131403384938639) (lf 860268902083624972) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995510293) (lf 7674755338759085572108) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846250203) (lf 13959495760) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642899) (lf 117653515894800) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925142) (lf 1099000916034355242) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766813) (lf 134150351650836) (lf 139103053766813) (lf 139103053766813)) (lf 3440925)) (node (node (lf 221207) (lf 1134992876326191132) (lf 221207) (lf 221207)) (node (lf 16912982202) (lf 1564776) (lf 16912982202) (lf 16912982202)) (node (lf 16443547813) (lf 11140923430) (lf 16443547813) (lf 16443547813)) (lf 3359067))) (node (node (node (lf 11074084997) (lf 878304192388087836) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999397) (lf 9150404811357684154414) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535523139655) (lf 6789140486433576091660) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104933028083) (lf 108858631045188) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301739535) (lf 1008922877850550356) (lf 5301739535) (lf 5301739535)) (node (lf 32439284424723) (lf 1099000914021089292) (lf 32439284424723) (lf 32439284424723)) (node (lf 135804116164807) (lf 134149814779916) (lf 135804116164807) (lf 135804116164807)) (lf 139104664527037)) (node (node (lf 3959660571) (lf 116553870114832) (lf 3959660571) (lf 3959660571)) (node (lf 66524279119897) (lf 105015709040696) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827035) (lf 7305712384087305895972) (lf 1827035) (lf 1827035)) (lf 3309863)) (node (node (lf 1826959) (lf 1008898681950535720) (lf 1826959) (lf 1826959)) (node (lf 1728707) (lf 76974940848136) (lf 1728707) (lf 1728707)) (node (lf 13282196222757368004648) (lf 11409358890) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3178857))) (node (node (node (lf 11208417415) (lf 107214597963820) (lf 11208417415) (lf 11208417415)) (node (lf 90067113590792198824411146) (lf 1008922871206674484) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750412305) (lf 7305676342096147333132) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147479) (lf 14764703812) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 3489857552) (lf 1204243) (lf 1204243)) (node (lf 33538661834789) (lf 1098983322371915796) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510733373595) (lf 7305712375291212873748) (lf 121510733373595) (lf 121510733373595)) (lf 2023615)) (node (node (lf 33537050976269) (lf 1116978477548142616) (lf 33537050976269) (lf 33537050976269)) (node (lf 11585104750433446281242) (lf 111063492804676) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 876647) (lf 9002857874867945439268) (lf 876647) (lf 876647)) (lf 3440955)) (node (node (lf 319523) (lf 954858784151683116) (lf 319523) (lf 319523)) (node (lf 8486466154191170060422) (lf 738665112659066888) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846250155) (lf 134152364916786) (lf 16846250155) (lf 16846250155)) (lf 3187075))) (node (node (node (lf 900812293645844612) (lf 107214597963828) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 59926403964965) (lf 860264503768612872) (lf 59926403964965) (lf 59926403964965)) (node (lf 133605361361107) (lf 7453331359479384997900) (lf 133605361361107) (lf 133605361361107)) (node (lf 13872528070710259417144) (lf 1098987168515031110) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 83418980840614172431630340) (lf 819747494782369808) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337364) (lf 1004413778718703654) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6241869853) (lf 909808493555908628) (lf 6241869853) (lf 6241869853)) (lf 3326211)) (node (node (lf 121506840682645) (lf 1116992771199516696) (lf 121506840682645) (lf 121506840682645)) (node (lf 4094124061) (lf 1004418179181199434) (lf 4094124061) (lf 4094124061)) (node (lf 1925283) (lf 115459727441956) (lf 1925283) (lf 1925283)) (lf 3293511)) (node (node (lf 125355601207458) (lf 954863182198259756) (lf 125355601207458) (lf 125355601207458)) (node (lf 13490503816) (lf 103363220307976) (lf 13490503816) (lf 13490503816)) (node (lf 16040911023) (lf 114361557975096) (lf 16040911023) (lf 16040911023)) (lf 13086588944)))) (node (node (node (node (lf 872488965) (lf 116561319460888) (lf 872488965) (lf 872488965)) (node (lf 1384489) (lf 1008922871206674476) (lf 1384489) (lf 1384489)) (node (lf 7315480589) (lf 6051198665889813790732) (lf 7315480589) (lf 7315480589)) (node (lf 16846315699) (lf 9002920938456868274236) (lf 16846315699) (lf 16846315699))) (node (node (lf 1155085) (lf 1008913531397734458) (lf 1155085) (lf 1155085)) (node (lf 1071961176664227982) (lf 860285394758287372) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134705007206611) (lf 8707773006888699510796) (lf 134705007206611) (lf 134705007206611)) (node (lf 2072701) (lf 14093713490) (lf 2072701) (lf 2072701))) (node (node (lf 963870385950048390) (lf 138546786959376) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825655861) (lf 891817741525762098) (lf 3825655861) (lf 3825655861)) (node (lf 139103053717661) (lf 6936723459416915230756) (lf 139103053717661) (lf 139103053717661)) (lf 3359007)) (node (node (lf 1319063) (lf 954848888547082268) (lf 1319063) (lf 1319063)) (node (lf 1564859) (lf 16376389748) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 101166478721066) (lf 7047274567) (lf 7047274567)) (lf 3490139))) (node (node (node (lf 1105927) (lf 963877533110681628) (lf 1105927) (lf 1105927)) (node (lf 7046766601) (lf 9298140893534214635566) (lf 7046766601) (lf 7046766601)) (node (lf 114912858300615) (lf 90169349013516) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104933028053) (lf 13556596804) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13892706443) (lf 1008923977362178134) (lf 13892706443) (lf 13892706443)) (node (lf 92487031319406406267060242) (lf 860290892853379092) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 999917328870719638) (lf 6567779561946705330196) (lf 999917328870719638) (lf 999917328870719638)) (lf 1139548161054703804)) (node (node (lf 10537361547) (lf 954873077803057168) (lf 10537361547) (lf 10537361547)) (node (lf 66524279021593) (lf 14966784056) (lf 66524279021593) (lf 66524279021593)) (node (lf 12987084341976450695248) (lf 6936804524210208047140) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3162419)) (node (node (lf 2214830097) (lf 954855485616848936) (lf 2214830097) (lf 2214830097)) (node (lf 47834058006599) (lf 666607516205088776) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196222757233557544) (lf 6936804531906789441586) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3285391))) (node (node (node (lf 13745036271621) (lf 113262784528428) (lf 13745036271621) (lf 13745036271621)) (node (lf 129205167055019) (lf 8265096208204882935862) (lf 129205167055019) (lf 129205167055019)) (node (lf 53331750363153) (lf 6936777489418304241676) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130791) (lf 1062970465587003460) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570453523) (lf 123151744958480) (lf 5570453523) (lf 5570453523)) (node (lf 64324987412517) (lf 122606552907812) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956933029675162) (lf 6936804515414115024916) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1126035162746568894)) (node (node (lf 85837127663781805736280084) (lf 95660598984728) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916399583387) (lf 1564740) (lf 103916399583387) (lf 103916399583387)) (node (lf 942115) (lf 990882084149559332) (lf 942115) (lf 942115)) (lf 3375425)) (node (node (lf 1368227) (lf 1116988373152940076) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 747672311913824264) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792478765) (lf 7674692312553558081592) (lf 68726792478765) (lf 68726792478765)) (lf 3416479))) (node (node (node (lf 1138699) (lf 116561319460916) (lf 1138699) (lf 1138699)) (node (lf 3020201997) (lf 860285394489851912) (lf 3020201997) (lf 3020201997)) (node (lf 8043744303020015894674) (lf 846753702739410956) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712122552) (lf 8117513259410799607882) (lf 16712122552) (lf 16712122552))) (node (node (lf 85771907383428) (lf 963862685005709328) (lf 85771907383428) (lf 85771907383428)) (node (lf 30239992635415) (lf 1099000915765919782) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389402717) (lf 1098959680724041748) (lf 8389402717) (lf 8389402717)) (lf 3457297)) (node (node (lf 103914386137229) (lf 756690502258327580) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570860061) (lf 1062960575552520266) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315726437) (lf 134151425392676) (lf 7315726437) (lf 7315726437)) (lf 3457359)) (node (node (lf 30239724216359) (lf 1116992771199516716) (lf 30239724216359) (lf 30239724216359)) (node (lf 7181393995) (lf 936823494653018120) (lf 7181393995) (lf 7181393995)) (node (lf 1949932) (lf 120958627840056) (lf 1949932) (lf 1949932)) (lf 109964249595920))))) (node (node (node (node (node (lf 1138821) (lf 123158389325840) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 954873077803057196) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053962173196812426) (lf 1098953083654275080) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7852679251) (lf 12617023548) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033517067) (lf 900827140072210486) (lf 5033517067) (lf 5033517067)) (node (lf 33538124849165) (lf 891817738707189768) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132995625029) (lf 945832893065232396) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255135803) (lf 129755928952906) (lf 8255135803) (lf 8255135803))) (node (node (lf 116558702747780) (lf 95660598984720) (lf 116558702747780) (lf 116558702747780)) (node (lf 101717107957911) (lf 891817740988891178) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718556701) (lf 8117477200926966628372) (lf 68725718556701) (lf 68725718556701)) (lf 3326229)) (node (node (lf 8117288054694580748428) (lf 900805692213264412) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8389107757) (lf 14094426194) (lf 8389107757) (lf 8389107757)) (node (lf 7315693637) (lf 97867675353126) (lf 7315693637) (lf 7315693637)) (lf 3391829))) (node (node (node (lf 2483134469) (lf 136352529055768) (lf 2483134469) (lf 2483134469)) (node (lf 2751782921) (lf 1117015860944044076) (lf 2751782921) (lf 2751782921)) (node (lf 7315529741) (lf 7748299120674179547148) (lf 7315529741) (lf 7315529741)) (node (lf 68727597867093) (lf 129754989428796) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85771370446980) (lf 954876383787122766) (lf 85771370446980) (lf 85771370446980)) (node (lf 385041) (lf 945860934504169484) (lf 385041) (lf 385041)) (node (lf 120960574963860) (lf 8707800028486463782924) (lf 120960574963860) (lf 120960574963860)) (node (lf 114852675792889672658288700) (lf 134155183489116) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10330320810210796666888) (lf 963865983540641808) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8120639543) (lf 14966734898) (lf 8120639543) (lf 8120639543)) (node (lf 1135028616763703452) (lf 7305676355290286866468) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3195173)) (node (node (lf 1269903) (lf 9298167905236374257692) (lf 1269903) (lf 1269903)) (node (lf 1597507) (lf 1099008064269221996) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 846770195413827626) (lf 16040911015) (lf 16040911015)) (lf 3440993))) (node (node (node (lf 4765048839) (lf 92369915838504) (lf 4765048839) (lf 4765048839)) (node (lf 101166412513444) (lf 954865381221548084) (lf 101166412513444) (lf 101166412513444)) (node (lf 8191291231262545068174) (lf 6272640659568023879692) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135043461982863572) (lf 990906273405468740) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1140973581) (lf 1117015865977405536) (lf 1140973581) (lf 1140973581)) (node (lf 1089971177395601554) (lf 936853735786283028) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398278219) (lf 90169885884436) (lf 51133398278219) (lf 51133398278219)) (lf 974959)) (node (node (lf 12550627467) (lf 1135023662652096528) (lf 12550627467) (lf 12550627467)) (node (lf 136351858475176) (lf 1004413780195098684) (lf 136351858475176) (lf 136351858475176)) (node (lf 123709958095056) (lf 828752498369429540) (lf 123709958095056) (lf 123709958095056)) (lf 3424565)) (node (node (lf 6509830169) (lf 9298113868637915480104) (lf 6509830169) (lf 6509830169)) (node (lf 127008023060679) (lf 6272631650169745866760) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040960235) (lf 11945934898) (lf 16040960235) (lf 16040960235)) (lf 3309941))) (node (node (node (lf 79791760605864921497911300) (lf 123158389325868) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633913991695749628042) (lf 9150593983432754987092) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 7305739392490930634764) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 936857581124190278) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161436819) (lf 85765396856848) (lf 14161436819) (lf 14161436819)) (node (lf 31339638464533) (lf 14966620196) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510321755) (lf 846758098370002964) (lf 6510321755) (lf 6510321755)) (lf 1056889)) (node (node (lf 103914386186389) (lf 119852807585816) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227824150620029098) (lf 134155384815684) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876163) (lf 8707755005684329529380) (lf 1876163) (lf 1876163)) (lf 3547567)) (node (node (lf 29140078338053) (lf 116553870114860) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729796874309) (lf 9002812823478508863496) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 936849882932084792) (lf 1957999) (lf 1957999)) (lf 3408255)))) (node (node (node (node (lf 1204359) (lf 107213658325016) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 1117002666804314156) (lf 127005875314855) (lf 127005875314855)) (node (lf 7315529803) (lf 114358336749576) (lf 7315529803) (lf 7315529803)) (node (lf 16577896691) (lf 1098981670956597308) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624254603) (lf 1008913531129298998) (lf 13624254603) (lf 13624254603)) (node (lf 7449468971) (lf 105012488110088) (lf 7449468971) (lf 7449468971)) (node (lf 46734814781461) (lf 1098955282677530636) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980598971) (lf 9003074068540780544074) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838675991) (lf 109955994976272) (lf 5838675991) (lf 5838675991)) (node (lf 135801968418983) (lf 990896932791222314) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709890977949) (lf 9002956945263654748180) (lf 123709890977949) (lf 123709890977949)) (lf 3490073)) (node (node (lf 8117414157133615890572) (lf 981870486713892892) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 95509714816837451367415836) (lf 1098993770618060882) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 6778560549) (lf 103365233573926) (lf 6778560549) (lf 6778560549)) (lf 3408215))) (node (node (node (lf 4630814725) (lf 878297595318222876) (lf 4630814725) (lf 4630814725)) (node (lf 3825541157) (lf 954858784151732270) (lf 3825541157) (lf 3825541157)) (node (lf 7315628045) (lf 9002677717688710758412) (lf 7315628045) (lf 7315628045)) (node (lf 112434528969722038816768052) (lf 1062952873401057340) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 85771370446980) (lf 1135020368882270286) (lf 85771370446980) (lf 85771370446980)) (node (lf 1369119578441187344) (lf 105012756545548) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 1761367) (lf 120955675049996) (lf 1761367) (lf 1761367)) (node (lf 139105067180253) (lf 1098999263142936668) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10330428900450345582600) (lf 1135002771930857488) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3825639449) (lf 1062972119552196658) (lf 3825639449) (lf 3825639449)) (node (lf 778327) (lf 6789203550022498926628) (lf 778327) (lf 778327)) (lf 3326245)) (node (node (lf 1564823) (lf 900812289283031080) (lf 1564823) (lf 1564823)) (node (lf 680003) (lf 6272523563778688778248) (lf 680003) (lf 680003)) (node (lf 1108016365720617126) (lf 1062942977796112426) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3539297))) (node (node (node (lf 13355786375) (lf 107214061027372) (lf 13355786375) (lf 13355786375)) (node (lf 32438747504683) (lf 1135017065582231604) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465225) (lf 6789167508031340363788) (lf 5436465225) (lf 5436465225)) (node (lf 2023543) (lf 14093533252) (lf 2023543) (lf 2023543))) (node (node (lf 5435957261) (lf 92361661284368) (lf 5435957261) (lf 5435957261)) (node (lf 31339638579237) (lf 990896931314827284) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510733439179) (lf 6789203541226405904404) (lf 121510733439179) (lf 121510733439179)) (lf 2056383)) (node (node (lf 15944730714125) (lf 1135030259721961488) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064487979) (lf 1098983325056270396) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 103365099356196) (lf 843877) (lf 843877)) (lf 3522871)) (node (node (lf 15100813469) (lf 837765192095219756) (lf 15100813469) (lf 15100813469)) (node (lf 8486466157489772093634) (lf 738665110243147784) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943819) (lf 9002902918560800620594) (lf 16040943819) (lf 16040943819)) (lf 3449251))) (node (node (node (lf 110512261111941) (lf 954870335063883822) (lf 110512261111941) (lf 110512261111941)) (node (lf 7315234859) (lf 1564767) (lf 7315234859) (lf 7315234859)) (node (lf 120410953392339) (lf 9002839847275296391180) (lf 120410953392339) (lf 120410953392339)) (node (lf 2039929) (lf 13288407110) (lf 2039929) (lf 2039929))) (node (node (lf 46731190542357) (lf 92361929850896) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325524299813) (lf 1098983323445657636) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725718605909) (lf 8117414150532183326740) (lf 68725718605909) (lf 68725718605909)) (lf 3219847)) (node (node (lf 121508719730843) (lf 109955995041816) (lf 121508719730843) (lf 121508719730843)) (node (lf 1548349) (lf 1004423676470984774) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 8117477209723059650596) (lf 1892547) (lf 1892547)) (lf 3293509)) (node (node (lf 88255274414891845003001860) (lf 136347495333932) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912455614601) (lf 9002839845076273135624) (lf 114912455614601) (lf 114912455614601)) (node (lf 1958095) (lf 108863999754296) (lf 1958095) (lf 1958095)) (lf 107212852920336)))) (node (node (node (node (lf 1597587) (lf 107214866432024) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 1117005965339246636) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5033730061) (lf 9002956938666584981512) (lf 5033730061) (lf 5033730061)) (node (lf 16577880275) (lf 111063291478076) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624369291) (lf 927848738104918074) (lf 13624369291) (lf 13624369291)) (node (lf 855780147877691534) (lf 860277698176778252) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672045589) (lf 7748542315054057996300) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846250171) (lf 134154378182736) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159239) (lf 119852807585808) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 860288695843356722) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103322218709) (lf 9003001981259928535060) (lf 139103322218709) (lf 139103322218709)) (lf 3473693)) (node (node (lf 188431) (lf 783712100559470620) (lf 188431) (lf 188431)) (node (lf 138551150198940) (lf 1826920) (lf 138551150198940) (lf 138551150198940)) (node (lf 134156258156708) (lf 134151559610406) (lf 134156258156708) (lf 134156258156708)) (lf 3391835))) (node (node (node (lf 10000375941) (lf 900827138327379996) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 8265069182209072152622) (lf 57727112224777) (lf 57727112224777)) (node (lf 100948774286038799349235726) (lf 738667309266403340) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136905641320661) (lf 1098987168514752580) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3154239499) (lf 1117009268907638868) (lf 3154239499) (lf 3154239499)) (node (lf 63225878470707) (lf 860277698713649172) (lf 63225878470707) (lf 63225878470707)) (node (lf 118211661586583) (lf 8707854071681992327180) (lf 118211661586583) (lf 118211661586583)) (lf 139104664395965)) (node (node (lf 6107144219) (lf 123151745187856) (lf 6107144219) (lf 6107144219)) (node (lf 3825541145) (lf 891817741928415288) (lf 3825541145) (lf 3825541145)) (node (lf 1827031) (lf 97867541135396) (lf 1827031) (lf 1827031)) (lf 3162411)) (node (node (lf 8191210140627507527822) (lf 1116985074618040360) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5704851525) (lf 8707493781512778776584) (lf 5704851525) (lf 5704851525)) (node (lf 13282128667113555558440) (lf 129753781469226) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3211625))) (node (node (node (lf 13355901063) (lf 107214866432044) (lf 13355901063) (lf 13355901063)) (node (lf 90068884478223274941366282) (lf 1135023662652096564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510223433) (lf 93467883945996) (lf 6510223433) (lf 6510223433)) (node (lf 8121147447) (lf 852036) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 100059182202896) (lf 1812111379) (lf 1812111379)) (node (lf 33538661834773) (lf 860280998322323492) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003542139035) (lf 97866467393556) (lf 138003542139035) (lf 138003542139035)) (lf 1958111)) (node (node (lf 51131384569877) (lf 92361929850904) (lf 51131384569877) (lf 51131384569877)) (node (lf 11585104750433446215706) (lf 122609103093828) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 942183) (lf 909817289648930852) (lf 942183) (lf 942183)) (lf 3522875)) (node (node (lf 352291) (lf 963865983540641836) (lf 352291) (lf 352291)) (node (lf 8486466157489704943750) (lf 8707601867903835865096) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 1098976173398753330) (lf 15772246187) (lf 15772246187)) (lf 3219847))) (node (node (node (lf 900812293645844612) (lf 107214866432052) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 59927477723179) (lf 860268901815189512) (lf 59927477723179) (lf 59927477723179)) (node (lf 120410819158163) (lf 7748479264659274694668) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905775554745) (lf 114362765934666) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 83418980840616371454885892) (lf 900812289282998288) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93091568025198314593222676) (lf 12819152934) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 68725718605853) (lf 945837291111743508) (lf 68725718605853) (lf 68725718605853)) (lf 3178761)) (node (node (lf 103914654638221) (lf 1117002666804314136) (lf 103914654638221) (lf 103914654638221)) (node (lf 8389107771) (lf 13557555274) (lf 8389107771) (lf 8389107771)) (node (lf 1990851) (lf 120957285662756) (lf 1990851) (lf 1990851)) (lf 3391821)) (node (node (lf 1026913085091496068) (lf 963870381587218476) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13960290440) (lf 846751503716155400) (lf 13960290440) (lf 13960290440)) (node (lf 16040714415) (lf 9002947957855609290808) (lf 16040714415) (lf 16040714415)) (lf 95668450738192)))) (node (node (node (node (lf 1409359877) (lf 117658683621400) (lf 1409359877) (lf 1409359877)) (node (lf 2751782949) (lf 1117009263874179116) (lf 2751782949) (lf 2751782949)) (node (lf 6241787973) (lf 6789068428839538032652) (lf 6241787973) (lf 6241787973)) (node (lf 16309182643) (lf 9002947960054632546364) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946263563) (lf 1135014320964337722) (lf 1946263563) (lf 1946263563)) (node (lf 8781505959233624260750) (lf 860288693293219852) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330785941) (lf 9002920912068589207564) (lf 121510330785941) (lf 121510330785941)) (node (lf 70926889558125) (lf 134154512400466) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 13745439023113) (lf 95661001654288) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772813337) (lf 909832140035276850) (lf 31339772813337) (lf 31339772813337)) (node (lf 1135030266232520916) (lf 747687702660694052) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3408159)) (node (node (lf 1319055) (lf 1134992876326256668) (lf 1319055) (lf 1319055)) (node (lf 1564855) (lf 120959097700444) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 8707691958588081111082) (lf 7047274535) (lf 7047274535)) (lf 3539291))) (node (node (node (lf 2617319431) (lf 981891931620196380) (lf 2617319431) (lf 2617319431)) (node (lf 101716168335525) (lf 837769590141796404) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912858300559) (lf 8117306059743079727116) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905641205973) (lf 990902974870536260) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11745222791) (lf 1135024766928781398) (lf 11745222791) (lf 11745222791)) (node (lf 102816619585683) (lf 105013293121556) (lf 102816619585683) (lf 102816619585683)) (node (lf 1108007568553951382) (lf 6789140490831622602772) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1139548161054572732)) (node (node (lf 12550643867) (lf 954876376337989648) (lf 12550643867) (lf 12550643867)) (node (lf 136901614297257) (lf 105015709335608) (lf 136901614297257) (lf 136901614297257)) (node (lf 12986944728738600452128) (lf 828752495953510436) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3195187)) (node (node (lf 270365) (lf 9150404808059149271080) (lf 270365) (lf 270365)) (node (lf 98531217821735768226848834) (lf 7748299118475156291592) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925227) (lf 101167015591986) (lf 1925227) (lf 1925227)) (lf 3482023))) (node (node (node (lf 22541666230281) (lf 116561319460908) (lf 22541666230281) (lf 22541666230281)) (node (lf 837765199679471754) (lf 8043735281518988918842) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14027448521) (lf 801717704049704972) (lf 14027448521) (lf 14027448521)) (node (lf 16712130775) (lf 1098999263142838340) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 136347495104528) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412501) (lf 909832139095752740) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956933029609626) (lf 828743699860488212) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8658067577)) (node (node (lf 85837127663781805736280076) (lf 3490021400) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001394393259) (lf 1826884) (lf 138001394393259) (lf 138001394393259)) (node (lf 106994141370981130044981282) (lf 90166933356580) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408193)) (node (node (lf 1400995) (lf 1135002771930857516) (lf 1400995) (lf 1400995)) (node (lf 40136939708425) (lf 6936741458422261956616) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389500973) (lf 103366441533496) (lf 8389500973) (lf 8389500973)) (lf 3441021))) (node (node (node (lf 2885787659) (lf 117660831105076) (lf 2885787659) (lf 2885787659)) (node (lf 7315234853) (lf 860288693024784392) (lf 7315234853) (lf 7315234853)) (node (lf 8929188018558074372242) (lf 8707709956493916209164) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712106168) (lf 8707809069770579001418) (lf 16712106168) (lf 16712106168))) (node (node (lf 954848892909928580) (lf 981877083783626768) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 65424633258023) (lf 860285396771553322) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510321693) (lf 108861583835156) (lf 6510321693) (lf 6510321693)) (lf 3490065)) (node (node (lf 121506572181645) (lf 783712100156801052) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074925) (lf 1098989372571549770) (lf 4094074925) (lf 4094074925)) (node (lf 7852597349) (lf 1062939679261524004) (lf 7852597349) (lf 7852597349)) (lf 3490127)) (node (node (lf 30239724199943) (lf 1135007169977434156) (lf 30239724199943) (lf 30239724199943)) (node (lf 129207314800843) (lf 945830694041976840) (lf 129207314800843) (lf 129207314800843)) (node (lf 15973843152) (lf 12348883000) (lf 15973843152) (lf 15973843152)) (lf 113262784528400))))) (node (node (node (node (node (lf 1204357) (lf 136352529055760) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 963880277192015916) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634058124478159274122) (lf 7674737322161552801800) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 990895278289092668) (lf 7852679219) (lf 7852679219))) (node (node (lf 9597722763) (lf 927848737836482614) (lf 9597722763) (lf 9597722763)) (node (lf 59927477723173) (lf 909832137216704520) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327672045651) (lf 9395798028) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980599027) (lf 134153975529546) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237015) (lf 3490021392) (lf 1237015) (lf 1237015)) (node (lf 135802102669491) (lf 1004413778987139114) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389369885) (lf 9002920916466635718676) (lf 8389369885) (lf 8389369885)) (lf 3375385)) (node (node (lf 8117414157133615939732) (lf 927827290380140572) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8389107741) (lf 14966997074) (lf 8389107741) (lf 8389107741)) (node (lf 7315693605) (lf 101166210285606) (lf 7315693605) (lf 7315693605)) (lf 3424597))) (node (node (node (lf 4630618117) (lf 138551552344088) (lf 4630618117) (lf 4630618117)) (node (lf 7046766631) (lf 1135030259721961516) (lf 7046766631) (lf 7046766631)) (node (lf 7315628101) (lf 81373255860236) (lf 7315628101) (lf 7315628101)) (node (lf 68727597867061) (lf 134153036005436) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 85771370446980) (lf 963883583041880142) (lf 85771370446980) (lf 85771370446980)) (node (lf 368681) (lf 12818939916) (lf 368681) (lf 368681)) (node (lf 134154714497172) (lf 9002947933666353479692) (lf 134154714497172) (lf 134154714497172)) (node (lf 114852675792889672121417788) (lf 15838576744) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10330428900450345598996) (lf 981880382318559248) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524279136297) (lf 990896933328093234) (lf 66524279136297) (lf 66524279136297)) (node (lf 1135030266232471708) (lf 93469494558756) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3227941)) (node (node (lf 1564827) (lf 783718697226567720) (lf 1564827) (lf 1564827)) (node (lf 565315) (lf 1099008066416705644) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 8707709972986590625834) (lf 16577781959) (lf 16577781959)) (lf 3473761))) (node (node (node (lf 9597689991) (lf 107213658357800) (lf 9597689991) (lf 9597689991)) (node (lf 92919873962120) (lf 1008908577555300404) (lf 92919873962120) (lf 92919873962120)) (node (lf 8781650092566125297806) (lf 6936723446222775697420) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1117027414004498644) (lf 114356189265988) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1140973577) (lf 1135030264486920288) (lf 1140973577) (lf 1140973577)) (node (lf 1089973376418857106) (lf 945860935041040404) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 104576584825608357357961290) (lf 738671709728833556) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 14093889000144529899614)) (node (node (lf 14698111115) (lf 1008926169741606928) (lf 14698111115) (lf 14698111115)) (node (lf 136351858475176) (lf 12819333180) (lf 136351858475176) (lf 136351858475176)) (node (lf 123709958095008) (lf 9002839860469435924516) (lf 123709958095008) (lf 123709958095008)) (lf 3359031)) (node (node (lf 270353) (lf 9298275998224501112872) (lf 270353) (lf 270353)) (node (lf 118210990497927) (lf 6567779555349635563528) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846266603) (lf 990889780730953778) (lf 16846266603) (lf 16846266603)) (lf 3342709))) (node (node (node (lf 79791760605869319544422404) (lf 136350381572140) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3020251173) (lf 9298167936022699835476) (lf 3020251173) (lf 3020251173)) (node (lf 50033618231379) (lf 101164465455116) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781943) (lf 9002947965552190685254) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 900805692213133328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864357) (lf 990896932388569124) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725987057755) (lf 7453331363877431509012) (lf 68725987057755) (lf 68725987057755)) (lf 1056865)) (node (node (lf 121506572230805) (lf 136347495268376) (lf 121506572230805) (lf 121506572230805)) (node (lf 9224227824150620029082) (lf 1004413780866187334) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876131) (lf 9002902910864219226148) (lf 1876131) (lf 1876131)) (lf 3178821)) (node (node (lf 55528894341157) (lf 117653515960364) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120437257) (lf 6936804508817045258248) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449731119) (lf 945857082321043512) (lf 7449731119) (lf 7449731119)) (lf 3506559)))) (node (node (node (node (lf 1597575) (lf 13086588952) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 1135017065582231596) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436432397) (lf 936823496263729160) (lf 5436432397) (lf 5436432397)) (node (lf 16846332147) (lf 108864268189756) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476787339) (lf 1116999922186387510) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 1098983321566609416) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158293) (lf 108861046964236) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315739) (lf 9002956978249003581520) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838921751) (lf 113254932512784) (lf 5838921751) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 105014769811498) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103053766869) (lf 120956211920916) (lf 139103053766869) (lf 139103053766869)) (lf 3522841)) (node (node (lf 270363) (lf 1008892084880769052) (lf 270363) (lf 270363)) (node (lf 139100906021021) (lf 14765514844) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443613413) (lf 8707709970787567370278) (lf 16443613413) (lf 16443613413)) (lf 3424599))) (node (node (node (lf 9463472261) (lf 107212853116956) (lf 9463472261) (lf 9463472261)) (node (lf 2751766537) (lf 1135002771930906670) (lf 2751766537) (lf 2751766537)) (node (lf 12249124504285802430476) (lf 6272631652368769122316) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 112434676543674628493180980) (lf 936857579513495620) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10470137988) (lf 963886881576763476) (lf 10470137988) (lf 10470137988)) (node (lf 1466419) (lf 1062954524816015372) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 9396092940) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139105067180221) (lf 9003074078436385194076) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1269787) (lf 100059182432272) (lf 1269787) (lf 1269787)) (node (lf 8120639541) (lf 1098983324385181746) (lf 8120639541) (lf 8120639541)) (node (lf 778319) (lf 6936777502612443775012) (lf 778319) (lf 778319)) (lf 3162407)) (node (node (lf 1826967) (lf 954855485616783400) (lf 1826967) (lf 1826967)) (node (lf 1630403) (lf 6789032397843495747592) (lf 1630403) (lf 1630403)) (node (lf 66527500509225) (lf 108863060230186) (lf 66527500509225) (lf 66527500509225)) (lf 3162467))) (node (node (node (lf 11208351879) (lf 10939170860) (lf 11208351879) (lf 11208351879)) (node (lf 32438747488267) (lf 981897974504865844) (lf 32438747488267) (lf 32438747488267)) (node (lf 6510223439) (lf 6936741460621285212172) (lf 6510223439) (lf 6510223439)) (node (lf 8121147507) (lf 990907372917112900) (lf 8121147507) (lf 8121147507))) (node (node (lf 5435957257) (lf 2952986640) (lf 5435957257) (lf 5435957257)) (node (lf 31339638579221) (lf 105013293416468) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003542139091) (lf 6936777493816350752788) (lf 138003542139091) (lf 138003542139091)) (lf 2023663)) (node (node (lf 33537051025429) (lf 85764859985944) (lf 33537051025429) (lf 33537051025429)) (node (lf 32439015923739) (lf 108864469516356) (lf 32439015923739) (lf 32439015923739)) (node (lf 876645) (lf 8117414159328276348964) (lf 876645) (lf 876645)) (lf 3359035)) (node (node (lf 15033704604) (lf 900815587817930796) (lf 15033704604) (lf 15033704604)) (node (lf 7896134315035445444742) (lf 7674584199774221926408) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943787) (lf 120958225186866) (lf 16040943787) (lf 16040943787)) (lf 3506553))) (node (node (node (lf 92368171745412) (lf 1008913530592428078) (lf 92368171745412) (lf 92368171745412)) (node (lf 33538124898341) (lf 12818645087) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605092925651) (lf 846753700323491852) (lf 133605092925651) (lf 133605092925651)) (node (lf 66528306077753) (lf 134153707094086) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 46732801155093) (lf 783718697226534928) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325524299797) (lf 1099000915631702052) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398294557) (lf 8707709960891962720276) (lf 51133398294557) (lf 51133398294557)) (lf 3285391)) (node (node (lf 88521223348365) (lf 116553870114840) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094124085) (lf 108864469794886) (lf 4094124085) (lf 4094124085)) (node (lf 1990891) (lf 936838889426518052) (lf 1990891) (lf 1990891)) (lf 3342661)) (node (node (lf 88255274414894044026257412) (lf 138546787024940) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13960290502) (lf 846751501300236296) (lf 13960290502) (lf 13960290502)) (node (lf 1958063) (lf 9002902921859335503928) (lf 1958063) (lf 1958063)) (lf 107213658325008)))) (node (node (node (node (lf 7158066364012550996100) (lf 109964249595928) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 963886874261880876) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7315628107) (lf 9127657480) (lf 7315628107) (lf 7315628107)) (node (lf 16577880243) (lf 8117477222917199183932) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624500363) (lf 954870335869190202) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260774) (lf 1004392886252634124) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 111060070252556) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846119099) (lf 1098992666073170000) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642887) (lf 123151745122320) (lf 14429642887) (lf 14429642887)) (node (lf 9076653868811560468630) (lf 860290894866645042) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890928797) (lf 1098959680724336660) (lf 123709890928797) (lf 123709890928797)) (lf 3490077)) (node (node (lf 10551960966120767406094) (lf 819740897712701468) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 138551150198940) (lf 15839256684) (lf 138551150198940) (lf 138551150198940)) (node (lf 1892455) (lf 6936777505910978658346) (lf 1892455) (lf 1892455)) (lf 3440987))) (node (node (node (lf 11074117765) (lf 927848736091652124) (lf 11074117765) (lf 11074117765)) (node (lf 3825541129) (lf 8043735274921919152174) (lf 3825541129) (lf 3825541129)) (node (lf 100949364644900102929465358) (lf 7305649320498383061004) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664576213) (lf 936859778536783940) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5301985295) (lf 1135023667417153620) (lf 5301985295) (lf 5301985295)) (node (lf 92487031301390908245950482) (lf 860280997248581652) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116066455) (lf 1062926485121990668) (lf 135804116066455) (lf 135804116066455)) (lf 139104127525053)) (node (node (lf 6107389979) (lf 136347495333904) (lf 6107389979) (lf 6107389979)) (node (lf 8120639529) (lf 1004413779926663224) (lf 8120639529) (lf 8120639529)) (node (lf 1827023) (lf 801730900605157412) (lf 1827023) (lf 1827023)) (lf 3195179)) (node (node (lf 1318945) (lf 1134999473395957800) (lf 1318945) (lf 1318945)) (node (lf 97926681115941660810297348) (lf 6051198663690790535176) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751456828358694338600) (lf 134151828045866) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309929))) (node (node (node (lf 13356032135) (lf 109962102112300) (lf 13356032135) (lf 13356032135)) (node (lf 90068884532266470469812234) (lf 1135030259721961524) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5436416017) (lf 765688909446594572) (lf 5436416017) (lf 5436416017)) (node (lf 7986667575) (lf 15838576708) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422724115) (lf 102258473893904) (lf 3422724115) (lf 3422724115)) (node (lf 64325524299827) (lf 860290893927120932) (lf 64325524299827) (lf 64325524299827)) (node (lf 9224371956933029675210) (lf 801722104512135188) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1958079)) (node (node (lf 85835946946058649289785356) (lf 819747494782369816) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 103916399648939) (lf 115461539381316) (lf 103916399648939) (lf 103916399648939)) (node (lf 942187) (lf 936838887815807012) (lf 942187) (lf 942187)) (lf 3277117)) (node (node (lf 417827) (lf 981880382318559276) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 9002749773083725561864) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 846777889579302968) (lf 1941613) (lf 1941613)) (lf 3375485))) (node (node (node (lf 109962438189190) (lf 109964249595956) (lf 109962438189190) (lf 109962438189190)) (node (lf 59926403964941) (lf 1004384089891045384) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410953375891) (lf 103363488743436) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712122612) (lf 8117504252211544850506) (lf 16712122612) (lf 16712122612))) (node (node (lf 117108525670547) (lf 927833887449874448) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 14966636582) (lf 1499191) (lf 1499191)) (node (lf 6510321749) (lf 9932668948) (lf 6510321749) (lf 6510321749)) (lf 3293449)) (node (node (lf 121506840682637) (lf 1008922871206674456) (lf 121506840682637) (lf 121506840682637)) (node (lf 33539064504349) (lf 14966931530) (lf 33539064504349) (lf 33539064504349)) (node (lf 8929278100447367282850) (lf 11006705700) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359055)) (node (node (lf 125355399856260) (lf 981884780365135916) (lf 125355399856260) (lf 125355399856260)) (node (lf 6107553867) (lf 8707709954294892953608) (lf 6107553867) (lf 6107553867)) (node (lf 16040960209) (lf 115461069619256) (lf 16040960209) (lf 16040960209)) (lf 107214061027344)))) (node (node (node (node (lf 2483101701) (lf 117660831105048) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174565) (lf 1135023662652096556) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315529797) (lf 6936642381429482881036) (lf 7315529797) (lf 7315529797)) (node (lf 9224480056519836713138) (lf 9002956967253887303740) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946296333) (lf 927851487487967304) (lf 1946296333) (lf 1946296333)) (node (lf 385069) (lf 860290892316508172) (lf 385069) (lf 385069)) (node (lf 134704470319253) (lf 7748569336651822268428) (lf 134704470319253) (lf 134704470319253)) (node (lf 68726792364093) (lf 9003002015344788996178) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 31337759301653) (lf 900815587817930768) (lf 31337759301653) (lf 31337759301653)) (node (lf 66524279136309) (lf 1004413779524010034) (lf 66524279136309) (lf 66524279136309)) (node (lf 1008927827197329564) (lf 91270471270436) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3490079)) (node (node (lf 1564833) (lf 9297996768450533867548) (lf 1564833) (lf 1564833)) (node (lf 1564847) (lf 1098999268176199772) (lf 1564847) (lf 1564847)) (node (lf 7986798631) (lf 846770192997908522) (lf 7986798631) (lf 7986798631)) (lf 3318163))) (node (node (node (lf 4764803079) (lf 1008913529384468508) (lf 4764803079) (lf 4764803079)) (node (lf 92919941079177) (lf 954863182198259764) (lf 92919941079177) (lf 92919941079177)) (node (lf 131405666967751) (lf 738667311682322444) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104664461525) (lf 1062960569982206020) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13892706439) (lf 1008926176385433690) (lf 13892706439) (lf 13892706439)) (node (lf 133603213631667) (lf 122605479165972) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108007568553853078) (lf 6936714443421567451156) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1139548160517701820)) (node (node (lf 14698127515) (lf 981901273039798288) (lf 14698127515) (lf 14698127515)) (node (lf 12416630952) (lf 105015977476156) (lf 12416630952) (lf 12416630952)) (node (lf 12987084341976450695200) (lf 7305739405685070168100) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3277107)) (node (node (lf 6509830173) (lf 9150485872852442087464) (lf 6509830173) (lf 6509830173)) (node (lf 98531217785703672605851654) (lf 8117233999950018412552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742763) (lf 9002839868166017318962) (lf 7315742763) (lf 7315742763)) (lf 3178869))) (node (node (node (lf 40133852274697) (lf 117660831105068) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053944579064422562) (lf 9150539933640156676168) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15101206735) (lf 97865930522636) (lf 15101206735) (lf 15101206735)) (node (lf 16712130743) (lf 134148204068932) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 756690501989793808) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286629) (lf 1004413778584485924) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956382669815962) (lf 7748461254658811691028) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658067553)) (node (node (lf 85837127663780156267462668) (lf 100059182366744) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 138001260109995) (lf 12818645060) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 1062939679261229092) (lf 1892581) (lf 1892581)) (lf 3440961)) (node (node (lf 1466531) (lf 100059182432300) (lf 1466531) (lf 1466531)) (node (lf 57729796874311) (lf 8707628889501600137224) (lf 57729796874311) (lf 57729796874311)) (node (lf 16980484331) (lf 846777891995222072) (lf 16980484331) (lf 16980484331)) (lf 3506557))) (node (node (node (lf 2885804043) (lf 119859854393396) (lf 2885804043) (lf 2885804043)) (node (lf 4094009357) (lf 860290892048072712) (lf 4094009357) (lf 4094009357)) (node (lf 8929206032956583854226) (lf 9002857861673805905932) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2056315) (lf 9002956974950468698186) (lf 2056315) (lf 2056315))) (node (node (lf 116558702747794) (lf 1008898681950502928) (lf 116558702747794) (lf 116558702747794)) (node (lf 11437512781245968695318) (lf 860290894329774122) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 68725987057693) (lf 9002902902068126203924) (lf 68725987057693) (lf 68725987057693)) (lf 3178773)) (node (node (lf 121508719730837) (lf 85765396987932) (lf 121508719730837) (lf 121508719730837)) (node (lf 4094074909) (lf 1099000918181838922) (lf 4094074909) (lf 4094074909)) (node (lf 7047258181) (lf 1098968476817358884) (lf 7047258181) (lf 7047258181)) (lf 3539279)) (node (node (lf 56628540203047) (lf 954865381221548076) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053962173398212802) (lf 9127362568) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1949904) (lf 129754720993336) (lf 1949904) (lf 1949904)) (lf 116561319460880))))))
set_option maxRecDepth 524288 in
private def p25285 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x165603d8be91bd20fa478783bd003637c41d58e010af21cac378876d076e10542088483092e16546338dfb19c2015c01a817d1e5603f22cac07b17d237a41f484311a8608d41de801b1be20eac7878e010af237b42cd86230dd61652311c1d10e461d9c3d981ed076e18a42db459580f62fa46f6803f0b360fcc6f483e908623c3c2ca8d43046a074433e83bd003637c41d58e010af21dc43d787d50bc2092c4e089bf07f2188c2ae455b8b3a08ac2da45598d1a1b6a218c5911bfe01ec5f48de9077a006c78843bd804237a200dc01b074e37a200dc01b1bd109de3c587e30e0d006e1de8dfb1e1e380400d807b17d20fa413b87670dd61dc42b2856108063c5420e8df2877b3c3c70083bd003601ec5f483e904ee1d9c37587810ee215942b084311dee33842018f151be6108478c44ad82fa029a218c01b0aca158420243bd892e12442458ce11bf637dc0718f0884ef15e42b28561076e12442458f0d0809006e03d8be91e1e38042bc8011011a319c00d8de9074e0fa413b83b71e363c246fd427780f62fa40468c670036025c6cd82770af21db4378872b1e3a37fc2c88d4303d708d475d407b9bd207ac03d8f1b1bf501ee7878e011e0a18146fb81eb002215942b1807b1be2023478484cd18ce120401384ad077a10846f943bd9e1e38043028df7099a15642aa85790aca15841ff8431087637b41ed83b7077a3b843b3407b9e1e380478286071b7a156c2ab81eb00f6004400285790ace158c20a8c670116366c2098dff0b223c846a18f331e6a377479687230dd61cd47944f35830202ba799c26f015e06046ee4f2984ae0d2c1634f0583d637a478d8dfb1e0a366c04580971e653c6e21484111e353c162bc8f291bfe3c842c88d431e5e1cac378876d1bd20e9c0f5801100163c3c70085650abe3cd46f8808d1e12319c1db842107ae0f6c7828df29e6b15e47948dff1e4216446a18f2f0e461bac3d78de9074e07440f5800b000a10242e18df30aba166c6f683ed00e13c262b285630906122c7844f2f8462099c75d4f2983d63c7678e8de883d73c3c70081eb1e52350c79a8f2f1bd13cd62b3856505e20b6c6708dbd0062038400b4f2f9e1e38042b285611e5e1c8c37587811e6a00bc0188c6719c2105421484971be237ec77b84049e6b3cbc39586f10eda3ca46a1802d074e07ac7878e010af2159c2b280171e56338424b83b707ae01c2799cc671e6310546f84f2b81a61cac378876d0e461bac3c083a71e1e38042bc80e101c636f46fb8607091611a41db84ad1e553cbe7948d43005a07442bc823103d93cb60e882ed04de07ba794c5911bfe37a47948f249e5715942af83d707b60f4c6f64f29806602a2793c17b01493c862c88d43005a37a20f5c1eb0092011c0018b39167637a4013802b18ce33840b1c0a502c605bc0da41eb9e4237a40f58d430b2237fc001842b0152319a792c42b18cd3c8e0ba80a483d7012c6c381d3001a3c3c70085790ace158c11081eb03da0bb416d8ddd1b7a0b1c1ab82671b353c860268ded007600346f4872b0de21db439186eb0ee2166c1d48f0f1c0215e42b2856307b60f041db84ad0906122c23e8df69e3f166c2da4f0f8b1e37fc7908f0f0b26350c6f4802d0af23c7c2c98d430b1e09f46ff4f219bd2163c78e8dfe9e3f08c475d4f1d882610ac78dcdf1011a319a787cde91e1e3384213842b1bf63c66633817d1e2f00d40534f15886210ec6f6859b007e0efa789c03100e13c3e39586f10eda37a47878f11882637c2787cde90aca15847888f0f08093c462c98d431bd200b41d38dfd0af215942af83b7083e0f5c1ed83e91be637b45f4843b009a0f42787c48d09263c366fd84cd1bed3c2e3348119062509de13b82711bfe16446a14f099bee133423f4f0781922fa2782cded08760f42781c02703aa09c42c681ea9e03002c00280709dff186c34b82c69dfb123c06c80f49df7162c17881ee9df319a408c84bc9def130c2668df7075a181406c846a9deb03d4380c7290f761c02779c10d0ca604ac3398ef18e1a1eac3e74eef8bde0a6a082c68b09b503fe082800701fd2eae5d5827d04f62ed25d5cbab05062f5203cc08b014901de03c800300ed3bb6298854a9dd30ec47744eeb9dce03ea774c5d5012e100a773c0df01ba06d276dcedb0e5d111e2fa844685330e7c14c4ee58a6e17d42244ec383be3b0a771c537088d1dce3cf87729dc31bac3b84edf83b207d276ec7711db71f4c3d94ed98fa61cd23eac59b077d1cfe37687b48ddf1bbc39f47318e621f5439e4ed78faa1cc214ac39f05291cde39887d50e6d3b563e9872e9da707640fb4ed18f4e1bee3de86fa9d9f044c08b8016822b045408880169d9b1a2c09f84da9d97015c10b464b81c20b12322c64b0ac61912764c32f06360cb44b94ec784fa09ec1338c589d8b35e41418c3a9b4f0a0c1358da69d87038430982c48313066c0d181889d8304ec09f84049d7f06740d2818898130f6c1f48c089d7b0c0c1a14ebb83a207aa75ccebb1d723af46a982cd1b853aee75d82e305960b7c69c4ebd85a20b9c6974eb99d723aee75d82d705da34b275dcd4705a636fa75ccd3b1b760b6c6f14eb7865a0cbc4124eb5809e014c0da4eb3806a040a5d4ceb31752006c00f8c1a97533acc5db802517513ace00e802300522eaa758c1cb0745) (q (ReplayFast.packedGroup 6 0x1d6439646f98eb21be23a0c7590e811dee3de877a8f0f1f343c347458f9a1d123c7c7cd0f1d1eee3ed87d88f2b1f6c3ca47858fb61e123bac7db0ee91d463ed87508e871f6c3a146f38fc61bca3c9c7e30f251e2e3f1878a8eef1f8c3bb474f8fc61d3a3a3c7e30e8d1ec63dd87c28eaf1eec3ab47398f921ce238fc7d30e3d1ba63e986e88f031f4c3c046c78fd21b1a3d7c7e50d8d1c863f386c68abb1ec42ae471f8f5e15720cbc71f032d1c6e39081968de71c6c0cb40018de60002374c6e90001132629584c8895f14b425744b18a5a12c221ac52f086910e6297843888d70eb42354f918a5214fa29dc5290a7514f6294853c9eef072c7bb4f71847e3dc27b3c39b1ecd041629981048a9714c42a54f4f83b63d3a4b9c1dd12e53d1e1cd8f469eaf0ecc7ab4f2983b23ca2796c5c31e593b2e1d88eca9e0b187478247a987621ea2375c1cd0dd53bfe0ef8efe9c930ec472443bd87520ef23b8c5330ee13bbe1cf8eee9d9b144c7664297873e0a5a14ec39f053907c60ec81f083e707640f944498a6e112212ec1dd04b909860ee826084bf077412f44d78a66135a203c3b1080d10061d8840087ff0ec41ff464b83be192a222c5370889110e29b844286230e741884315873a0c5218bc39d062d11e61d9847886d70e6c1b5436587360d921b1c39b06c5085e0ed82168427076c109421983b60862131c1dd04c50b060ef82c0858b077c16244818766120223dc3b308f508460ed821087a70ebc1e944c18a6a130225fc535097d12f629a84bc861f0e741874313873a0c4a164c1df05910b0e0ef82c2858f077c163426583ba09921eac3af07a90f461d783d0879b0ebc1e643cf875e0f3a201c3b1080510161d8840488ff0ecc23f44b98a6a12e225dc5350975151e298854689bf14cc26f44db8a66136a26cc53309b1137629984dc9d830ec476045458a6215122a4c5310a913dee1d78f7a9f1f164477b4f4d87663d327a0c1dd1e813be629a8ef88ab7077c2ad4f0b873a3c2a7c6c5ef0bfd3e2e0938f898f4a1c2e3e6870a8e3b1c740cb4f8780560eda3a4c7cd0e913e162f785fa83eb084410980030abe07d23e2c62d076e1db43e24f8381ae25627c0c7030f893dfe2ef85e10aed3df6025805707e50a4e36d829303693dee02b85ab07a93de605e80b9002d0ede1d383b69eef14a4373853e9eeb3dd4247848b19ed3dd668484971c993dce34585130d7911f61d9847c9ee307640198f4f1edf157c76f4f6d837a0dcc099815a9c9f123c7274f6b8dc614b47b484670f261e543f187db0f421e3429f8191095d1c663b287189ed304dc342846709913d9e34683648a8714a42a14f658bd617a42bb4f638f4a1f2e3e687ca9ec30cdc19c832512ad3d7e209842b19393d7668a8e5d091a3a7a78dc6c90d7125661d3802b01e63c6c1db447d8c3a11f2190c95906413d6e1d984a69eb314d433283c5097d387e6788e1f091a383223ec0e508f926f63768f4b0aed25ce1d885d50aed0d9e1cd836692b30cd419189bc864325cc19089589eaf038c23f4f558012003c0374f539e963d3a7a8cd73090a35627a7c04b042d3d36299853508f13d2e2d485a50db50ade0eb82b69e930ecc071847c9e8f1a341b34f45876611f271ac59b007e16dc033879f8f6e1bde3cf86f6886738d472084331c950da61cd83689e870e6c34683689e83175404b826298b31b7431386a485370e7c14d41f783b2164c0fb4c4f98b2313c1368c7c98b30a041348c589b4f09fc6d34f3f8afe16da79ec1d500fa094a79dc2971d9317cc2f885768a9711842a54cb5996a39541f18e30996b0fa41ee8e6c948329047648c89082632d2764ca411d9210446454f3987d215fc1db4ec9882e290664d8c99084e32024b8c4230842103c71e496b9d9225ac1918339148125ae7648971064a25aa79bc03901f53cd6364867a9e670e6c307861306d5396e20c84151cb53cb60ea808504ad3c860ec8f208edb1e7c3b64f2b8b26190a381c79f0e053ca601b81f09e4300dc0fb4f1d8b1e1acc3214f1b8ede1c163ac8704994b16ac6524f1981e2056a78ac6e107453c3e76c87229e1b02bc36d4f09875e14dc29a83d48e77021412a45878fa61cea2c1c5830b16161c73045839abe160c6b04f0581ca1202781c3af00a203041ea4ef7806e3b7a765c08d08010566294854102b239e63d187118fb61c42057c6890d0e15da055c0ab000a02ba10ac1db042939260468402994b076c76547b5994a39243da8e36994b39e420a8413194939e673c842b1925270634585130d7d26fe09a84ca8f6b106c2098c82888f14dc06084468f53023420247718d1e11cc26d47358ec21cbe3d587a88de300d4773801686a71a1409b83528ddb17a436d46eb8a62145c2a346238a660e6c34b86da8b2b18ec35e455b8c3a0394162418d8c1a15dc32d86468317062c0cc818c88630b7424b80d701e90f062c081ec877b168402283c08037006c6fe407b806a03ea00dc5790ace158c7878e0100f62fa41de801b1be20eac2188d4303a208d42ca8d870b3a00f46f483e90c461bac397820505ee156c0f682f105b633843258dbc8ab70fa439286ed0f6a156a2cac07b17d210c46a1823503a20ef47878e010af2159c2b18de90b2a07b417882ed05b633846ee8dbd01c20b1c1ab8d9b1e06319c01a817b01f5) (ReplayFast.packedGroup 6 0x435485b862105b60b9c58a8b1b16520f6c83d821b21ce1cac392876d0e7e0edc3149082a1cf1d948518afca0f70e7483d50e595b2438e16d8b18a1c31c9486fc73f210543767f581eca1b7166c86cd0bb03d9435e01f812100cd43561cd839d073e0b0c160856b001a08625b8c39b073a2dc2869c39b073a2d8c84e8b1896e32c6c84e8b70a1a3022c13250cf966a0f6c2da50cda16e0e741cf85970b3608640258a84a1971b5c2fd50c98b360f8c85cd0b90ed1431e1cd839f218b175404b8264a1871ba439181eca1830e6c1ce909c9faf16047eb83c0a17f0c9446a50bd867e2cf285dc72521731cfc2da50b7873a0e7c85ac5ab00ae0862859cb39173219bc5c950b18ad242be0058218a15b17243d4503ba07601c2855c04d07a542a635b8181072d429e0a5869b072d42961cd839d01ca1874164508787360e7c84349fb864627ea851c39b073e3f32850c325064603cc7c0862ca13f05ec1c8509d8c260b0a846d09b0736067c0d386b72119426e2c88f20a1330dcc524509782fa03fa84ac0110201424e1ce8342a12305f4759508f8c221ac4324508d830a0e42845c99906ea2672844c6b70729421e045825ca10b19b41a1508387b6166c79f50818c16036c234507f83de18b43d88728a0fb0e6c1ce82c30582158c0038edea0f741cc1a050798d660e4a83bc6111ead41d61ce833ea0e71b4c33b50718066164c76f506f873a0e7c0258210a0db0e0478a506b8e8e1d6a7dfcfbf1d7541a60ee81db052d419e23383f709d639ea30bc61b0c2d1a9e34186a6a0cb18dc31f8ec89fbb02dc7ee50638d9e17ea830c653021a12c280ec1c9016640742a14e5b82921a5c26d41318dbe396a04ec09d0262057282fc667062d417627283f7089e39da82dc6e720b3072422d8542a0af13fc0ae4beb821a194c2574bc9979208ec1178d4497932fac1188bc88e9b150c828874d0f59415676784be8de3022c0ee86f0a0a700dc1254f93837e04d42748f931f2140fe194903ea0a30ca40858655060130fe141827d187d413e6be827b196d41367a081dd09be024c0a182630ae2005a762cec504fa09ec658504b82321302824c1c50255411e329867093eb042c08689f4a07f042c81f4e8994821f0c71e842b1d114116086903ea0873a1465884151cad410627d84fd09ee268a81fc6e31f8707147e1503d800640ee00580aca06f070c81b5039839a145c2a4503787021b8419683a2a06b04f41b44fe780be3f9a807c10f201d40ce0b88ee6a063405c75c47518ea21d72817c08b205b172c1304f43871e3d0a815c13d1e8d40a63098646a04f11b425e50258b1e190a811c1ab062d408602f812aa03f03ac0dc815a8e971a04353470d8e1a1d2a80ec4370ef61e9a80dc2b106a5406627c81c51cb5405e07082c0a02b046425f4e5b9f22396c35250139ef20a6a26cc3b307621362808c6131e39403e32b82fea01b003407d477f8e361dfa805c1350991401e1038297052a1b3c8035009840e0a6c803c1ab062940162368ef89e5f030479750038b6e400639f876893db01640fc8248926f27b449b4fff839a15227edc39b1fb53ff601889bf002d3fee7138ceb092e38127fcce5b1f213fde2d383d29feb03840804ff38b2607ca7f8c0331fdf16447694fed8e2e1d827f5cfbf076d3fa63c587a10a8504e609c813b002d3f9e085812a9e8704f47a14fe58a863e240964fe381823bba7f0c6610db53f7e1fb8fdd8bce10da7edc69106ce185e30b86da9fb300e47694fd78b6e3f5639f87249fa704cc1b9815c9fa313fc36f85409f9f04cc34183549f9b172c12f4fcb83961b9c2a14fc98d4e3f1e3dd875c93db0aa44f64fc58392017c7e1c5431f833e240954fbf8e5a1dba7dec68507ee132a7ddc3a31ea604aa7dcc69709bd3ede26f84dd08da149a7dac10f09613ece00382c49f633d942ff4faf8166034238ec7110e393eb609b84ca861f0af41874fab8dbe13ec2ee8efb0a813ea60e685190a913e9e0e68eec9f4b16440f94fa3827e13727d0c5ab07a53e7e35984aa9f3b052434b84dc9f371c3c3ce4f998ec21cbc2a146fd8dfa1d827cbc5191e753e560198ede9f2739e40ae4f6b8e6a15027b4c08d01593d860ae8e790a813d4e38687609e7707342a34f398bde0a62797c5f505313c8e37d87149df71a9c72dc7bb0f4538d63978f76937f011c02481b4937b002c03747c58b121f123f4c5ed0bfd07c601981f08fcf1b7c27f8f9080f301e405280b905291f962f782968fc7039430e82c68fb7076c4de4293873e0a4a0b1c03502c51f663298f6a8fab0e7c79d47d387c638d23e6c1db1ea505660df81588a7f1b8c29f47c98a563da23e1c41b1cb51bb60108f388d131a2437643219ec20c8239dc5c30e751ef629589be87530ea43ea47ab80523bea1e0c1d107811e6e0178f22886300ac21847658b023cba12bc1d504ad09560ea82548a8314a42a0420583a60812100c1d30401080e0e9820283db07440f641e983a207a2129c1d504a507be0e881ee8577075c15d42b983ae0ae2234c3ad08d10efe1d483be899714ac26544378a5e10da263c52b098d1c6e3b2871a8ec71d943b147558eca1d523a6c7650e991c3e3b2870e832f1eac0cb47898f561e2238bc7ab0e2d1df63d5877c8eb31eac3cd46fd8f561bf2386c7ab0e1900063ac80008e5b))) (q (ReplayFast.packedGroup 6 0x158c7904251874e0944852803b2146426c5528a9909161bdc54e907d0436090c5398aad007a1bb42ce828b0ece1ef676a82028def0e6c37b908d07251bde1d08a9e83eb2a8484d8b60832f2bb4558909b1749020615780810b1a162c869408183ea09445ad86f7032e2d6c12881f50dee2a4c8528aa5091a0364535802d05e218143de81ed01021cac39487030f6203cc19c862c8f7b087401d46f7a14a00ec5648b8b0dee0874178848d01b229bc01681ed01021cac381876d01e603d41db812102960f5c2348a8c8def43045d144cb801602a2234c02f20750eb635b85e2832f4304558408185e207b4302848f01b20eb401d81d30e461cac39487810e061ec4234846b1dfa03cc316862f0ca6043434084f5026a06e436e86731de61f3c01e8759032e1ba404084ca84a30e6c1ce901683ff07fc128871e8af708740f641f587360e7480b81f48783122c31642c98cde18b20facac903ea00b41d3803b0b3a088485281d30dee0f04391872b0e521c0c3b687b10592125c3768b850f0203643028efd01e61c7c234846b0c5a18bc0dc810d07f61a0427987bd0cde3e6c09542c987360e74164909d15610b26016803b04420f0439587030af60b241cd839d073e022c132856f05850b26852839b073a2c2458880d9091a184c07a82c902961ede00386f98022029a2bdc02d007608841e090a507360e742bd909d171915ee01d859d07360e7406c848d0586180c309857a8def07d4016803b0b3a42941cd839d073e0bc416082c301a60044301856f0c2609945588b11171a12343b2857b874e00ec0e987230f021c7c23585bf0b86130c5d290ad16f907d6157839b073a07d480b90d305e22af20fad0a516ae0eb4550803b0b3a088415781d307360e741cf82c1202e0b0c86980d300222af4301856f0052123c13283c116021c8c3c0871f08d616fc2e184c316c242b45a9406987360e7c2e590d080cf0fac78f403b95ea00ec5c981f51ee242dc53c821b047a01a45998b4f150200fc1f1857b0f6e1bdc37c80190072019c0908abc8df31b5c76985910bf515ee85b8b4f1ee22a041f1859b043607d42da406994f208f410d8f71216e0e741cf86f90af629d4010806914fa29ec054800b0432157c7694a7da16e3dc437c857b14f208f453a8069073a1b4c0fb8aea80d3008485b8f710df229e411e821b007200dc53d806901922a4c86b8aa280d30194034803f02422b0253dcb35153a00fc58b4a79873a0e7c1088003150929d67b88a7d161e164c7698f7104ba29e41cf8039006e29d453990d504d629ec1678ba1920e2dbe15289c8961f3dc453e839d0da62bae33c896a950b0e741cf8f6f04251be61ed83e9150915ee37c87b9216e2c3c2bd821b047a2bac37c87b9073a2dbc336896a96df15ec10d839d073e3cfc2cb8b3d84322ca60018ed2961f42dc1ce86d3073e157c2c98213043608f433c896b15d72cd42cd90ce950f15a42f1457b873a0e7c10880031dbd09761cd839d073e097c858825c83eb15ec5af8585174207d454390a3161d07d60ed839d073e08f40fa4a878af62d7c2c28ba10b122e8c85b8b6f1ee22a341ee839b167a43545948a8720f22d2a2bdc57903b60e741cf857b0afe15f45b081f5047a2ccc57590a31602426c76990d3154200e41358907059e2af2543c2cb150d3dc611f906e95d70e747b88a810192426c550403b80762bac2c0857f15b12bae5af858d15d500ee01d8af49dc30e7c5cec2a5134d2dc60bf80fc968704348238b219de2049a58dc5c91c910efe2c786b10c8100ee57190cb163600ec1df4b05892e3e0a1dfc6d3077e19dc8494a43805a43840f643bf8da619e485989368077432c58d90b7073a0e7c1df802900762d3c5af90eb0b362a04837804b16e2086c10c8b3303da15ac392873f14861acc1d08b3e9487163c521403b877e432c58d90b700762da2521c6430cda16ca01dc03b07b62e4a01dcb05007600a42c7839d073e2a34837804b043608640f6856b0e561db41db8483092619243588b9c877f432c58d90e9077e290c582cb0517252c5e0648064960b00b486c4a4380b2188458b802d0b1e2c6c85b839b16de2b0411a83e903da1cac3b690a3160a439c521907a950f0e6c521c34d07e6290a1dfc58f216e2a1c1df8a8516e2439459a86b307422d0a543c58f151a2dc48728b3d0d660e845a543bfa1d200ee01d8233164100ee1ed90cd005a0e9c2c781d10d9a069c1ce839f03da1c8c39587251dc21db439f83b72106120c33686450c8e1ac42b586030ade184410c871f09b600ec005804b077e10141fc8a86a1d342dc5a78b5f21d21acc59f90eb15022dc41d08b32a1d7166c1ce8235003e0f8c0f687250e7e16dc336896b06862cca874cb5f216e2d3c2c790e51502007c86c50e5873a1b4c1cf804b16e208642b5867b0c8543662cd823507c6436258dc39b21aa2c6c56c8b1921ca0b4c5b19079167d2c6e571839b16362c5c1698b9920f60e4c5a350e7a16e439c2418cb5076d439e1ce839f0c9215ac10c90bd80060034080507b8d662d1a5b8c24120dd2c8610d839d046242f258bd0d5216e2cbc5b88b29162e086c11a906f14f52c5e58b802d16423aea58bc39b21462bf41379079162d2c861ed858f0e561c943b6873f076e420c241866d0c8e191430886b1164212145934b1b805a) (q (ReplayFast.packedGroup 6 0x14d429989fe94bb3e043174a59807207da523cfc70d4929165ca8a3795160fa45ae4a318ade178a516c5350a6611ea515c6111e9911ee071847a93ff0ecc78249f38b223e524cbc2f103d91f862c88fd88fa314cc29b87cf8b920ffa3a9c04d079d0da634b814906d11826304868305711cc627d86711ec63e420ecc1db03b2091238ec0571f411c3e29484f90c4a14fc380cf630ce118c61a582628bb3011410145978e1e1f822a8c55105b60b745db455197720bc45e34287850a0a1a261c2ed050a07ba234c6b705650bee34584d68567172c2f1428785d6054c77a81ee849f1724201421f8baa10120fec51d027e149a0fdc51d0a4e07d609f84de82ab0c0c10b415186060b1208ec669209503ce01681ee816b036c16982b90aa207ba041ced70e4901fe1cd817f132d01a6571808100d2120c5ad802d0b1a01fc04180b515362a4c54f828705b2035c0f787230e56161c38180f502aa0dcc55582b90936182c55240b5964602d416982d9157502d65a38b230b1a00b41d384830af61cac381876d076e0f5c05a80d701ea052c5c986ed08d22a2205ac03b07360e7c08e40838906130c0798b230b1a00b4241803b07360e7c0418ad3169a29c406b857b0e561c0c3b680f5076e052c0aa8151029e07d45cf82fb06e628ac1c381fb149202d428a871b148e1eb422a853c810700ec1cd839f01062aec08ec7d10dee2ada041c6070b1a00b401d839d01ae020c2bd87230e52161c3d882b70c5a0be433683431661020e06b86070b1a00b4041857a81e7130c2c6802d15362a4c54f82871562035c0f7860701071c8c39587290b0e1c0c3d882b908620dec317407f96b601a4571808100fe020c24184c301e61ca43d8872b0e061634016839b073a2b241c8839302961a6c07a80d7165e2c544b5866d0c61020e1cd8aa7010628bc83c8a308107020c5178acd13fe10443e78ac28107421c0418b2281e71634016857a810700b401d8b3905f2087c06b803b032e00ec1458b0a80ff2b8c5ad858d005a01a4241808100fe2a6c54980d705b2020c55887310e021d4a041c60705b2035c01d821d03f901fe5718b5b00d2020403f8a3d010612aa04ec6d90ce1020e1cd90a880ff421c2c6802d074e120c01d81d3035a1b4c51684c300fe2ae455b8ad115a609cc2df860703de1c8c395871f0eda165c2d083b71582107c20983d7158a2b0c046843b0802409c1e6407f945a130c843836d0b1a00b41d384830076074c59180d7049e2c445388ba504e607bc391872b0e061db407a80f3076e052c0dc842707ae27cc01e811d0dd201fc041871d0139093e5cb836d0b1a00b401d824f04fa07ba127c60701ae0e9c0e987230e561ca42c387030f6210c431785d90e3e1674159824e8987130c55c82f1165d28b65178a2d146328c456882d9165528c64ff82d9146d28b62c6802d0ea61cac38189ff0e62035c51b8b2a93ff2b342138ad08ea70e6c1ce81ed04360e4c31d83408e63120c1cd839d01ea052c1ca863b068501a60348b5a8d3b004405445518b0e1c8a0cbc1970e4607b42a8854d056e1cc410041979daa161c0cb41fd8052162c3a981ec80d301a45718081154e07f434e849315911a760fe8ac9171e125c5178b9883fb421c0fe8ab7210e2bf416c869c8ea70e6c39587290e061ec407a90a70c5d1a761cf82fd945a0a7c4f2424f8c0e0adc15c862f0c5a0be417e8fcf0d3a19cc3e5875283fb093c0fe8ab9165e0bc401d839f051628b24f9c469151d093e0fe824e8567181c06b87230e561ca42c387030f620adc15c843101e618bc31682f905fa0d3c0dc85070dba057433987cb0e25093e261826713e600ec1cd839f13fe274c159824f03f5130e16d82d915a507f626181fd145e104456641fd810a00ec1cf8413148a0b6406b89f3145a07ee2c6802d074e074c0fd81fd218527ce1cd839d073e2964518824d13e529161cd90791655130e261858d005a0e9c58e8ac305b228f45bd8273148928f61cd90788987130c3e78ad11656163401682d9147a099c0f74a3d874e28f23e7c6b30f9d130e1398a5d157229ac3918781084e2b340c086b50a4a130c2668ac708d7036c2354a6b8b1a00b401d8ebb04422b3a52ec2730b1a00b41d38a2f146e0b64522c1ef147b07fc3914a37884e2c9a517c39b0302265e35a839488d7182c235406980d22d1a4cac6b1056b163c32441ff8076074c1cd839d073e28fc5228a2d056a07fa034c069154d0a1e13782871532428c557406995c602040348b5a8f9f163c2e485e28af715ec01d4069873601a43e78ab905a629141a689948f9f0e6c1758a4506e22792034cb230f9e26542468497092601a44cb8413172d01a60348b1116122c342c7908e932f2c2c8638b74932b2adc3e8d0c700d22b0c2098ad08f9f0b4c01d839b073e1bde1a6828b14551b663b187d084a3074c03f8041000107d61cd839d147a0dcc4cb41978402155415b40818102065c54a90a507360e741cf82c1202e0b0c008856f0c26099456a81f507262b8456c8ab5091a1b341cd86d9073e0e440c08ecd15ce12a435c90ad15ba131452e8a37049a28620fac39b0ade0e7c1328ad515da2b8456c8ab5091a00ec56b82ef05160e6c1cf8a2d145612a41ba8373145e146c4ca4197832e175c8654197a18202040cb81f504a22abc1cd839d0586) (ReplayFast.packedGroup 6 0x2f5a703c6e50386381a35cc6cb0d7139ce75584131cb1399e31387010a85302660b8c0917fd39960e2865502161b8c2a187a51cc31c2c3a487cb05fe049c16e86709c8f1b3c33d4d7d9aee089c68f4d5f8096012418b47738dc607142a14737889e31f2399cd7d1aca0f6c6af40a582d2029237cc0350df1080e39b8202877b1ccc3b983bc9c6710fc02b83d09bab35f46ea8bd49c5f2f446ac83dd1ac5385e19c8a0c9c0f414483583a292bf0c944af4dd587c6359263ec1c318f937360bf80fe9a2f022c14a4cff9f16150a66bc3bb0961334e0e58c7c8e6b3ddc39a8b4098fb1b9c7cc8b408f3f1e7c03246b98a2a1ae2639c66f1d5530fe4f28a1f0c4e287237cc17b0df203ea607cac313cd302e0c080aa980f1b3c33b4c038992150a5fdc20706292fe60778988978f19543394bb981b21ba25dbcf630a852e265c48a0187020dbc5004ba5926e0cb44b34ba398e6104c6374b9f882a31f25c9c08b01512e36315862914512e2e7308e8d082a32e25c4c9ef06ea27822dbc02107d200f455d85b700c92dfe01780a896fb04347e14b7b809a0f4256fc0d715bd2de604982608c13123c30440b58c1602d25b9c1c51fc92db636585fe859315f41644287804a0a1a387c6dd0e1d2d9e229901c948715fc5214b61987e413a5adc1bf20ad2d5e36f901896ab07047f34b5388b63f123e6d06f0f9913a60df84e8949f16045274aa58afe2a922acc39b0ab12d3e05b8fde969b04dc7de453f8a5214fa0f5c01f03d52d160df8fd08ddb0e9c3764b418dce3ac259bc49f20ed2cd62998ecc8dfb114405981c71e2a1bf40684b3187262cbe1cc813d06d52cae5e4822d04722f4a593c4cd08092c7e334901485ff195417f4b1d8116021c14c4b17827e136a58ac055079d2c4e2d183d0960f01440da4afd95fa33541698cc495fb0bac16a8d3487c32c4c57e8b0707c60f8257ecb1315fa2fec1ef8c0296272c545838b1307c12c5657e8bf896272c1c1f58e2e87c30f847234b0787ce2c1a588cb1107b60f6474b4b119ce60f947334b0f8b3a080a586cb0d05b60b6467f4b0d99a60bc46e64b09961237541788cd696130b6c16c8d16960f0fa41ee8e6487c30fac1f08e3295fb2bf460783db180d2bf61f283d918152be630b82c695ef070c093481f83b60ebc2d580ae89d313a47c8481d903a207c2bb44d389a6109c2098e1689a7381c20b8e02812b0254269840495eb022c1314af38d961ae2578c1bf02b52bb60de8fd295d31b8c8234a7996fe29e45894adf8c0e0ada561c6e3038a3fa45f54aa587b63e1a54dc40b170507a67658b7680cf019c5528aeb03d22b0a53dc6110901019e0338b5d15362a94575857f00560edc3b4873f14f62bda556c7cb0ce129ee56385b514f608c45724067954a0ee41f98b5d15362bac2bf802b076e1da439f857f154a2a2c11d8aab00ce2e0a3d5c0291dea07b239dc1d10f563c3c39d4a9d891a2e1a54dca9b16ba125c5cd4a9b953a120c54d4a9d891a2d72546c38f0d792a260bd8f168c63161c0eb871f057216f43184a7b847e41c2527c23503d928b60be851e8eff09047a745b79daa1bd21fdc56f0ac6178a119c02d21b907a65658acd0fa214cc0f48a97215a29ec56f8adb08222ba2100c08b04c107a656581e914f62e420f4c1e9172a160456587d10a662aa485683fb07f21dfc5aa802d090a0edc3b3876f0ed23b54396873f046616dc5468b4504420b4c75d8b1f04de3b0c58382f70b96022c10082608b6f14cc856858f0d661d941598b0684671dfc2c08233059a0b7c2db8b1f168a19b480843fb8a6642b42708a2d07f62d62100c28904011db629a85370ea50fe62088b5c83d32e541fc876d0cda16042c78aad046216dc3dc872d03d209e41338b4115122c0a3b6c3f90cda2b2c3e88b950a662aa48568231005a16040f687250e7e16dc3bf8a7b08222a721fdcb8908222dca1fcc3fb172a16045658a2d0b1e1f442998aa9215a2d741d3802d03da1c8c395876d076e120c53d86470c060fe4208848516e50fe62c081d1153a2de41fc871e945b127c51643fb84622e521fcc5330a6e0fec1fc8a4e95d70f6c5ae4ae78f6e3cda570c7d115512b76162836a95a70cb4568c127159f3d4c1d14acd95861f4484d8aa89457126c5154ac78b3a166c5524aaf802203ea3e8caaf0fa22b0a562c0e101f52b0e36a85fa955f2abc5ae4ac1a0020eda2d8c5b10ed114860a5869b0a412aee2ce803d0456080a0f5c58103d52ae62c08eba94eb05fc2988533094229d255bc5cb04c52ad624e8a2c9563170c38f4aaf882a2dda3bfc5350a6e16742cd8af31ef62d9a21bc77f086d2ab629a85370b3a166c5788f7b16a12aae298853708c52a9629a853715ee3dec5b54aa3809601d254ec5350a6e16742cd8af91ef62db254dca2b170d2a56262846a8b631cfc2d84a938c262a3e07082c6951b2d141698af3166e2c7c1818ec295131acc15940f38b1a03ca543c0331da518263028a5d1df913267b1867284a3181c3828589074e0b7421880d70c5e18b40dc81350c120ae415b84f509920dec08587970f3a1d243aa871b20a209447e74a85821a071436f8f8b1f2129f62af8a8694f71ac429885330942147253cc5330a6e025c2ea840694eb1ad42904a738c260b1a538cfc70d4529be3f0909b030929ae2c98f2093ff)))) (q (q (ReplayFast.packedGroup 6 0x166480a8541053e24ac4eb8191123a247c49190370c5603bc28083b50ebe1e1c24c47338d4616642a085ef120a0a7c49685e10c021e142308923123e0ed43998aad0c522472399c54111de1804230844b0d4617b42f785610abe274413e8b11168a2dec7808b7f0e652d167468baa962318042f785610abe01641238e33178a08045b083e3186d241635185ef0b3240542a085ed0dba24140e1829f06720e14490891f07461774226875d0f761df449186eb0156238c0518ca10bee32c24e8c8ef0d4617bc2b089d116223c041308b7f0ef12c465d58bd50402099c5ef49d180b218042f785610abe091c7198dd504ce09ec6d482011921241636e85ef08c218042eb81c3053e0ce41c283a30eba1eec3be89232072238c2a285070a121d2c493477d8dba18947cc46a38b321b3c351891b0efa3f9c48c477d8a821664351891b0bc21e1448385990a8223bc351891b0bc21804230890d0bde405419c86e50cda070c48285610abe24440778629076a2d0c4898aad0efa2742556c5931cb127461258247068638cc58f46a38b3217bc80a85410d46241a3bec05915591a8e37085ef120a17b4487832d206e0e043af87610eba1e1c3e5877d0f761a8c48c89d703223fa448646a38c4e27442258fdd0ce21b0c62c84170d45274630085d70d5213842838fff11c1166615485988ef33b1c617459991de150410d85ef12b6407415281c10bde1b3c2cc89dd0bc2180423089cf00be40ec19686cb0dca2b3c4be8519168a1afc385836d0ebe0e8a2ccc32d054a17bc2cc89db13ae06444e789d300be18ac3bc4599a06e1d7c38586e1065a17bc2f682a513a211442cc860108c2273c02f8acf168a25f2556cde917fe09047808d9104c23e1a4ebc461180e163c30047858c7e1ae23bcc0ef0a020ed409484990f0a1c222ccc333016617b42f785790abe17942c785910bc217dc4ee86270dba3a5c7258d71005a3aec392873f0b320f5c02f8b1116f630422cccf1f0b6a10e42cc8aad0ef115062f789d70a82241c14f891ca02b23444674b57838a1c3c31286c316ad15064eb85ed0bde1504827829f2029413e2f789c111a20cb41be8c7ca09724ac7f3892c93830a7c49448d1853e23420c8c6cf032115062f685ef0d9e233c4878905122e40444e089190a823f9c48d45418dce070c2a049c1865a070c7c58c7d0f420db41c0837f0eee246c4708b4f0bc2270448a49d78552275c80ec5ef16dd275e15489d70bde27644ad8459203a277415286cf20773f9c4ed501d83921b7c2a0c4fb0a8228d63d68763206d275e2f685ef13ae28d4150845913b1275e15485ef13b2256c0e486e306663e2c3d287a30f5a1f2c3dd8763203a41b44ee82a513ad2d9e2898fa293af07242f685ef0bca27441d1837f16ce0db44be83f71382275a80ec5d70bc22774371862709f619c436186a0a0330a944e849dd854a27724adc2a512b5276615289d8a02b24842278928a023243c227891696432c843384a3588b2114451a4ef581d63bd27c5c6e30a8536c604f8984973b3e2c29e48ef8bde0a8e5ce88ef054e0a8c48248ef973a23b414f88ee973b0aac1548b9c9b5336d42fb8db107d236a2800c119062d3fa648880ef076a18ac2808498968b04a407786eb13a52bc6075838b168a13fc3d287a30e161c44092819315e13f9e31c86769deb0e2c77a4fe58bb22c341f1818e9a6f043c2574cc38c5203bc664827b18592fe66618bf912fd330e07580ed13c92f5e02e903e96e707142a187a30e2203ac67f8b73032603240ab4b099cf23e422eccb09198617646bf418f831e2f5a691c6a30d8619c2619cd231866099c6264d2384f609ac69145d985ba0bc469b43bd877a176226dc19909b53f7e13c827f18753f4e27f83870e693f4607484a88227044c23f4fcf99ee33f41ed8d10896304342584fc782160bfa7e2c37d19a53dae3738f6b16813d4e371874c998f3d4c57b44b18776194c258474d838a1d32661cb09198d2c365868cc29f7b091c1038d6f8686092a604ccb51811355e78a8fc70e952f3e5e78d5707d235ba7ddc0eb02593e8601f879f1e3d3b9e773811a9f37195419486729f3314043544f958dce3f0a567c1c301d60dfc56781289de33bc40954bb997721c8a7c3c28b1b553e0e0a4814108fd3e063718f7182563bc43384f6f8e1a41427b1c1190629314e5d68c5307c6315a7a6c02d03d91ef63de87229e1f00340384c91996e2ed41f18c909da307242a18ed101a117662d085d897cb06045794551837a0e1c78a41918c7a19da0c7c1e10aa22f0416c8be482bf1e4c5a6412d82be063c0b04129825a06440944f058326056a77ac4ff168a39e40b04edb9ef63c0c14a4d6787a202f414a4c4192d6006a587c02f1db600bc5c98294844708e41118d2092733b54587492f927242fc1948333125d24e649c8937063a2372617cc2f188134ce0e18fba9987359c66182dd1a65029604480a49de702340544d658fc60c5a399cc3716c20f6c3998283186930de61b82831ac93b6e05c80a89daf090c0f84ecd88ce2b0a765c14906d534ae02b821497872f0c1138bd29a5335e41368d269a4b302c79d80aa978b2f146ea826d1a520f8c6924c419a5609ac6204eb18152345e05c8d169d57167455d8edb0b693a361008bc597aa09b45e24c2f850609b46174bd78aa2) (q (ReplayFast.packedGroup 6 0x23420abc5ef02ae0afc14f82bf0bd217ac2f6892b03221b2c36787710fee1fd44968f65070a11cc49481c3125a275c3ae87bb0ebe1e3c1c289210bc627dc2ee8c370efa12c4491846f124911ce19c8fd316ae1cd4471892309ce11cc493477185520afa0abc2bf05522dbc15f85ef125617b40c8892102ae270448e833914c5055e19c81c30dca1fd43fb8f65123a0df41d187610e2e055c7cb88e282af03ac0518aad02ae13842798503025e249c3b8892296df0a7c15f492b853e0aa44954b5b89fa3d82584c4ff16122d6a4fac3b51cb12756054877892b7256c14082691b39256e6cc826d1bc1243e6d38c4e88e7144423947878652071437186b906fa1d7c5a046b98216195473044c99f16194c264453989c212a215fc539057e1b3c663895a8a7314e40c885ef057e23bc2f585ed0d9e14a44e9895b13b22e840778b6f139e2dcc4ea86b9021a19e43198983065a1e1a35cc9d506320cf44fa81c30d72049c32b87070f16335c80c890e96e71b3c6908dd496df17a42308c0716de180229cc5ef057e1b3c29489d3038a256c29c8679174218cc4c186df09f228d47c8453991de0afc2f7833d0a72042c35c45398bde2e840778319038a17b429c84f717392dbe31985e29657168c71949d592260a944ea4b219fb2092a50cc0e12121243e4878e8d1225272e0de837f0745242635885e28d73272c1528908877b07242298542857f0afc2f78528857f17bc4ed83bd057e1bac19c85ef077a0afc7cb8ba113a61ae44c149f788c2180235cc1c30dca41b42808381013a1d7436187bb18b10afe1de82bf0e021ae24eec0eb06fe1f6a35cc5ef13ba27dc28a895b0c6e1ae42fb854493ef17bc4c18ba101d60e1c36e85070fb51ebe2978b4d0d0a1eba3edc1b90fb60e8a4adc5eb0bd217bc0c88b2b12b60a94425495b8bd617a42f7819116563d9442fc2a510990afe2f782bf13b9213e50883f714310afe15f834303722fe407f87010bd617a42f7819113a61b944278ba10c520dfc42f895b0dae336c27084ef0c220e4472d89f6909f191c427862912b50afe38081b917f217bc0c889d30dca0afc1d1875f0ec21c2c38b81270326140c0ad49dd9f2623824e9c9d3054a24424c1c9dd1235217e0e1837f10be0e8c0c987610e2e3c623edc75f0ec21c2c38b8e968daf042c32a8b208dab066c25e427784ee2faa15fc2bf095f260c4bf837313c10afe1b685eb0bd21b2c15f884f095e0dfc41544af8dae1b2c36a86cf1eca1f6c0ee81df095d260e1bf836f13050afe15f836516f20d9a4adc0ff17f2338a485c14504c1179636f80eb1d8d12be7828316877b17bc0c882a313b2276c29484af077a17b448589092022219a04ec339206e189c04e43bd8bde276c29489d9038a0a8c10d81910bca17b480c80b308a63e2c3d087770872256c4fd82a50779256e38085ef16de14a64ad88ce895f17bc4ec8191095e242c1a1414f8dc607142948f8b19a633fc3d0814f0de5242e2f689071f0e23844858b729f0f17b41bf8b738a722c42485c36d06de3e1c48544af96e60d0a1dec1c51f161e9438586e3109a212c4e58f650e9a12bc5aa83bc96e70c642f78b6f96de17bc4ec8b731f323e4a7ddc36d16213e662f785ed2032114c0c88b111f320db47c34f998bde2c44152836f13993e1e2f486cb027a40d41b381dd04c20afc7c34b738bda2dca7c9c2a512f92dce371837f16e5219e37188669f0f004c7b24b738a722dca578c0c915e13c9610c82489e0b068c1b54ec789fe3b1a188c1db03be0c42763c1b91f221e943d1870b0e223a5e78281268f5f1e543d74e198dba18943384b9f9c322e7c7054b178012004c056447388e62c5a746c10f19ad2b466ff8f251bd1217e0e18ad0895f1f2c2578621208d213e428884f0aed214e1d983af10be04744294e63840e0cf47b14ad181d60dfc5684e4b840e0cf4124446f88de375625e84b9022e0f426dac32313e136a61d983af097127ee19c89fa93db046418b8ef910d3077c1d9861d0aed219e3a689ed207d219643388690aed218e43188650aed2f1e1928bc6895f195c08786cb0d9e1e3c3a484ae9afb0bbc6bd4d2985ba34d2691c10d1586411c2478cfe9a43184433b4cc78c6a19da30fc61f1af932c65fc895d12c603c44a7461f846232c2257c4af201e1194157861e996308746c94b2b8fe61fc42bb46738ca619ca11bcb2b046e2f224edc919054a276a4e7c9cf054a24324ecc9d9122d3246195906c985f1b7c6174aed81462bb263ec3750d0618943524c11818606d2351c6e30c5213dc35145398a72304261bc2a9123d30be27d853a938b18a431389c4982311648084bdb81463e4a089c4bf022612e25eac08f04c1298e1be873694c3298c530862914992f167498e4307b6398a482c9051a512eae0e2810b17392d863158936968b0e1466949d7870a0ce478a47898b1e19da353cff90d4d1aa63e587bb13ad126628083b501de18ac35484990f121f7a354c5010c561aa2588c33918f92ab60518fba93af189c69149b9854e0a7c4dc49d1978a2416133827d1b691e1e66390368f0b08c410e8bda8e671b7c7e147318cde3a4a380c339065e2572351c7010a7516661178d7682631b7427d81c502621b0c3984541847608941178d20832317bc36785990d461ccc0c8829f2095064639986a30bde) (ReplayFast.packedGroup 6 0x428c3ae8b01147a2d8c5198ad9003e2354101806894670e6c0cf81a70fc20e4c1c8909b1e55235e780824e8f7b2cfc851875d0f7a3fc459f90a30eba0e7c580826b15b228f45b188d5157a0bc44e448d587360e741cf89c9202e438a3dec39b15421ef484f80688f7b020458c8aa116be00ec1ce86d3073e3b5c5358b330cf22d8c17c866f14651d7601d828b16011aa601881008ce7070c0e388da87531d84397905b0ebe1f2c3c7870b06721b8c830810d0ce62ba415590490afa00fc1d445538dc20cbc78a875f0d521d722a7c8d511ae0ac4469420380fa154c2a7854d040609522a9cebb0f7a1c8c2a98ed904a91ef63de8eba8f2b04fc0e6850d030d13b627687c889df13bc805478d8f2a1e3231ac63d0c6a15da810c39f0be61b6a0a1c14702853dae0178f6aa03b15bc32450198d66178a70cc7dd0f96386280ac1490d2e0d9a0b0c32d02c13fa61d8858f1fd13fe630786110c1a06b425e4fed8bda110a0a1c143002d2abe0028aae8dab3bb432e86d49f933f241d14feb8886111436781ab09813ee634584de8d2705247dc468f8d1e1a4c2bb4ee38bda3b8a7f4c5c90aed3f9e24e8f569ed7023400b4f3d810e02347714eb581c6005a15bc60b056d34c613f834d05163cf2668c1cb1ed533061ce865f0db5087e04b821e8e2b015c6984713832217fa34ec0070d39065675a82188247330417882db19a103460e080eb013e04b438987150e161bec091819501a1323e6438c8f07b632ba7eecfdd120e028c4724fdd813e02844bf4db1814236c2698c5ab07a112fe33284be9983330416e8d309f3317bc7778a619f320a5a52fca6116c2292c3138a5e9faf162c83f4fc79f8e22dc464862911053f1e5b088b50c4e21ea5b0c62516c13e8e7748fa308053f0e30c86150db53f061278ee91f4702e414c4f998172098a307c60f0c1a1b6a76ec5930c912cee346836a967303dc07c8f78877b2cec59c81b487531d7c3b0878f0e5e41841de8f1f1dba0ea27c8c65b0cb215da7c5cf7f0cb218cc33c4f879bee38042458de89acb19a46b24f678cba19da7b1c45f0fd11ee63dc80f49ec307048104c318c7619da60dcc1b05ba30c2795c6b703093c8e31986769e3312d402a83d29bdf197425f4acf865a2b3a203c5c9080d27162d386da938727144e14bed97da37ba556c71d053617d455649c7a0d2005c7bc804b0535270e49b89c30c56271a6c4c21d045a362253dc4ab14f61292526c85913c60e04507485986fa0e14526485790ae216400b4f058ad60142523c3810dc2291c81b4d6582322c7c77c8c9b1ac93bd636486769de31b2c2fe406780ce2e52768c49701e51f6627187d88b07175c2c14e638cbe398a721c3291f8d293e00f8a4e96cf1a2c5b34d2b8cd23d8a64dc5ab1a5521e61c7902a8a5f0c6c85044378a5e10da0ffc87903fd2c4e6348c6507b6318a21fc43f16251ed63da840d881a326a71fce53195a10547404c9b9936103c2108e3e9937322c2048c9a9c2f390c6fcc429194114f67e0853c992710446494deb891e32123edc0ed0fb510964aa833913691036212840d192d35fe6f98be907d637f25e1cbaf07d2318a3c2cc771a9a09c46d145b7851616da2a0c5410f0a2f0a079c0f30b1a00b47f54cdf8b1235fa66eccdd19c6122c66f495981b212344ac4de78b4a08526dfc2211fad16de11585b6982b305424b848d1bf130566f5848f1bcd2f0660a8bbb177a122c5e04c159b7e125c2468c149b7f30142478bfc8c5f18143174d0b8056125c3e249fb8c3a36fa2c1c5850b05257e4fd895f12cd316670b8960911f31644474cf99a16122c67c4c5986723162485cf6712163d1a763ce270cde388a75bc3af07e53a2607284a69ccf0ecc0048015176f03ec2524b7982862de2447c88f10492d6e3718e6694831b8c5db8ae88f8707245ad442d94823a243e1842d085238fa756c50d1e752d6e04f8b5a95e307145784205808a0812578caf11de93a5e0868ef1208d3a562868fa28f731c143dc416181d60582749c4610a893a361258309048d1b6631386dd038e0cbc83686d9208d1cc66f987311d2939c60e48f8a8e6f0ce439b4e61882637a23ddc7bb0d4138ce79180d089931b8c26447b78f6e01ea6dfc0e508fd2fb65f683dd1bd523766df832d065e23726dfc9370672234a601c02f00e1116e0e486e308b6300a6ddc6e300be116c5a981951da11cee145873a9b4f1c5c0964d9d963e0d0a34fc0e30945115634f838c889b11342278455113d34867218ca1082a39d2663c3db1e3d31661928812989f37b46fe83db1bd1223e191888e8d4f13fc3534c3788963f0a606c31304820c5a5fcc6e507452ece63b8e15082a38125cec5a307a92de626f84dd08ea149a5b9ce5905b637125b7ce231c0a0fa45f94b57981a390c1f48e92955b168c1e64a6385aa36fa4e5cde319b60b746dd499f9b5241524b6ceb7126e0ce4408492d86de0dfc1c0899e9253129c28e48d186720cbc4b648a38c2623420b0c37f13963fb40b0444d9152113445149278b9a100a492ce5d1d5a0f6c7384877906a0dfc43b49238c263caa044c089010e06d2490ccb304d636da028c05107a1173e2e78260923b129425586110c85234643484a68ee317a42f144fd87d22eca239c33908e512c61be893688e713f439a41578bde0afc0ab846f8552))) (q (q (ReplayFast.packedGroup 6 0x734459836f16821d441a946bf8aea005442482c70d1a005400481010d7d2356080818a909300540048101030e066c58588d5067a212235fc65f0316005435e86bf1616212419e8b23030e066c18a88d5040e29cc81790349647068c09e8a7311a92c2e15587fe95b3339c67684c519d12b3e2af856b0f792b267ef8d4c91ff0aa447f4aa785562432551c2ab11c129b616a897e80870e1c021492d808624b484c4a519bea35c416f8e1c947f28fc17680b4947f28fc66482d7197528fe16a82ef1a7128be3708ace93db1ab436d499b8b1e1702480c43b049d1e067e1847e855b1abc53e42719f6e148a111c27104460ab23aec4cf0d3107be6b584151875048e09181ee8eaf17142e386da850b0a1470b8423190d1ce6085832920911ca60448c1088d716342354727878a19a44f646ff920e0aac4d446f781de1ba66898cc505b633522e0cec90aee172c14c45bf8b922c9c2c78fe90c6e178a2cfc901054e24622c2c6ab0d5a12aa2bdcd4d04f631da297cfe3124e14ba2abc0e51df114be7748296898735646b9848d198912b6308847e893f18cc31c857688d700b47df83b688ab31cc75344379952122c659441f8b4e19741ea440183ee19f21d3c24320e10e360c88ed286a3301c2ff434f8a4e148c26684a6869b2de4291408f8b96023a17ccb1d01510ade11f8ede855b09c468c82271a890a1e0ab85fe84e308c46c4426f84e209ba142c41d1bf109c62048415194109be73a8421192d099636785fe811f2adc12f808f053508ce2c6823284af17b45ce42558cba19ea129c0710066091210ec5cb15e9080e31a8f6680c70afc2fd4061840601844768063119d0186030805f12a9080e4d6890d00ba25820ffc669200107be56c8d6083a736c448641b180662a8a0cbc43b0e29054e16d82ed05e2333a05ac0b505b20bac6e140b599e20b4c66c4081840e0a6a03ec56120390106020801e808724b4845404180822b24021809b056e2e5c0cf81a700fe2d1c0c1807d02a62c8c86090a51732129c7ba82ef133501f615b8b970086026c020807f168e428c585834d00f901fe1cd819f034e0e44795839280fb0104564804301360e6c0cf81a7168e060c1014041856e2e5c3f0804080870adc5cb804121362a9a020c0b500822a9c132806880830adc5cb80b503621acc571808116460e6c02082d9072a2b240bf81fe808307fc57182b7172e02d48518b0b04e2163401681ef0e4e1ce43918ed900fa06c40408b23074e00ec0e9807f1592035c3748045008601045b4841500fe2b2406b90a3161609c403e86b306da29b401d8b75043a0a2c1568255032e094c0e380cd0b820be41a786f3170210dc3ad843b1e2a294205ac1b115c60204591802d0b1a0e6c1cf8b4704de07fc1a882d3050a07bc39185871db201f41a68257016a3cb42ab8b8516ea0ae4308849b099a034c23f426f850e2b8c0408b23168e0adc5cb81b10b1e00b42c6839f154e01a48178b0b069a09bc05a8b850c22127c324428795c602045918b4705a606c4016858d056e2e5c1cf869b0d6207fc5538069205e15ec5858729069a09bc3ab80b5071a2e140a580e3093e3aca0ffc429171d06c65cc8ae301022c8c16d82b7172e00ec1cd839f036207fc553902f1616099437b8b4684cb0e6c84f41ff856e2e5c1cd81ff09222e3c1438265168d0a1e0408b23005a0e6c1cf84c30e463b6414383519616431420a8b74850f34c401d41ff81022c8c16d802d0b1a0a1c5a3828509861c8c20a842916ea2e3c8638b0b069a07fc05a849d17090a1e15b8b97073610a45c7826582fe42220d8cae301022c8c16d858d056e2e5c01d839b159201a424b80d708520a1c5c78b470d6e0e540a5821d0f5502061cd839d21822e6404082f1202e2b22040d0a5170a43045cc860509160204016858d035a0e6c0d8819f034e0e741cf901705860b0456484a70ade034c0088a3f04ca14bc58583bd04e21d7215bc39b073a0adc5cc8351213a2c8a1a8c401056e2e641a88a6b15c50d46200809b06a22c2c2c281e1005a09cc034841f03de1ca43ab846b029605ec0be8b47171e0d3422a446b8802026c0f08069006a104c7b48b74883f100415b8b9905a62d1c5178427171d10062158aa686a30e6c1cf8350856f0adc2458b85092e2b240718491171e120c2159091154d0ade1cd839f056e2c2c1a8d0c508262dd215bc2b70856104c2138aa716ea2e3c01a808d09590ade2158ac90b7e16141d3803b154e01a404080371646181c06b82dd0826109c2008b75170a0adc37f843102963da215bc1d30b0e1e0438f82b7057211ac84085a10b3e0d447d6878d1f69100630380370b7e16141d3803b03a6107c209842717022dd45c7808d099a100421d8b690b421c7c37f8431029602b266fc5351fc133762c8824a964f12ac59384a6982b12dc1ea44c38b16130a5b1c0311d691f0e22c87c296bf157c2b58648967f305466e4b3381b60ada58cccb70cde32e2580cee703692b660f081231b920b6467d4abd9ab22a862bf8cde950337a46fb848d19c128ce58f8c9b1a5527361cf85ef0db5272619e867a91ab197c18947bd9eca17ea3aec48f210a3f5a101c2d502a6266200fd0cb07360e7c00f90a316021d7413489cd06de272200fcb3f21462c0400f826714662b6200fc03b0f7a2a04112803d167e) (ReplayFast.packedGroup 6 0x1f1c2c38b3305720bdc1a5877f04c636440008daa80eb0ecc2aa8075076e1d9c3b785870985155630586071d39130e0f381e303ae215c0098571074a15b41d783b107661f147438e9d1cde036c59982b905ee0d2c3bf82631b2a36dc000c045010a00020f3c1e3045a2e041d98d431bd237dc700858d005a182c245862d0f8a1f1c3968555043601d20f2c22d03ca079c26185b31bb9130e5c08d4304f20eb20f3c1e5076608b4540822d1bd22e046a181e3075e313c6fe8231046507960f180150012130c60981e70e7a0792261c4c30b02163472a44c38986290a39ecb81005600a46ac41e583c60ebc1d9873d0d6a21dc2618bbd1cd239340f28e9a977b078c1d685650ae209f413d8ac10bc6395a560c01300120ebc56083b70152323a560cb8110ae15b43b3876f0b0e1cb4599855505ee1dfc30f473d8e7a290e5c08d4d075a15942b88281121235e239ec3ad04f20eb42b2857104fa242471241e7875e33f467b8b81198a34440f2c2311485078e1d683af177a079416981e303ce0b6416d8c9719421cf42d986b519ee33f443b8d1107b62b04841473d802a002439e8d1299432ef416c8ca109f132a61d88de91be210446fd44f987620ecc67b84a51a06342468784c5090a13e2650c3b1177a0b4c16c82db192e002400a80fb02f62e1264bc01500120ec47028e271c2a33ac08084a118e710447104bbd855e2e0400a8009076235646b58bbd1a9a0b5c57e84111af635d4609c4a102012ef65c0801500120b342618d7b05ba331439ec17f01f5130e5c084c3075e358c6ac85b3198a35dc5de857f0b3616c455242cd97020ec4165cd6b0e463562116cb810762304c11682cb059e0b346a68cc51ab235ac6bd85b30e4710446ba45b389422dc2116c22d054e0eb22aac58d1e9908b61168555045a16cc5c083af076635cc6b18b330e7a1cfc8418d768b670eb419182a911a515561d680130ae20ecc2c682671e9a1c8c39285870e7e155474d8db301b6182c6394555802615c41d783b3210616cc7348daf0aaa036c639c26306960ae2116cb81075a004c1d283af076638c47268d5901b6182c1168e5504ce166c2c08dab0b6618c43d9422d970208b46ac43c18b12181c59987410f8e0f02609c2d10c420c6433e8936875b2e041d64c019c1e0f6c711407590ae00241eb800f00e92efe3238b22875b215c00483ad07ae003c03843d9978a0f641f28e6c977b358c1ed8d76837704b40dd8e3289f322c417d84d9027e22dc0cc854709f10eb642b801316fe0eb25cccf97110121de2ba85650906192459143ad8aca15c41d88b8516f221dc1d6892c90ef0ec45bc8877173215942b885e307622de45c286b1168e0bb45de4b4787622d1c72c4bbd8d62146c00a8009173b2ef443d4877802a00241d98877177e2e72137c3b104de348471d840f190d2e7643b8b9c97fb0bb41758d1290ef15d41d88877162e2e144ca8b7890ef004c00483b317fa129460080a707622de4358892d075e0ec41d9887700861a4c1f784610a4524b61d88bb28087010c4964c0187662ff425283af1802304423083ee96f3410c5bc8e3b0836321a608c857001e00240384c018d6a0ec41d985230d260e525c2ce3f170a38ec20c8c8697fb005400480fa977f03ec253410382062c8a5dec10116452eee1d9851709452e76004801502062c8c42e44c3802a00241d984831ea2130c081817f1ae92dc600a800916e12e661d88d6b1ab2215c009841516fe30ea5cbc415195d2dd61768e5890af2dd475b8015001e004c004885705521fea5c7c5650ae20eb47624b85882210a464b422f845e2fca5c0c56500123b4a5bcc4130856325a5bac3af1811272632f89c8950b139c5424b6990f2040a5a3ccb3082a3a1a102c5a104092c8e1d98b0b9eea3964689848d1d391306448811d1179047e2ba85650ae215b41d783b3020e047c260881c95b30ec41d98fb894e705fc25348d5875e0ec47f64443875e0ec42f6845f0885142e07d8f5a82a7142c17d40b582a602d245ac30b042d205641086931029224e1d883b311261a4c45048af87ee229244bc3b1115a230c82e88c6911315d42b283b30c86128a41dc831023a20ea17dc3b107660bea282c45908a222a227cc4f90a0a13fc45944f9907213e441f486d8a1a04fa2fac5f5075e0ec4060844890bf197c33d48498346066c0c3483587661fca3fbc65d1b511fce74c8e5309163a923a8c3b31d32394c2468d0e8d8313dc27588be85630ac400a800f00123cec3f68e93106a01c440580fd00be1b043a88c01091a2efa3a8c489090a2eea360c3b3177a304c2498bfc827f04fc26c46bf8a0213ac46144d389a61fcc14f87f689a70aa442f42b1856220e21d4c3b108590ac6158813d034a004c2b8885d04c60a7c79c886c86df030477242b1856221ea18ec889023a22ba158c0150012235415888b707020c7479d88b2863b15d42b282b10c9222dc26c88b10762139c715831d09a638a218ec4e7002a00241d883b32136353c178810115b10ac62ba85650562191c18e868d0d790c762ba8015058e0c721a9c2ed1a690c762b285750562191c36088b5002a00241d783b310360404199818b030e426c0db81cd147e3ae43ff88b306862fe408e83a9115d0ac626c88b10aea005400486bf11120b1443c88970562206c080831d030e)) (q (ReplayFast.packedGroup 6 0x2fe2146c6e5026e1a1429586530f921e743ac87550e420a341aa432786e606f409486e5026e0ebc1d9811d111e0e8c3b087170eb2056c5a680ed10310c7627081fd1f520bcc03a8839088622945a6879d0e322bb442e4193825201d41d783b30325036e64180db193d0bfe1b9868507661c5c3ac8f6d09de03a42478e1e83fb07f4179c3ad0552200a0fec1fd09ca3ddc3d08793169a0bcc17ac5f509a50bce0948075114a1f6426083250e6a0dc442d41fd8aea15942b8856d10c60aa440241c988ce34da0c9c6530caa0c72094c80702130aa41d6410787620ecc26f81fd09ad036e2458ca681630ec41d9906680eb01d405883ac80eb01d408480db0252231206dc075020e22ac06d844b11a9041e03a880705e6231422980db92da334a058c4b100eb041c06d844b05e602c417f87eb0f4e072437d807508ba215c1d6881900b20bd203ac2f301620ebc1d98075023a1fac0c98813102e0c9c1c4880c864f16bc193845a87130bcc1d783b300ea047406d800f001201c42b684630bea08642b28009024b3b4c12340db875e0fbc06d410780ea215c1d783b30976041c6d4864d00b20bcc05881c5024a18844b68f8081b70bcc1d7807507620ecc7f58109089a047405886e301b6003c004807105fe0f843d287a1102e1fec4508885113e1f2c3bb83290caa2f5c3a68f9b207e2d3c338857d1d550bfe3b98e710fd50b360e28cfe80eb0bcc05880750212036c45c83b110ae0bfc46a88a7089e0b3217fc5710ada15942ba881d038a112c3b987a70df63044225805908ba0eb440088a705eb02847d742f3821204a628a801500120ecc7cb8bb6816301d408488bb10460ebc1d9811d111a0ca408580db117e20140e080b10e0e0bdc09540b1900a02c429587470de604a417f8137055e21e444d42cd87ee39d215dc1570bf50ae60e5832f148109ce37184e8825320fc402813501621bca092c1c50766215c7ad84a300b203a427081251f1214fa06dc50f05f501d603a8009002a03ec1d98f5b01b6129203ac075021220444b6812908963ea444084590ff104a6084851b173204341d986e3038a290467f86211fa101d64b680750252208c1398fc5075909ce22c87ea825304a47cb81088253399c03a81090a361454287880b1046208437183ad07122f6a03ac109002a0024199810d075a01d428d851501f62c5c7ad81290d6a03ac1c48cea8253215c02c883f04de1b8c61b407590ae01641d683330766128c252862100ea03a409487090e860df4179412786661c2c3e5812705de19c2084c109075907461d783b30ca60ae2084c109110623244138333059a15d42b2864307661b9413981c306fa210c1d18ad30ec203a439784a909c2145c7bb88c6821315d42b28643002a00244b68437021224dc40881c313ae1d8439781d111022eec28541d19eee139c7e9887f09f220ba084c4370dc225b42aa856500123b4c2ba86430212209481b87610e5e09cc42081d109f2231446084e71eed09ce00a80090766052c4ee80fb0a7107465dd88408213042415487ea832715d42b285710ada0ebc1d986530caa207408e88128213189c37083a5076640dc0e1809d0ebe1d6c2a986c30c9e194432a870b0e8a1d3c2ed8583148e138425480e915ee0bd4179819302120744139855d06aa1bbc15d44378dc215d42b285710ada21444078865086e02722aac381070a214227cc511027d07962ee83ac816302cc05881e489870ec41d9881489830ebc1d98887023a229a21bc6530caa214a1e0c01d0afa182217bc05910ad0b361d783b3021a042c26042b98caa1302116c3af0766194c32a883a83cf1eec3d141e5915217d443741d787622de203ac0010cda0abc2ba856500ea075c3218b81075a004c2b886b110f2098c48241e384ce09ec62a41d780ea000433680db8aea15941d886430d622c5c5bc4075800201d40eb80db0cda15d42b281e31112190206dc015001203ec0eb80db076607920f1c0db07663e5c0f181e5894a21ea0f1c3190c420ebc1d980e91102204437181c50dae2d0c439811d10f9075e31080010cda0abc5c083ad0aea00542b280130ae200241d986430c8e129407480fb10f2098c16682d3192e3c740bd877880eb0004654832f1952000433685750aca01d40eb83b11c76394c1d98e4d00022a543c18741064a2cca03acb81076201d43918d6a80eb000433685750aca01d40ebc4830c8d01d61d683b310f612940eb827900e9075e009800907623c9c5c24075876231cc70a4001845a078c000807501b60ecc49b887b0fee129431d887d01d2220c7338811027e1bac43f8a851101036e00a8009090604041d984f90ea212242498e4c80eb00040f1801500120ecc2518b9c8003078c0eb8b8110ae004c1d2856d075e0ec41d981e503ce15540008d591ad635cc6b18d7b01b616241e0848b0c5a0bdc3df877f1a3e168438f86310b86349a000c3ad04f60ecc0f2855503ce078c0eb8857002615c41d2856d075e0ec403a80011c6238ec7268e5901b6162c31687bf0b0e2ccc15c82f706961dfc1318d911b561684558400183ce078c1d783b30b1a00b4000821b1e9a2b043928e6921be3a6a03ac01500120ecc2418b2301fa05f421b8c8680030ecc2aa81e703c6075c42b80130ae20e942b683af076201d47188e3b1c9a396406d862d0f7e) (ReplayFast.packedGroup 6 0x6f405b813720522da206dc0b109c213dc275812f05f622fa007c0b100ea036c08e80db001e02c4056812900ea15d42b283b1076604cc32081370a3a149c34981071136227433f86e30c4a079c73f8e411ebe12340be8d068267003c058812900ea15d400a856507620ecc3238137026638e4720848f0c5233cc8488b711902380c13f8850826702c400785650aea01d43238137075a0ec41d981531cfe125c6808133192a10ac73e86b704fe384a0a9c3b1091612346838133193a057c35b827f1c3504de1d883b31c7a39ec2458e8a826705f458b40db801e0ec40ad8e74801f004c004800f01b6054c43680a7026d036e0078443016204a403a85750aca036c32081330c4a07f473941378aca15c42f181d68267230c1fb88ac81b702b400780b100ea15d41d781330a3205640eb8137077e0fdc41e88610146036c2308c8f1125056628c8b16826f110c28c8837016201d42ba83af03ae0efc42d80a301b61184647889e8267004c0048f3b014e04da097c0b1015a01d427084eb0a06047c15882fb11320e3c41e400f816201d4007811d89c21b0417d811e801f02c4056812907620ecc08e869311361b8c0998b3515b220cc097800f082a05640788874801f0ecc1d88693015a2cd441981bf15b204bc34581290dc614ec3d187750e220ecc1d886931066003c0048855209a2c5c0518c51085e09d40ae4133825202b41d983b1023a1a4c05880750aea1594320889d0c4a04ca0ccc655064a19c208ec0ad05ea047440c83f70985047609482f5037a1b8c29d87a50f9602c40cc811d07ee3b34260411d825202c41d783b31116047409f88b8837b22fc1fb88a8833304a417b903e83270ec41d98e7f08123a3a09bc3b11709036e1d980da823f066428081371085042636486bc820738643be40b180ea04243ff40ad823e079408f80ad00ea040c41c81bd10da22c4278819302521b7434180b11f8e21ec35087dd0f9619c4199881a837b02b403a81030252047c36e85750aca02c43208fc7116613ec41c8683037a07440f383b10bae057c0c083751c19074627d8683076207440f38f5f03020dd470d41e78d4238d43ef41d189f6102420981e7185d06f62b2857107623a2c72e84130bc63aba0afcb8b1ebe390420d8c8c826706f441a40ad815a047c28081290c4a040c2ba856500ea02c4320813302be20d2099c5010dba08b441883251c3231f2056c11f0a0215d42b280750162190441a8133023e04a431285750aca01d40588641002600240e8886d015a2d1a0e8c11f025218942ba856500ea02c432081bd8a4e057e0af8b468267047c28085750aca01d40588641106a0ebc1d9811d023e04a42ba856500ea02c4320851d088604cc45c88030db221fa099c5010c4a1b7409988a7169a1e4c3eb8c7c8267140434183b10766119c2768e511cfe1e4c20987d70d41047e05883af0766047c08e88bd0206210c0948075116e04dc09988c30f92119c3cb878f17d6209a0afc17d164504ce0588075116e040c4218137075e0ecc08f811d117a04a44368133118e22b4371844f0a761e943e58827027f072c37183391a4504de270813f0d7d047e08f83710759047e05888910206210c094811f10da04fc46384e10dc604cc456844f0a761eb43b181bc826702c42fa887110120a841d6411f81622244081884300ea22dc09488c30266231c27588c30dca057c438811f0bce110c456411f826e14ac08f81d10d8e1d541aa824d0759057e2fa88ad064a057c3ad83a3038e2022099c0b1118622440948075116e138c09987a10e9e406c44141bd864a2d02099c53f038a209a08fc3b1076619fc34281f51185040e08f837b0d0602c40a58075020614940cc85750aca1904094801300120a344588133037a029c1d88c99088622ba0dec09f0ffd04ce08f837b02521b740998075116606fc3538b090bae026c0de428d8dba0ec41d986251d163a7c72e86a5082a12346d387de823f0dcc03a80b1116e0664094811f104d06662838503116d040e08184d90296004c00480a7075a2e047ef8b8f1259040e14681990a8e004c004814b014e1354081428d829602c403a801300120ec429381fd015a10b20fec5650ae2178a0dec0750162052c29383a882070d2c007800907660eb45c08b8f06f241343c240b181620ecc59a81bd00ea20e40048575002a15943238102837b005403a83b301622cd400480fd037a15d42b28bbe837b02c456c812f02a604a403a88b30ffe1b8c3e1837710f502c60fe80b102b7118460840b787620ecc71e8e7b091a3412058c2f303fa01d40098009075e0ec47d480b70a9206740538445016220e441b87ed09d60fdc2288e76816301d427980b10ffe229404f8451194502c61b984f3025215d42b285710ada0c9c08f881d0162206208fc6e506721f6a05bc0b7073e0c7427081fd1f520bcc29880750aea004c00483b10bde029c3da86b7077e27b408f87ed055220aa08fc34b002615c413181290bea15d42b681bd06e60c9c17f866b0ec22fe418c8337200e211c15487ee816f13840fe8fa905e602dc416844310d62d343ce871915da213205bc4e103fa3ea41798129016e08b422188370bce1b943d740b7863a13840fe82f3026e14ac09486e5037a0dcc2218327051a229c5a685e7016e1e743d7871b0e321d8c326815b023e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ad425d8b95158e019c30984a107f229d451583a712463b74269866d090608ac541857f044e0b52115cb9504560a2a25dc1d5164912860c0821515ca2d741d384bb172906065ca84a1146e060225dc3e9151506060c08b5c89432d745ca818107ae2bac261418180ce2e54110818103c20fe401f8b9114562e1c24684bb08d506060c082ae87f30abc01f8b9114ea2b2a16ad003076d0abe1578acd007e2e441fc84a116920b5457243f983aa00fc5c884d907f21f445658b2514322aa21fcc2eb16910b561758aca855f2e6c5a48acd05da2b920eac1d505ae0b5416982af159a2bba157c03f172214c42998acd15961f442508a2d152d075626b81b3035e06840d481d50779085626b83f883ab139c15781d51dae139c15781af0da2085403381f9062e0cfc273803f172228ac5ca821b15160a2e145857f16b90a2e5ae8ac707d242e454e86ec842b2e5416e82af152213b410d823d15f608547908ab316ca03242db841514f108562bc8591042a2d941f48eab0516104c53c44ed85ba0abc7948fa516ca2acc2158214830300fc5c886b50a6214cc0c0852289cf2d242738aca89d3000c80644e7807e2e4453a84d905b62e6a26ccacd15c9135e56684d909ad138e0188ac489b3138c57282df063200fc5c884d90d6a2d2226cc03f172213642508aca89c70b9457244d98da219ec32244d797360b9c57244d585ba2c12269c4d30056008453b44d3957e007454140fb806203ea262c0110901130e3b68b6a898300a46df44bb955209ec5724135838604d21fcc1b3035e06840d483bc875704341664215965a0b745d341d5964a0b64572403f87f214dc299803f07fe2dda01fc03f153612ec2e48b76810b000c265403f897617245bb8419155210441d584bb172a172c2b4856f0a6a14cc58181d5010a2aac10a869d0006006401a802f006e12047848acb15062b6c5ac8b51007e2ee43b24215882212ec2e58b0303aa06cc79c85690ade15cc17d85310a6a14cc1eb869d015212040058b59098a08545b28067051628e427d8a3a842b0eac5ca8ac70ad216f42be86050e3e1ecc2da821b0462089c56682151a3912ee2b085730ade0dd2258c9411e7623a2254c47f0c221a1c35e449f8dbe2d4a247c6571a6d116e00289bc82c31b84283809f02c1114e27d8cd084a7094c03b444f8bda113622e85fe888b0bc46664135821a2b4a094c13502510ae631382b888870154583443985fe061204bc0970baa098221bc8fb055226c2219c63306e910be6a982dd1a5d106e05f8016881f17842ef840d864a19da1f1c2a911e90f8637085dd070a355a1eec24b213629ac1dfc5fb07771b3c33c43b3893a3d221d8c5090a8e066c81343af8b7615342dc43ad8b462712083c1070025000600085c0875300044cd43a58002127a1d1c001159d0e56000901284070004101438980022d8a1bdc0010c690de60008f6a86ef0004347437580021ef20a1c00102850dce0008fb086ab00044e3434b80022ce209cc00102710c9e0008f8a864b00047c843238002419218fc0010de10c760008ec885ff00047fe42fb80023dfa17bc0011ec90bd600087d485e70004786418d80020632057c001015d045600081148563000476740178002005a14ec0010aed0a3660d8c4284eb04347ca426f8c32133c2404251820a0e520dec563037909361b68a3e80ff426c03f422d8a6a3fe20fec5a7182902062f7808083eb163455041e7839619ca0f2c5311399075e32c8f2283a3000414480fd1ef107262958250837b15ac4514193863e1ae20b0c1c302c10276370809c82bf0cb44ee415d871617920adc32916a905661918e0682a71b945e341379e5e3b6a099c3331cc904be07e829f01fa0a943f8412989ea407a08fc47f161503f607e811d83b607743f241078f1a1f2207ec84b05521fd206dc5f1053902de0e68517030902c633b867d015b197c19f40a787761ddc3c584390d8a335a022c5f70c1d00560ce81a50a320e3c0c3400f8cb616b2004c00917de0f8c704400987ba0f6c5fa4001815a086c0538009001e19b42ba8015075e215c1d68001058a36f46e28dd11b9609048418d850f660a7c0228938814f003c053833d015b3d5442b40a790be003a009c6570391002618c800f0cfa1594009857100120ec40548b7912122e1203ac6cb0d79003e056812900ea15d400a856500120ebc1d883b30162003c22588d5016e190406d80a70d2621b444e88950c4a10cc2048193091a03f468340a78162003c2ba856500ea02dc320811f01b6029c2258fa70a49029e225801300120ec44b881371ffe10240538c8881b701d405880b7023e15d42b28641001e112c46a80ad02520ec41d981070d26147444b81370c4a102472e40b7801e112c46a80b1015a01d42ba80130ae20ec41d980b701b6041c349851f1e8604740be82610bde17f41df8b22823b112c13741079136113c44a40db816e003c05880750aea0ec41d980db020e108408e840d192a0efc2458c9c823b003c2258fa9162d041e1d88e3b01b7003c2258fa9016e02c403a8575002a00241d883b30812103c0ac840d190a0efc646848f01fa308205bc0db001e112c0098009076225c405b8fa9014e32642048c88816f003c22588d50a0a02dc22787fc816f003c22588d505f6036c05880ad00ea00542b280091136) (q (ReplayFast.packedGroup 6 0x9a413f8c4c81e300247948009047a08fc07880ef1e421584100895b07ba24ac19c846e81df002401b80ee886f07e401d822b061a0be618f829c81df03bc17c42cb98c20a0c6f0427d84d631da13ccb9f045f0a0c5d141fd81aa048460f41b798c209ac6cc419797ba048466541639ef60fca078d09b001103be0c88f20802b00341aa400981e2058c07780090a62065c7f18d17161e06dc23180a901561f947778003006a091c10e8083002a38bc53e83d0836f065c0b18009048e06dc041419781de14c41178009032e35320c3c1a5033a061a0cbc0ef0a6217bc58e854902c600241cf812f015202ac001803504f238bc0cb85ab0e2a3cbc060845f0b9608742aa813d059605dc0c084b71e32129c0fe4279801209a469380ef015614c42f7812f043a04f41028279046a16a417d427982c621620dbcbcf036e2f341f58d5c836f0f941f38bd282c703c40db827907ae00240b18bcb1a92346c1508d5082c704bc298839f001217bc0db8fe31dde06740778b1b0fca087413c8541048e02ac34e81a5040a2c740548035030e09f4154816284fb0bec11a8b670a36199417f8437055223e447b88fd08ce0fdc6b441b781e200246a6827904d206dc1f941fd846a188c28e41b78a6200240db828f1a4d06de13e80ef0a6217bc58e80a9006a02ac22e8f7b0b562c6c23080030d3a0e7c0978f390b9608742aa813d1ece081417d81fd055206da0fec13d02ee06040fe84b50c4624a20dbc13d0296061c7ce84ab036e11fc5858ef9096224fc4a2892f09f60f821f1c3850706268a13ec27907e903c600480f11a99014e04580531e2d09e60778531045f17bc58e8b7e82c70e14481400984fa09e40048e2480a7022c0b1816f00a6088205ac11b0301020e15383e28013142c077808b043a172c13c8531051215245bf822f0a763bbc055869d172606940ce8035030e14d40048d8b1c122fbc7068ce51576020c27340098b963bbc0d2819d030e14d47f18279016a0f5c00484630aca146453e80508a6b163c48440b59dde06947f18279045e157423185ef034a08142e5812f0a6a153405a82c50bc60a7433382348a9b17bc0d28205073e157c2a6835f03420b143348f0307e514ee13c853b1c0915562c784f30bc514ee285827901de022c5bf853b0aa9159670883e917e1155628580ef043a14c42f785cb073e04bc2aa85e3046a16a414e822b10f202aa2aac58f0ac6142c298827901de022c5bf822f0bde0e7c34e8b93006a155410e455d88c207340c385171ff61566154893a8aab15341af81a1061a0b122a6c0b50a6915267c6853085e3378c1788cda8a7f00bc5c944f38bc2011435584f28a772fcc1f48e22835f0c940d745359ff608ca299c30709ad14c629a82810a6614c46bc45398432065409e903c8a6f3c0481642a1807a167411d80210afe0a82299c53504d214c4299902f1a4d14d62988d4c8a6714c456442a19d5616d4150879e8a6303bc285902f04fa09e4712450b84f2142a295c303216914961748d528a430aa414f891e8a3f391c2ff450b84ce368a282cf35139213e60da821889eb022405444f3836a0a72277c67b0cfa163c19240f1850235e2077cfdf0af503b627780ed11a603c446540ed81da03bc47244ef91b224cc07588e889db1b3426e44e78b1600a44cb44d985e2389a26bc22b058913561bb84dc89a71ba417882c985b2374a0a0c141002d08e633782c904721f041d7c73f075d12de25b8ff689872cbc1b2442f816a10bc65f44bb8606129c07282c48943014c027818088f7039430e81508887127423d44398872110c686849119e9110e242848719f510e667c8d1488631abc2f143f985e23b421dec181027206a21d6c8690d2500fe01f83ac874f00fc21c4045807e0112194c03f0e510c7e01f875685ff00fc3c042f3807e27b216ac03f16010abe01f9020852700fc57c4089807e0222145c03f1f8509de01f860e832b00fc0ca425f807e330211ac03f0ab108ae01f8616845300fc8194221807e0c7a10ac03f05fd081601f8fda83d300fc4df41d5807e0a4a0b1c03f02c506e601f8688836b00fc7a541b3807e1f320d7c03f05e506a601f8eea834300fc36d4181807e06d20a6c03f08860f4206acc47047e2ec203dc0d5029a03d2033c5cb04be025c7ce403f96ba00fc21081e8807f14dc29a81d5007e0f5c3a98b6b15d62e5201fcb5d03aa01ec0d981af034206a41158b8307da2dac5ca8ac70afe06045c3803f12b2123455287670ed23b5439f81b900ce085457283a7077a08a479f8329040906e60dc8b9a807f00fc5c88acb0fa22aa40e4c17d015506e65ae848b0afe2a943b7876b0e0a1ec41104181845607545c18b9507da2dac5ae805900f600fc5c885310a6a14cc2328a2b156a27fc5cd8acb164a00ac24b8aa50302181c3b3876f0ed6342c2c387050f6219bc0e48adf086240fc08581b914d209dc095422b95562e0a110cb5d092e00ac074807b007e2e44298853308ca3bf431784a70a4106065ae803f172228ac4ff8b9b03022c9210acb5d00f6088411941e983d22aa20eaca4515162b3457281d5172907a62998537081207a20eac07b158e08d45278581217506062c484d480f72b340ea8b2503022b2c07082af007e2e440bf807b15c106060c08b9b05e22b920c0c18115ca0854157803f1722) (ReplayFast.packedGroup 6 0x319c1418dfe872f0d6c0b483968a63125c24a8e528a17366c1358c6689bb00fc1e844b78cce198c14e43dd86ee0b2e0a184dc853f0dec6034281851203f433a82af074909fe34e80a90236022213cc5d1034109b633a81a084d309a413d8b1284d334f46a283db1a7d08e6647827b045f35dc6ac83db1ac508a606a827b17a235dc1f48d5883fb0f5c0d0865d0e3a30220f1c123031e0fa42ec41b7811e0a5a0d8c28901fa09041a182970cce198c090c5cb053903be6a1827b18cd0256008811a8127078c61d826b1a4d01ce35b839880430964010406581920a32010c28901fa0e7c13182b100410146114817102ca02d201ec35b01262ada010c35b0301006635781a08013002400c82a2801300840048019007a04bc03280ef1fc601cc7778083181201442af8ef7012903be03280210012006401e81b101de0a7c1ee808280e700cc76f8191072a00340394065803200240f88065003200f404140658042002400c8f2900c900860048fa5003300840048549003200842ae8065012b0f7414f4065850209fc6458bb507d232da00cc0190aba0084487809700120194121809480cb00642ae8021121e025c0048065047a025613c8021007a04bc25b40658042157413640218032157400485911da60014816822f0aba006400485911da60014816826904fe315200ccf8500121644769803300ca2dbc2ae80090b223b4c01985330492081c0fc80190fc2019410d803d00423cbc0db854f0a9a048438a857f0a620b2c7d0866d019207f43e940218aba00242c88ed3000a00cc2998249041617bc10387e100ca0e7c10d803d025e172c55b829d0d2202540d08cdf064a1c741658dd91bbe2f9c6eb80c90041025630185ef073e307c6308f8d008a0a2c11c82e918fd01967c280090b223b4c019850b04fe09a42ae803d049202540328f2f0e2a314a032c5911da600cc03285ef0492081c1058005073e04bc2e58ab7053a1a440d0832512d502562f7850b0012164476980330492081c10580050fc209fc1cf855d007a04bc42c85df1f1a13cc19380af05f61af466f871d012a0b2c0db4095873e0a2c1478ab7040a02544b58ee5183a31b459f846305de1454525450b84fe0a042ae8009047a090c2998c8b196e142c1f48bb48a67002411e839f0b223b4c00385ef0fca3bbc2e5808f034a178c29982348abb0024233cf212136119a25bc3bb10b1015602a84b68a9f31bc1358d9e8a9b31ec1358da48a6331c41358da089fb29fc57f85b7169503d652e80f4804300842bf8fa089cf178c343829c87bb0f741418c7b07d231ba1eece2d07d2382a165c2a9125d0a86192867884fb028c05088e68473318463d8c7f18de31d4245823881ab32bc27e8c8680cb2f0c634403d801200f479481f303e2164413e403d807a14c403280d5001209240198ed30b2616441df82cb07ba139a01ec531007a019406a800904920a842a4c03308ce3b4a298c06500123c8484d8a6b0ac214c410083bf12b614ee15488dc8a63035400480371d61146672385fa89cf01e433e892a80f33b1c6ee4065807a03541eb8009048601e413e85911da60014150902d00c90a862738eee80f30024121803721362e4c03c42918d7a1b242d680ae832f0c7c17985e280cb15240cb812100ca09ac6d282a11b3d09f606a83d704db142c14f827d00ca0a0c71682a11c1501e606a83d70a620a4428c8079054236941368e2c8a6309a41408d831b722f7c1508dac8a332fdc1368bdc80f3367c1368e0a807b002401e80331da61644233403d843603541eb8249007a01e40558531121d01e601e800901aa0f5c7f18079121e3ba428c429f97ee0a0c5d84079806e01e201ec00901aa0f5c2c8909b1da6001400c853b205a15240908197007a0284032cc7b054231ba01ec03d00ca1bd476a829f11c62aec0518c7a8a9309a413f8c4518ae2eb41508c508a7703543f2839f001216447698007000a03542e58ab71f1a178c2fb8eef046a0694299c5331e8d14c604b851984f2142e140827f176a32dc62582a119150a466c0826d1b1d09f662382831b1d08be13e8da2832f36041358c4682432f741358bb081e33ba45bc40d581aa0a8c7c280091f4a03560788009047a08fc06a890f05960a4404b850b08de065c11781208a173f64233c1910bf50a4607880d505210486677812117ed065e140827f185604845da40d588ce00242c8823d047e03c406a87e11da609ac13f8005205a06dc0cb846e89cf06940ce87e1030512c62d488b4877717ec0c8815705ee18cc1dd4291921e0a442fd43dd84fe0a041ee8cb905c624da06ac0f100121f842c88ed3000a40b411e81b7074207e406a8c1f024211ba233c0090b223b4c00387e1047e07e401d812f0416081c2f7846709ce12c4135850b0bc606bc050892e8a1715bc2e585c7058a065c5ee83651b2e03242a744b18bde081c10580090fc2164407881f9007604bc06a8c1f0242142c25885e28a1700242c88ed3000e15bc2e585c7058a0d9462d82a90a9d139e004823d1bb9119e10580090b223b4c00287e1047e08f410d83a108cd12c60d7896a88cf09fc2f780090b2203c40fc803b025e06dc6348baf18c60a3c2e58ab70afe00042f18f8d046a09dc22e86610c2a3dec59f8c6521921bb21eec28104fe2c62165c2cb050209fc63541b7836e))) (q (ReplayFast.packedGroup 6 0xcf40ab81a080430084041803d00121f9408280fd04661abc0d94105807a3ce405c808300422dfc0f8877881fb00842f7803d0fca020c14480fd001227cc082818f041e0e4c0ea83490a7630ca0eac13704bd063e0108083007a1f9453e8f4e820b00f479c80b916fe020e0828021010600f479781050fca1c546044105820a0084004836d0bde157410b81d504be3e142ff867f0d5e112c0c781cb1f5507567c2810500120754119c5ef051203f41cf82238bbe1784357821d896e06820eac021007a3ce40d5819d034a04143f2800906920e4c10e84c3061a075210ec6c906b20c4a10bc2a711fd013e1cf82970532013c0d74209809e085a082c03d004200243f28f39009e085c2af8569020a08742188f84820b00841908347007a1f9479c804f042e157c08281f31865041601085ef007a1f9479c804f042e0d1c2af855d1dee041200ac00b002907f66a38d2d05ba32f20c7c2a7031d00f601e8f84820b08dc10488fe813b0cfc723403d801200f435785cb0042027455b800b020902760108009007a1abc2f081f3051203f42e5839f0bde068425b821d069202747c686b306ae0e3c10e828901fa0e7c2f781a1096e25ac010834903e608cc05581fd11fe157422f808300ee088c14d80bd09ba09a2111cca5035e13a47f2403d854e00f204ec223036608da01ec009007a0e4c1ae85cb013908ce15488f0813b00840c785ef14fa00241cc839f046607342ae81e50bfe193422f814d04b6097c15488f1119a02742cf425b804217bc2ae80770bc6020c0c7858f00120e6414480fd067e13bc19f832117da1bac5b089c3137508ce01088ff0bde17fc225823304be0aa446e8b448467008414480fd067e13bc104421d8bde0a2407e839f064a0682104c2a911e223342cf878711e5041614480fd073e17bc2f081051f3107f6004836d0552167c46f8473119906be0da8216831f0aa44814105834206d425b821680433e1401087e5040e082c0c7877f071a041479c80b9051203f40048393064e2dfc4b58c32831f041401087e5040e082c79c800907260e442ef86b7035e063c6b741bd892610e20d8c439092e3d720c7c19d034a29ba082c0210fca082c79c81a50bde0a2407e839f020a2cec7c2822b05f504167c280210fca081c10581050efe0e3479c804f034a17bc14480fd073e063c0388c03000e30cc4b5813709ae0daa0c7c021020a0e3479c80b900da02a4049410580421f94103820b1e720694797828901fa041438a818f0b221f847698065000e0dac162855b0a9e15bc0de8b0b181215620c7c0211e5e1f9438a820704163ce405c81a50bde0a2407e839f04960d0c09b836b04da11ec26b822b000e038405484bb0472063a09bc6c90f120192082c0210fca081c1058f39034a17bc14480fd073e041409b806506d6135c34e8092826f041412580210fca081c105858f07e604dc7b38342820b00843f2820704163ce40d2828901fa1644032836b1da6001c51882c480cb171c348829c804300847c28065001208747a086b7170901960108f850bc20194543800900420a2407e8f850bc2172c2f7839f0d5e06841928065036200f435b825916fe0914105810505f500560018014823f337c332829c804301942f7828901fa00240108033047e090c0fe83951dde06ac1c9830f00663b4c1218c4081df3c7425540b78dd2134c6948d7a804300241c9835d06b6096412d8399004201942f7828901fa0e7c0778fe31dde067405e8c0300e23e142ff84dd000e00c41d3853508d214bc231856304723a5405b811f0ab103be004839304b6008403285ef0416081c104877f0bf6300c077418f96161562077c28901fa13bc4b580ee81cf125c659402180ca01b40108b931d8902d6105829c8043008412282070b96178c2c7867d1881008603285ef00da00241c9825906aa0d5c1cc8021007a15741eb821b06da0c641208eef033a06ac07385ff016a112c2c78b7f030a13840c7848308ea0a3c0508c3b190e134c119428f83ce33444a683e1128d063e7f1800906da063c336828f014231246138caf18be32cc2ce8c3b05b61302147ccd3126a236c37b8940831f0aa4004836d0aca334c49a88db1986252a010c5cb00ca01b4035839f0012063c1228207051e0e641c98171004201420c7c06500da17bc14480fd001209047f18eef011e0e541cc86f90172038c0bf8e5b080e2e12032c0650012063c7c285910b960a2407e85ef073e1abc0d08325096e1adc01e909b06860924105828f000204161458105043e2e120fec5ef051203f41cf85fb0b22172c19281a106ba0e4a0c7c0650bde17ec2c882b2816b0acc7c24065848e081c105824b00ca3e142e581af068501961cf80090726091c103828f0bde092c1ae825b0ae2082410d828901fa0d0c1368f670cee0c942bc80090732014438e839306ba0d0c1368357016a07f403282a9126101965d48065031e17647d08b0c8ae3091c103824b0ae20d0a032c4d300ca063a2b9c3f307ea11747bd45718bde0a2407e839f0bf63e342e5845d0aaa3d9c0b141af8bde0a2407e839f0bc206ba05ac39702ea1a7405a456d89ee33422b2c8d91282250c39b893c8abb11842ff438d806608fc1c682968a9f3ccc7d981f68a9b1a5414e4549873e00fc781448d891a125c655448b984230b42458c248a67) (q (ReplayFast.packedGroup 6 0xecc26a44dd865e0cb44bc44d3865a25d2268ce0118ce313c6fe8d431bda15f401290da897b010413b41458022051456e43dd98ce3cc46f443bf8a06141c53343a387021b847e442d995fa33ac6a682d91b810d763708a711e290a161428cad1d22108472942b1856212f2193c24f170909c61ae827109550bee27d82fa84730e8c2fd85e9047106c67ae81b11c9e10e2137c26f09550bee36f8efb185d09ee1ee897104f50a863808ba483b3178417d80af19bd06e619381d903720a8426041b983b2432c0dc43278bfe0c9c30041b9a0c60e8c1df81b907490a860fc803b0bc2177c27982a0864f17ac09783268983091425dcff104910a0e0fc803b03b60a0a08fc11f0341101e205840689431784239440f881e27ba24bc1c308fb0e042a9447592c228344f88a0b0266278a239c04108d111be1928c30880f101c4f54469864a103435581a088ab0d64161443193d624dc607895c885b08ec1188bd08847133c28e441d83ae18ec61886c90cb60bec35d440f870e25fa095c6e50dc228a2053c10d0256029c383440b87020dfc4c9440793de3f4c4bf4401863e163c35585e287e302dc4f243e1896e16b219bc337066a259a0dac03b03690f7e6698a0a87bb39144b88c88878f0f141e383dc87b3069c27643d186fa0e144ce43ad88fa2c2a1d3c58f0c810e5e1b88383133109ae2c78a3d04d502b6056867686e709941b9858f0cf10e361628b3084d709ac136436b8846102c20e8c8086bb12ac253816d09a2148a1adcbc507b238c41ef8e5486af19942d643478a4629cc28e4321878e005a187c5d303410aa68388c070bf50a9e0ff8715163d09be13784a68507083410ec5df0bc202bc10e426b8d5e171c2f1425b8cba046a11cc3a5180d085e0fc803b04320ab427c41f79d1a0d0a0f4c669068506468118eee825b12cc0d040a58082068204bc36b0d221532049ce79025901a613b828b094d00f62088e848043155c7854009807a025c03b8097007a002401080692196024a034c009007a008404b8ff101363c040498a8900d1024e01780a51e0207a46014021825e024c01085fb0322096c0ab4021812604bc04b803d0042002435985e10d5e177c154826b081a055c0fb82390a4107de026810503410656122804b054d024e01e802101263b14121803303ee0a0c29982171255024e04b803d0042065429b8092832b00f401982830b2207dc121802112560acc49081950a150aa67f8803c84d7428c13542a7848a19ec36985048507090c200427b88123262135c26b04ce2b8a135cad504f62a6210bc4550506085a0f4c79b03d109a634b8eca832b19bc6d9826b195d025e01082a3032a09a4097803d00420024036806b0c02432c4fb85fb07da0e8c36786cb032208cc17b8c071392075c308861309720e641c984c30272098404b84df0a3a10b2134c195001209a4359829f825e103a147c041043909a60108269054509fe2c780450c9109a60ca828f0bee00f453e8ff1025e0084004806d00d627241cc839302720e6c09b81a10cba0984049800907260e6c1cc8097205a172c5ea8011023606040bc8b8484c305d413f4195850e112c0ab855d004224ac0ca82a880cb09dc812403d807a0194100c5fb02ae0644097825a807b0194300812f004200f413483a30bf606442f68ed30006080429083d1181108062f485ed03221b2c09783a308c208cc0048f211da600141c98261080610b426183ad0a3906562378fbb001100f60328601004206542fd85e9007a26e414f89d1040210fa14fc0211372019430085cf1812002c21f403d80ca17ec2f486cb025e0e8c3008021048e00f4595800b0a4209844e8426980ca0aea119c5e9053d00f6123824b007a0862100c003001609844ea419580ca241401080650546180422e90cb00123b14123820101560e5c2b4817509420c840ca409580160252032c02100ca0a8a0eac0030151041601f83d30cc20bea03fcf7d043101960978021001204143f0859100fe3b4c00180650d5e07542908c09007e09a417d83d30bda337a0eac0650bbe002435781050b221f8403f812f00420fd42fb81a1096e075409780650bbe04142c880090fc201fc35783f50bee068425b8229864a0d0a032c0090726008408285911da600148168003025e08a41248a7d0bc6019410c85c5086e130a114c0090726008408285911da6001481680070fc201fc0978a7d0bc601942b784c3058a06ce183831e820b00840828521036608a2082c24703f200ec12581b30042002411986af020a06d410c800b054d08ce00483930042092c12381b307e6002485a803d06ba024a0d9c0210012426c123824b03f200ec0d986af020a08cc0da817502d206520d9d09b048e07e401d824b004240bc0048399072605d40b481b3061e148460487150a561c7485a836b02322db42208180861f426c12381f90076092c187845d14fa14e4190ce8d06510c3e8178b6d098614ac1f842a9855227020c7c18f09ad0a9e8168092851f17fc389877084d3137415683d084b7075c17b4233a07a0084004909b048e092c0fc803b07321abc08284f883ab09240da81d4842f32bc3378cb283ab092c12485911679030e00880c28367000c05284a0820b0414004418f861a0c1c12441058d5e00f207ec6c906b20c5a041c1b5032900f60fc803b0616) (ReplayFast.packedGroup 6 0xb746e0459999aa0b5c67544d59966306406484d4825b0a2c096459388d62dca245cbc10192122a2c6c4ab0946038c79b40f39a9a03cc702458b9ff609345254587998a11ac67b421f9e5e087c1b74583848e0cf485a457f817e086229dccd314a50a56797871505ea3c1414a44fd840e091a20dc41b0076007c29d84fc862f06940ce818283a3074414c40918122093a08ac4eb0202045407083168af7100418b4577881a0d0a20dc39b00850f261e48b1e817702ec20d456582e6059c0c044eb800a42521b4c6ad0c321d72096cfe7099e04b41b4436586ca38820fac1f50b16160472f410789d6041a0aac00d02a90da61458f48868b1fcc1a284910ac90d161a28e5886cb389c2488e0486c70da44fd836506c618647c145758d921b3c08f455b93f60da43f1406f80de35621a9c4a70ab60932169c57505a60b5c1a942d39ba60b4c6bd45759c4e370416d8d4c8ae330ec6ac84151ad515962438e4c8ab300fc14e416d82da149a2abc16f09e90ca60bb816b0651154e49b89eb13be219c4ae44df86ee137a246c5591409122e245848d1bd6323229dca7f01922a7a29ac53505d20b44667453599e20b3c6e144d38012273a25fc979065e25ba13ecf0718cd074e13e81d2893f042c24f42618152002c130432b86be0caa258cdb512c112be46884d3126d039e0738c26892b0024486430fa10e0c3c57a447984920782209c5ed1e7906160ce834b030909de13b86ab007e14ca1f5c2d705de33321f3c6b71f3d0f9601b8ef2875f18dc31f829c872b0a2c23c42118bde0e520f0c211075e07821e3c46d096614d2102c973040a3d021d7c46107e90cd605180a111d10cae2e9869884f71c5413d405580aa112206dcf7b0a92036a18dc4b7062909ee69583cd162a169c18a41d587a6002c0ea421396ae084c60b83e517fd084e1f583e71ca907ce2098e8083ab07541e941eb878e3d5a0f0c21300120cdc0f981e11792084c004833703e62fa410883d7136a26a44d988ed1bfa07ac2c087250e7e16d4328827b089637a4351846a84f711646f9423785da376a0f9c01b03e6350a109c21107ae19b4109867d1fe600241958dfd17d2350c0f583af0e49084e11b867c84230844004833704f50846004827b0422084c11bcff3046d084e10980091351084e7238f35065a097c18d4211892a0cd208bca330422326c1098117097d125633e853a86d7297c75242f185e234ea19ac00904f50cae19a832b095d09ee0308be882830d941b382590281068e13d836b034612c221ccb731ab110be62e82db19190f8e72e82db1b8d0936126842e870f0f8c50f838713110976355828e834710a46494175834609720b6c17902da06020b4c17502d20602212c4b507dd01162128044877b076c18483bc837b010410a41b1836210e424a81bc815b02b41a4454f8cbe19da18dc31b12ad1536107800e8a7b0024118846a8a6b09e41ff433592ba0cd44d443fd964e129c2b783fd090109e62e682788a43013c05b44b19906106471b44af865a2552242c2bf05e506be12f81ae88b7038c07d440181c23a221fcc39d0cbe0c7a012c02d00490ede80a821e80533cbc7a0836e804b00940148c20875b087c80a90c4868b121474e431d9d42394c1ed8e6a83df0c7414d40f18956129c2848480809f120c1d640458a42011403b845d01e2013a058ce83172e3952037c0f303dd011602785cb0a4217dc097804509de02c419f40458a4217dc22d804f205a00540378031000e2adc85185cb00ee1174774812f068a01942c78535008a1a34323811f1f3a29ea1a2c52100ee013c4f9845b0bee40b400a806f00620d141eb8009066e38046708de907f2350a1a2c5210bee116c027902d002a01bc0188007156e428c2e5807708ba3ba423083ed025e0d1458f84af041e0c2c2aa821d0342188c137851d17090aa62bf85b1076d07c60f882a91ab6106461a42a98822105461e41f1987235542148d6c809f07c402789f30551013e03b852108ba116c02785fb124e2de2027c521080207c433d865f1e6a17dc02782a2880314842fb845b00ee117412781f108c2112c02c83190162100430f800912aa26cc47689ab170a070408584e10a79102e33a831f06f51006097906f009606bc25885c70aaa19da058c39d0cbe097c20080b083e307c4205453b80120cda257c0770a420fb458f84610896016418c81f10012187c4da8955136641144d8440b80ee148422e845b0816093c3bc833706922b42205c34900120cdc1ee425d8336060a029c25d00a5000608e8000875304741d4427b889609ea119c233095d0e5e1be840a84670df41cb407b8bd608ca011c02300f506663728198872b41a41ca40638012018a29cc0091dc10bd608e82f488ab186c22a41bf837e1f9a29bc06d00d604bc00b45338bc2177c097829c836b07e40da452f8b922c9a0a7c339029d14ae3938b1e84cf099c39d42bf80120afa290c8ef0bfd142e4d782ab122110266f48df1081237ca1dfc3bf0a022692265d041077e2682175c2eb05da338a212c02f099601ba19bc337084914167298e59092a33da189c4a709561444240431186260c4408a44898b32305a1b5c27b1cee328c20a8e4484f70dac13d41bd891206f472845039a8211ac6f244ed849e1f3c0088efe89ab36dc60c8ea91cb216dc6ca43b389be)))) (q (q (ReplayFast.packedGroup 6 0x1742027c2b5004e0144027800906da15b44f54051856a13ac7a4824f03f60d12027c12f009e0f1a013c00913c9007e22e85f70ab2019c19e846107f600641f6824300da01ac120821b07ae04bc2418027090a09ac1cd801f00a20da456b853d169501461cf85e6804f120c336812f20e607d477a81e901860e4c1cc8b31028a09842e5805100de2c342ec81230b3614f4154802705190146028834b17a901be0a584830626002406985870f5601ba061c483025e050406e8353018604e41b383690012137a06ec12f078d019e23083fb00320fb42258559048601b4120821b0bae0c641eb85f708ba29f481280dd00ce010407483930b7603dc05b8dcd1e9200241a282b881ef0db409940e9808219ac0d0867f08aa03dc07486f91b9a3d241a2811481ef0db405b831f14aa0bec529406786da409418c834307260e64099811101ee05fc10880670b4504460888307016d04ce00483fe822b045421780090266164c6b18d591af635dc2cd80270c4e0aa208ac00902660b8427d89ea81bb40942fb844b0486090418c812f01ba0d0c16e81151fea1b2413743c78282179a16ec4b905ba0c7e585800908ca10c206ed0250bee090c120812f06860374364830704df050418140dd8482090c812826f073a120c0d080dd0422179c181830509da155c5d980b10ae214f45ba430385a6179a137c12f02221b241838141049a179a088c39d034209bc088857a85bb0b744f242fd840e3f8a16eca55070a14ea101c2d30c9612e20f8cf9d1ead07a620081b2839f0e0c1e841838386071c46c40c9898a101200cc559025e00640c183f50bee03240d3c5df094103262278a7d07f6032415a8f6682031a7408041838306177c2f0846e83070fcc03d844f14fa03247b382030b1e102c13585cb073e069c0cf85830fc23c840c140c987e613941ea8591165100662ac812f0192177c2f0844f07ea0fcc2fb81e9039e14ac12385e11da60014127800700063c843f083d50ad6169c11a81b7011e0b1c0f886471e8a0d14020801905ba0bf20f8c58514f60f6401f41cf87e6207c0e741e987ea17dc06485e10bbe04bc2db41cf87e615cc85b811e8367073c26b4141853602f40a040c98ab20f5c1fd83f507e611842fb845d204a03240d9824709ca42dc1a186691df213f418181a1084617a42758f5712023e741c9800917120b4c1b280f283670fcc53e85590b2208f42f18ed300060f540d98342819315641fa845d0bee0fcc06481f1048e139485b81e9034107c61fd902514fa16443f085e31da6129c00183d50966424c18f40c989060fec812855907e60fd422e846114fa086c1eb812f0d9a171c14e8591048e13942f584a3095611ec1e3846d096a155c1a184fd0012179c06481f1099611ac1f145eb8ab229f409783fb0b8e0a742c8824709ca40941a18ebd1df213f424e85e9816e179a15cca1d142e279450f82b91435179e0048ba088073f042e490af0805179600489d28aaf02ac01a85568bbb24dc4ae89eb1ea6277a2acc0450ab1176e2fb800f0a6515661a480ad0bb6075c35586750b1e04bc1f98559073e0a8a2acc31f0ab1176e1fd80ad0b1e19241a480ad025e41d4242ca7d081506c624281b084133ce410482968a93152414d45d58b1e0fec3214141828206da2e9c2570bfd06ce0d981fe87ff334c4f542af8cce0aba0a2c5c91dd20ffc1278697028917466698a1a80cf019c13483070c4515fe2bf84488b9b12dc1a1459f98322f8c16d8bd0885f32cc62f82db187503260f8846b085e03242cf4101806a04022ccc1b504311406105824489e316ac1f944e58ae6091a20dc5f70b3109fe020827e8307060c20d44cb89ca251c278894c877f132c82083be846f1cc411b893689b3136449b44e589f613944a444f789ee294c2808a5689ef13dc27d8a548aab0c9433d454d8b021eaa04cc317013108761ce821c886f177c21b43b3a0620b7a0f7c5f30a99047608e81ee86d30df4500413b8cca04ea0eec5c706d104860ee812086ef0ddc1d944f383b615521b9c3730c0110de0ed84f283bf077c21b441d825e10720b1c163049104ce4f7813312d1171616f864b1d71149614d81b7034a3d1a203c4070a4a0f42099ca2913fa04cc51340f981f203dc00b45258706101a178c09f12210bbe2e5890b1f990bae10f90150051041e004810685c70d240f0410793c2279c4f289e9020e277a170c95d13d62eac4ef42df85d60b7c1708525197d0b8617182e119910bae17882eb1a8e0bbc65e4237846e294417182e71a9508de52882371a810b7e17282df05ce33c229ac535139504b624e812c8b8738046ee82ef19c1136619c8950897313645fe8d7d198904ee1e284b8813304ec04c42c3858606ce1ce81b289b333ac26c8d4c883331dc70a84191c41170618b84488b7b300470245b9800e3c3a0fac1f51579037606e80f70b7116ee18383590341137e702846b1a990b0632a810b1ee1073e1cd82c08353050c26f40c3839e03ec06181a88b730d0c5628c0c8b6f1ab42cc45b5848201122d9c295216916c67b7815a8b5f010418f45a38946167424045a184ba0d0a14acf2f05290f3e55680bd01820f3a14ac2950e2a157c6b3442f88d610ba2cfcc0505b62f82179c04105e5167634f84aa8b330a3c1a1452b8a560d0a26ac04100310b7626a859905de) (q (ReplayFast.packedGroup 6 0x372077c93713be195449b810313dd038606e80190ac60384074c5b90589038606e858f0b2217dc00c80770482159c2b1839d060e3c042dc81a1058e0d841af86970fca038407d8f130d520854040812302e6168a070c3050b720b1c120839d060e068407e84b90bcd037606e80190bee16442c7800900c20384074859f13510386004806120ea158c077854101c20b1414985bb01ee26a2070c00911da038407284010d3a122c4d740ef8ac6157c0aa815081bb163c2c885f7003203bc085811b048e07e401d8ebd06863be458f820709a6179c0f1812d01b9046e08585910032091c38e8c090686091c10384d28217164412380190b1e158c2258f670a9e1c7408d8c0902160c641b6800907bd046e00c8591048e163c7b3871d0a9e07e401d85e10bee158c08583990dd63ab479d83951b9a2c2c133410b8406002460489e281df164412381f9007600642fb858f0ac6157c34e808502a203bc7b3854f0216046c23185571a4a0532077c5630b22091c34e81510156163c09f817b181602dc077413f8156164412381f9007600642c7813f0dd6053484b8f3a827f0064231808501561a742c882470bee159c09f80351de602ec0a98448827f158c2c882470d3a05442c7844b049a04fa0a9c1f9007600d40b78221077a16ca09fc24703f2073c10385e681df157c2c785f70032164412385630d3a05440558f3b08c6042c0fc803b0bc2112c0bd80ef09ee04fc0e78b1f023211040b4413f83aa30241b5410b810a02ac34e81f900763d9c77a854f03aa087c08d80c102d20baa07ac24b03c100ae01585890c1103661f6871c81af097c12d40818dd6118a00ec01d129d01761cf81a1046a02bc1058f98803b035c4c8805d1316197400e82bf105217ec1fd8a7d1ece163c02082f880bb020417688e1131e00744c986df038a04342a187a50e1603644bd805d05ba25fa06cc081131e00744c986df05da035c4c888e105fe2df402c80ab04fa0cf40ce898080b7043407a86df038a150c3d2878f20c21f2c3858ac30ca604dc5be84c907562ba43878b5b00b615f478f80d90f7103d602e833b0e65035e04082ed067202044c7801d080e2c4200ec24f0336067c4c882ff0102263c373813f09061a6c0e28fcb19a61e943a487cb024e262c0ee89810216054c81f81930332390c166801d0afa181c06b80f483bb0afc33482350465049e7e587a519a61b9c0e2810d0ca62b0c52084c904ea0eac09383c0833f0bfc09f863b1ece262c0cd819d1302197c19e8678833b02044c786e71f96334c1d587a50e9229b4807413f91c20aac4bd88e1057e20a409f89911f260e7c2fd85df0bc211a209fc19b0102263c4c48fcb0f4a1f2c47082bf105204fc152898b12fa0e7c10085df0bc207642ba820b0615066e04082ec826f04347b04081857e157417f8985057e17fc47080811316017c0e1844b08be261c05980a6810302044c8865d057e20a44708137033e117c0f281dd0a8e066c0ce8def0e2a0afc152829b12f9079647081e51f2507760cf845f10520afc09b865d0d9a07746ea855f0ad6065c1ba41dd8d9a19fc27088e1033e117c4c380b30896197415f84650516133c4c683f7098e1e643bd84350772044c24d8f66833f0afc32e8eed0a8a1b540cf828b03423bc433b849b132904de32e867b08c2152c7b38e930bf21b540cd819f04da07747ac8136810302044c2816b857e1572040c2bf07ae01044708261054a25f404080c102d6260433482a7163e081c0d0829506be023c031416b86721b9447081c100be042c32a816b1a663dc416b897e8103238415f8081053626040fc85b0861708d47cc42ff865a25fa176c2ed131d0bee02281e085db116447042e18dc61b7c5144273926e27ac4ef897f12ba27a439c8f8904e50b761989048857301dc0f042b5825e08e2154c50908da0ec42a386c909b50a36223836f08ba0f3a137c28b023e12020c7cfa50b223b4c003823d0b963e642f78243073e09bc1af818f034109be11e85ef0b2214942f1426b862e0452079ce0f1c0a388c1ed80f2839b17dc0ec416b82b61c3472140f1984e340c20a8cf680d301a4078414d8bee1a74055845f0f2a1bac0e68f3b1f2e0bfc0b58a7d16160534133cc0909190986004824e84a329f41fd81210fc905de253825102ee0682128c4ab03ba129a127caa312f508b6231822d05d62f52116c46308920bac1d640dd885e03742148438843f068418584f8842338546c68e271a9a33ac1338da283eb105c71d41d78e6a282a0e7c0090bb906b6115832b034105de25985a70c2a19aa0a2c6cb0d7500fe01f83d282830dfc4f2413996c22e344f7405783b6015c00b4133879e087a091c3cb163d04561cb8114807b109c01e4115839e103a088ce5b04a103de5f98bd105da3062074c42d091103766e78ea505b635d2061c34b010101be00c806280cf004423882b08033006400fc2bf0bfd006600f85590032090409783ed0bee0d5c6ce8f671bde19742c7822d035a0be2028c00913b5007e00f8559003201ac2e983ee809f02ac0bb84f4803f156400c8241003e013c1f681d70bb5013e00f801907da1564120812f0bee0d0c2f085df07c2087200fc55900ce0cf423083fb0032112c121806d04820c642fb845d003e0ad477a804f00de0144290406f856a0c64101836d0012) (ReplayFast.packedGroup 6 0x3cbc2bf400f857e003c28d85150d5a1adc35880230bc2030c2ff400f808e008c03885e10bbe04bc01d82bf0bfe01a4231802900b601748168f4300d603f40c581890ad61f8454780f9048e417c026800f068501ae2f085df025e1abc359828f0aed0176023805d073a0e6c36683430722165202ec023057e17fc03485e10bbe04bc02e822304ba01da02ec02300760afc2ff80690bc2017413b806b00ed017601d82bf0bc2011c2ef812f04520172035c6b307ce1634251845b048d01a6038802300760afc2ff85e108be016c193405d8bc2177c11a83910b5a03f202dc0051e02049201dc2bf03f200ec02380230bbe17fc279805d00b614ca02ec2410b56082c60484d2808f17842ef812f008e17dc03486c90d5e1aac346805d00d6091414183b30bcd01ae2f080691fb21612034c5df025e01a403583af036a12ea035c0690fc212aa034c0470bee177c097824503f206d401d8533075e016e14584a2808f06e41434023803217842ef812f00b6008c35583af036a2a1c06340238032008c35b851b0d5a016c2ef812f0bc2155402384a70fc203ec27180df1d720d9c0348936808f008c28a86ad0d6e016c2ef812f0bc200642aa849d0bc22a1c023405b889e006409783f507e611e40b185f70b5642dc0ec40478bc2177c097824503f206d400482870076073443482a100b5008e00c85e10bbe04bc74984ab0946011c3f080890496091422585f700d607e4011828303d200ec75c8217051602d2023c59d0956006479b80468113177c2f0812f08de0a1a038c041057e02ac28d85e10bbe04bc2378071095616840934071812a177c09785e108de02ac28d8085004a05ec01a80f901fa3bcc038856b16ce03d4044834304ba168a04ac5df025e1784055851b010a1a7400c8127004a05ec01a80f90aae03f45c980870ad6046c7a18f39151e04b4251813b04ba0252096c019166e3ae42f341278156146c042869d0bc2177c09784ab0b0a12941d7826f023704bc3458b67036a0de423c40fd825e0ebc07e41019e16077c6954089808205bc0448119068500967ec8f2914b20404121802482032964573817d1fb2157c7948041006a155c0548127047a345c08084a3023601bc78c41279fb2006c52c867d02470024150411b98120fcc269411186d204444f783711491044634d83851711043e60386770cb619642ff906300160482085d01108a21164509410580620fd2077c2df126d016e077893713d6016c4f34029873e177c2f0812f0bee01742ba83cf1e5e3f8c099828d0052082c0a48205071e14cc35b86150221040e0428329015503f607b86bd0bc503de2e384e681e7063c816409b823e00fa04bc9df13c627bc4f58907093e2572029c2bf0bf60a8c58e8b7f00a62adc079405381fa002415f88ed0a720a8c2ff85fb0156211409e805308be3e5c07b8a7d07f615842e58209012e077c17a40538bfe2c745bf809b08c63cbc030805281fb0afc2fd82a3163a2dfc07e40f785460afc2fd8b1d16fe03dc07ec01903c103de15f85ff0bf602ac2318f9701ab00c42f140538bfe17ec2e5845d01823f8c4d684f301aa022c02980f7135e0ed45ff40f78bfe1a7422e89ad08be26cc47680f707fa0a3207bcf6712aa0cdc6dd89b481ab03544d640f3857e002407989a71e5e17fc2fd80f703c2006423140f780120afc2ff80f3134e11844d68295181103ce14482a281df14d41f58a6319c503860f98ea281bb12fc26e8339126d032e0a285fa80cf019c190402b9c0237a46fb802b19c1031e122804480b719b415080c7120e016c4ae40c788b2241a02dc10d04ea031c0a7805b024d01de23185ed0bf6030c34586ad0b0a128c03b858d08b603d2061c4630bda112c09786bb0d7a177c2878041023e04cc35d85df051e07a4485841d0082030c0658ed31fb2001c13784a6819700241698475196a09ca061c1a1020a13a40bb407788c604bc25181090d7a19dc05786190b460f241a1405583560152034c23300f1011e07d80f48063002c2c780258cfa0024150801a804703d4022867d0012179c0618552802b045403c400d85be179a005c5910b1e158c00c80dd00ee0904070800b03fe16e400680151e8a2c2c07e4015801a037400c858f0b2217dc2f0807700163c042af824101c207fc85585b9073a159c2b185610b7e01a41898399022a08b4108400d81ba00642c785910bee1784070800b0b723c040188f1306aa357c81686c916620c0a005c0e101ba00642f085f70b22163c2b385630ac2008c789800b001a011c0268015217a13a4816848301021124760840504d206f40b880091712080c079402381c203742c785910bc2006403b82410ac2009412680230012179c4f287e51f323bbc7fd825916fe09aa062c0851805008e2c8858f01c2009412680dd0bc2006403b82410ac215e42af85d70bce3f8c3f28f99010209645bf811500450096070858f0b22178400c80dd00ee15e42af85d706da03bc2558c0b016e008e00484a708ca120c10d89e313be241c4f780f713ce42ac117802503da1cac381810f0a5a123c7e78c8f0f22031406580230e3503de004890713c612ac27084a71ece11b449b89e90dba25743a5859702b503be1b680e10b1e16442f083190ac6175c07b80ef01fb00241f840ef96163d140048f67016e03ba07bc0190b72))) (q (q (ReplayFast.packedGroup 6 0x1acc3588ebf005600dc3678299001a018c35886b30316012401b405b848a092c025859880931834367858f0d5601240078647217a091412f8598809318342c78675001e191a01bc00d00c61aac15f80a48057003403186b30d6206240c5858f0d5604bc2e5802b0c263b0c0908077096e169415785cf062a006402d402b80c6172c00686b30d5604bc43c82ef04c600ac052832309d500ae2e5858f0d9e183408e8120801b00ac01b80ad025e0124289851b001a05fc00482bf0bca06e406585e10bbe1ab408f828f0886257c7c3406b9e8613ac816400d806e04bc1dd8049015a003401b81b9005604bc35685910bbe3fbc7f88003049216640ab828e801b00dc015800d006e012409786b7077501260158037015a04bc02480b700d606e4122824b0096033410b81570331033607c818a816f01ac01580b7006e02b406686af1fde3fc4001813f043211e2066c04901871644790818a816f012401b80ad025e01ac2c882bf0506177c0cc88490635020e0268248809300ac01b80ad010601242fd87e10bf6003c2ff824504960a0c0258f1307da08642cc82170ad616a434585c50226041a024c037015a06e40ab402b8bde00ac035802b006e012404180ad0bfe112c0dc896b025e3e5c2f085df001e06dc0fc820b015e0a7435e815106da37dc6fd8e01090e334c0ac40838d1a2a32024c02b006e02b480482071e3604241c781b680573e340568049010617bc28d8513006e086c097869b029602dc35682f30372113c2f085df023e12dc0c980c3019a1404299814f12d600ac75c81c909a1033602480370d36052c3f0802a81873dec2a440b78092032a041cf9708c600a406540498d6e3e1201bc0370106018c2f085df00920afc26a4049825e173201bc0cb006e01240c586ad010617842ef8287025e106a01bc03700920c64056812f1f2e030c2f085df001e1a7406680f906da1abc15f85ff035a112c06480b681f3030c056800f0d3a04240c380751ee612a411a830f03363ce42f240cd818602b400c80850bbe178401b812f1f2e144c35687a9057e17fc0ad811f051e04b4231828d035d030e0658be50bf500de06180ad0106018c0978f970032003c2fb8463006e06641a140c3850e020e14f82b480930124065804902fe01ae57985fa809302b47cb806b00321f84061817102ca1abc0a6804903ee00640a680490fc20cf412380cd0105030e3f080ad0186091c05680191e26003c85e404980923c4a061c0ad00d6030c0978343061208340cb80750439030e056806b067a19dc084865d0a3605cc0b390bd02a901ae3f08019035602b47cb80c3003e01ac2318029017e3c4c1238283033e085c3568ebe815b02b417d40e1922e0aac4d940dd80a60d22015c96b0b8600aa064c50501f204cc687409b87ea026c01d8284813717242f180c901c205e42a5851d099a05fc2e4809b1616006433e80dc81c3032415f855d0a4d03262e4809b07f60fbc1cc85c90a2e14441a387cf0786032206bc3ef0276031a04dc58f203100f601e80e08113014c31c812f086501562ef84ee80a7014c02a851e80a7014c04486750b5e163c097863305ee11ca044c08900a5015602980550bee049435580898b1e19d42d785e280ab0154022805308f205bc02a8f8f0bee163c04285e30b8e026a02ad09b0d3a02142fb805300aa00bc29f81d1032a006460140558bee091c12581630b8e0492029c12f06a217dc05580850d3a01547b38677006219f477a854f021e103401f8c030366177c84d8053048e130c06b8023018602040444053830204f4029409b8496060423c4055803219f201bc1bf1f4a177c2f0812f0bda029422e8029031a029435e8f73006e01547ec817480ab029401b812f023e064c02a843d032e2c2c2f240559fde000c01c809b0b8100de3d4803700aa013a0dfc5e10d5a426c7ec818a816f02dc29d403d807a07d472b40e181c2394a0dec04506320782088c681074502260888393011216f42c541b184fe1032038c07108f9037606e801a82b325dc52d815914c906be2cc8246835b0a3c0d9411d84160472081c1fd02060b24689410385b61112020c0410205026e020809a834301040e6403f808200fa0cfc041043d067602081ac833701040d8404f8082013a0ccc041044505b6020816c832f01042b2419380820e520b4c04102d1063e0208278830301040d7417b808207620bbc0410815047e020811e80cb010403240838082020a0b7c041086d058e02084f282b701040cb415580820b520a9c04105250546020828a829f0104115414d80820602066cf85019a3e32099c49302650476530811c82930aac48d408f852e08d40478f84814f02cc02f80a6819b00a4231409381d613fc1c58af1037e03340494145800e0af4188413f836a092209ec21b008a04f411d82251b2504f660b822717b104ee85a8ef91ef504ce2488d12825b0104017804f015600ec02a8f9708c5049e19a82f10039015e0108056824b0104136411b876e3d0207ec43b1c9103e6282853109263a9206fc009154e26b2061c0410aad01563678054816b17bc2ae40958b06092a044c56f058501de2c7825c80e3175c15d406b8bda118a034c0090a15017631e867c808f094c124402d805a1604004823115723f54663403b805e3bca011ca7d07f6178c09085c90b66) (ReplayFast.packedGroup 6 0xe6408a8e2680d701bc035403d80121a6c31380710c8a00f4027ccb1009d01c636e84e10a2e057c00e406f80e201bc03b84e11e7501de03780710dd60afc004869b07ae17ec2ff8f63000629f4225827f1ece0f3403b89251cb214343e783b5109e3a1a03bc62b1222060c50b80a7142101c603882bf065a0e04669844b0bfd01c60208009065a40dc3af870b122e276409b8b551442398c4fc406f80120074037805f145d01be0378009003a245c196815c80df002400e80eb07161a6c1cc8ceb01fe01bc075838b065a154437087610e2e04a448a82a9026a244a037caaf09d21a6c1cc8009003a0f5c02f8f171e26027c5d8406b8012246402f806b003a0e2c075806f1ec6115c50a802d0a0e02cc0dd406f8012024c512406b8012246434d806b144a0b8451a905880d70f5c01ec2bb0bae01a4004803d12ce24dc514812b070212643758a1c807b0afc15d85d700063d8c0348009007a01744ae88cf12d23f043138381038e0d7433f86811d2a259201ec5d500d61bac01e89f5143d01ae2ea806b0dd600f44fa89e480d7175c24b4069801224345078a0d13c625840e0807080a701041a182fd00a6118c7c6405380323e1201ec139187d00ee03c867d01dd00be35580a4805b027c050801c8047006c01181b912d5008e09786ad0bc2177c15f828e803737a400d805317d201a40198d4303b600ec01785f71bfa01040168ded07da16ac06c8715034200f4011403380660ada017cdff1bd22b440298be9005e3bcc788406980d20914020406980a62fa400d8a86807737a46f9805317d21024210803b18cd014e6fe80691be2014c6ff805901ea37a421583e518cd01a60298e611bfd0186209810a80a701640298d7f1be6033c1fa849480a701840298d8700b20afc0048de907d2006c84d8c6704fa24342b9845d09e2105408084031be1009601283f280c3016407a405383f2016423c40498012140a00ac0a506b2054a009c2df002a24da005cf7b096604ea000c5ef025e0124000800b073203fc08a8009196233aa005c069000217bc09780491f0a002c33e867b097a18f41d4865f0cba3c0c05c8061022a0e6400985bd0069004e7c2812f09de00042f78049073204542e48f3500a602d41f98537069a1062005c0690bde17fc7c2812f001605dc2a78ef51ece103403085c90b960a343f280db0b6a002400c801280d33e1409785ef009229f2000c5ef000204bc7c285ff09de002c024840d00d629f41bd400180d61bac2f785ff08963e1402985d7025e01242b485610ade0004034834b09c2144418b81e700060db4004806f19a2288c0888a2680df27ac22989ee80d73e14037801900d501be7c285ef00de04bc024807d0cf901ae0018f8500a617bc2ff806b1e721f9414a8f2f035602f404880811bde01bc2e3818107ba16d4004801280df04bc02485ff09de002c0d8406b8bde17fc7c2812f0092172c277800b0bc501a60d2818480bb0024294404f81fe344a020c041054604bc15f85fb0bbe1784027821d041e12dc047404f809e0d0417d404f809e010602e806900820a8c09782bf0bf601ac12f865f0a9e0fe479a837b003207bc10783cf052a0644802819c80d7007c02082bf0bf600c402e8069054604bc53e80618bf608242e5837b08190176004805d01c2007c23080df076a0024022806117fd017637381cb003e112c2a187ad0ec6017400489b712aa40dc00486fe80bb017400486e70396007c22585430f5a1d8c64886fe80bb00240a44041808a0b8a01ac009141e00d400e4013809e0104009801d181200d64b089e302c22432009c05d0632013c19e80411812004a011c0310045004e503896113c629344f881c320da00d43af8ead0dd61e3c5048013140900d650584fb00690176027824903f230245078a0712c2070c08684d31c9627c4258865706021d1c3ad906d13c5013e15f812f0093069c11c40419812283a01ecd2b041a0402001c123025e00f4001856f063213ba001c03d025e0c64001856909dd000e01e812f06320dcc006867d00621924097831906e600f4018867b0cbe1b240de804100b63fbc54380031e49010618c803d025e0dcc33d865f0cfa120c27785cb1fd200c4364804100a606f410d800d02960ea418b838d000e034c76980f10ae202c4172854c808300f40de812f063201043f0824b0cf6017432d8659032a0d2c0004041863219f418c800d037a00f452c804104fe3e32020c195049500f618c8518806b12c40eb402580de009422e83ed008211e47bd8035000a021c04580ab1e7204ec85a84b51e16013c0b4800d01ea248c255855a806b0fb4054905303c1009622e83ed006a00f423c80a91ef60094043808b1e72092c08b403d80321edc0be8049011a00f2024c035015101060208053025e01ec2fd40418d3a0214029806b07da117420f80490cee02245af8a6b07aa17ec7c28095013a3be408c8d65095a01047ce406b810a10fc02985fa8093063c07e40478106011a01bc953065e2542015c12f05ed0036097802b001a01140f082390691003600686b30d561ac4015812f006e062c0c48049067e0d2412f83f90c760a041d290bd00d6379c549905e809300ac17d4037805601140f080dd0057003403186b10d6600ac52c80c2805700ac006806300a6003c2c78647057e12f2015c00d00c6)) (q (ReplayFast.packedGroup 6 0x14005800908ba04bc00080550572006c01185e10bda001c05284d5005e02bc03a820d12d5000600585ed000e003422480bf06de002422e8005000219ec040865f0432130415c40018012001400585ed000e0034224845d003e0024002800b08ba02fc0038c030002313c647800311ba027c00c400d801200142e4812f09de002c2f6806500221174007800d08be001c0018f010b7203ec1a7852f077e0c72008c00b00121174000400f801617240048005025e13bc006845d000e00b2005c00b0013001c1f780088017002c0188a870022002c007800505f6004c0008031000a0bec0638079002a0fec2fb815b0d9206d40258007025e01b40b580170036000c29181430352126c097896b163e0e641bb81150075005e01a8526802b17dc002801b050625aa008c00b008a00445c28013800a09142fb85c91f461f3c06a868b0506016a008c005006a02aa007c00b000e0014627800f0006001c0028c4f074201cc2de400f87ae235c0628b848017001c604800707e60002004c00706b60002003c011001211340048007002200147bd85ff07da11e2004c007000a17b412b8f7b009a11e2003c011025e001412a83c5000e0684143400780220f0c002825502d6001c1fd8009074e002c0558527077e003c00983fb002e0e1c0218015068a3ba41b1401786ca049c63c4015870e010c0f88344801f00440b583bf0a4e02ac1fd8007025e16442f185c9001e03241a280390039003e093838718f1002e0028034801300441e1800504aa05ac00380090fc217540078011000a00c41f68b2105f5002600883c3002a1f3c0b5800b07da002429180708013004400583ed078600140b58007001216442c7800f807a01ea004c00b008a0044159800b07da120c0b583d7000a086c036800f08ce2dfc001800900c20122007c011025e001c00583ed078600543e7809904ca019a005c01107f60f0c1e2812f020a003c07b802b002e0014008800708f2009418b80a51e72002a00bc0050022041400a825502d6148c48e4015800a095423685d5094d004600282b9000a005413d85ed002234ac334801705060102008c71d0021005e00280150fd209ea00ac007025e00442d5871d0e2a42d42d985ed0182172c0bd80d51dc6172c00283fb0bc6046c0748cdc8023001426040078052001c09780050022015414340118022001400a8d2b04aa25ac0064015806629f4003809b007e01341ea828d07f604bc0028373002900460198a7d000e026c01f806d009a04bc002826500220f541468ee300fe02ec03e83928023001401f823f00f2001c1328b6d0066026c036821b025e004403383c307f605ac1eb8f1d0906005c5578270802f00140018009002d004601983c3000a00fc11f8079000e09945b68a7d07f6026c036816b009a04bc1d3801101ae01fc010805708fe051c01a8fb6802f042c024401184ca2db409785ef006e10940088017071211dc072851d00de03240134011802202e423f816d059500de15881fb163a068a019c00500661c7401b82551df225ac00d4033809e00fc2c88033008d00fe01f80070426000201fc3f5000f00140038029007e09242b9871c807f0fb485582ad007d001e01485f7000e13540204047800a011a003c0050bee04bc3648665034203542e580510496001c59840518cca04bc0d080d50b96001433483ed0b661302014c0450051013e0028244806f1c542f684b309aa001401b40418b5e035201ec009021500de1cc80358006006a000c4d3001204bc2f780010bf6001402a8c5900350006269800100d100b660484ae805300140f0401f981212bc00d401d81c607ac7a2401580ba014419c801a800f3fbc0038ff1002a11e2007c0050566003c0f0401989b200dc199805e801b006c002c019003a0014006800909a6179c02e803d13050076002800d008200742c8823d04a10076002800d003e1f942e5801c803f010412080011f79007606a8f8c800b0104002800f015617842ef812f01fe007c2fb80890012013c658801d005201ac0168085010500a60738c20803b0104002800f003202ac0048cb1003a007c2fb844b01fe0c642f28127140a27940a08963122200a47e08c21184630a41f4841101a1001600c8005006a3d8c53e8059022a0e6418c8009010e074c4868a0f0dfa280a01ac0050032007c02983990012010412185f7063216e404b80fb03660b62002c041006a08f41cc85911da6001407987e5003204545b784d2806b00d406a801e806b0104123801900a6172c2d98c090069014e020805314fa3d8c19e811507320064043806880a7007c020833d022a112c18c805300ed02260c6802e810f16f45bd8b6e807f013401f4025804a0fd2042c5e10bbe0c9426a406f80de040a038c0ab034501be03782e700e101de6698076810703fc0768ceb0106241c1c188e481070dfc1be801c80f301e412540818cb619ea03ec011028901d603a829080f719f411b40798002065203bc00913b100560d9830d002901c616882e9197501be6898dd3059e040a035c06b0c523f72035c02d1232028c475405f865a254a02bcd2b00ae267a01ec06b0c4e0ccc01e8381026100f603583330c4e1b740378009007a245c0e0805f05823a5c4fc8a210cd204644ec804100a62fea01ec06f057e1a6c1eb806b0c4e00f415d8f3b00ca) (ReplayFast.packedGroup 0 0x18c000812f000a01542ef85e10036000c25b896a8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25285 : (runProg 6 (evenMask 217) (s25285,get4 s25285 0) p25285).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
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
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h44 h72 h76 h86 h88 h90 h96 h98 h102 h108 h116 h120 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s25285 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4028 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z939,(R Z5362 u86 86),Z939,Z939⟩,⟨(R Z1919 u102 102),(R Z6844 u98 98),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R u120 (R (R Z2911 u88 88) u116 116) 120) u128 128),(R (R Z7681 u44 44) u108 108),(R (R u120 (R (R Z2911 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2911 u88 88) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4408 u90 90),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1091 24),(R Z5990 u98 98),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2135,(R Z6993 u98 98),Z2135,Z2135⟩,⟨(R u63 Z3127 63),(R (R Z7808 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4782 u72 72),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1366 u31 31),(R Z6310 u98 98),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u38 Z2365 38),Z7146,(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3417⟩,⟨⟨Z717,(R Z5075 u86 86),Z717,Z717⟩,⟨(R u32 Z1513 32),(R (R Z6634 u44 44) u108 108),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u49 Z2545 49),Z7296,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4104 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z974,(R Z5404 u86 86),Z974,Z974⟩,⟨(R u38 Z1937 38),(R Z6891 u98 98),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2965,(R (R Z7723 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u38 Z263 38),Z4572,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u24 Z1185 24),(R Z6062 u98 98),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2181,(R (R Z7017 u44 44) u108 108),Z2181,Z2181⟩,⟨Z3198,(R (R (R Z7843 u44 44) u108 108) u116 116),Z3198,Z3198⟩⟩,⟨⟨Z579,(R Z4805 u72 72),Z579,Z579⟩,⟨(R u32 Z1399 32),Z6426,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2397,(R Z7185 u116 116),Z2397,Z2397⟩,Z3467⟩,⟨⟨(R u79 Z746 79),Z5174,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z6702 u116 116),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u49 Z2610 49),Z7435,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4184,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1004,(R Z5519 u90 90),Z1004,Z1004⟩,⟨Z2010,Z6915,Z2010,Z2010⟩,⟨Z3012,(R Z7747 u98 98),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z346 79),Z4704,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1282 u90 90),Z6134,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2241,(R Z7043 u98 98),Z2241,Z2241⟩,(R Z3229 u128 128)⟩,⟨⟨(R u79 Z656 79),(R Z4885 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z6496 u98 98),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2478,Z7231,Z2478,Z2478⟩,Z3561⟩,⟨⟨(R u15 Z763 15),Z5276,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1789,Z6747,Z1789,Z1789⟩,⟨(R u49 Z2713 49),(R (R Z7583 u44 44) u108 108),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3843⟩⟩,⟨⟨⟨Z160,(R Z4296 u86 86),Z160,Z160⟩,⟨(R Z1072 u86 86),Z5773,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u120 Z2073 120),Z6971,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u127 Z3056 127),(R Z7768 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4752 u72 72) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1300,Z6210,Z1300,Z1300⟩,⟨Z2348,(R (R Z7113 u44 44) u108 108),Z2348,Z2348⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z697,(R (R Z4942 u76 76) u86 86),Z697,Z697⟩,⟨Z1492,(R Z6562 u98 98),Z1492,Z1492⟩,⟨(R u113 Z2526 113),(R Z7256 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3618⟩,⟨⟨Z864,(R (R Z5328 u86 86) u90 90),Z864,Z864⟩,⟨Z1825,(R Z6808 u98 98),Z1825,Z1825⟩,⟨(R u120 Z2790 120),Z7641,(R u120 Z2790 120),(R u120 Z2790 120)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4048 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z949,(R Z5377 u86 86),Z949,Z949⟩,⟨(R u38 Z1925 38),(R (R Z6851 u44 44) u108 108),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2930 49),(R (R Z7694 u98 98) u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4444,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1129,(R (R Z6010 u44 44) u108 108),Z1129,Z1129⟩,⟨Z2143,(R Z6997 u98 98),Z2143,Z2143⟩,⟨(R u127 Z3152 127),Z7813,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4786 u72 72) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1375,Z6326,Z1375,Z1375⟩,⟨Z2375,(R (R Z7158 u44 44) u108 108),Z2375,Z2375⟩,Z3433⟩,⟨⟨Z721,(R Z5081 u86 86),Z721,Z721⟩,⟨Z1517,Z6660,Z1517,Z1517⟩,⟨(R u49 Z2549 49),(R Z7340 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4126 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z979,(R Z5417 u86 86),Z979,Z979⟩,⟨(R u38 Z1942 38),(R Z6898 u116 116),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2981,Z7728,Z2981,Z2981⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z4636,(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R u32 (R u24 Z1196 24) 32),(R (R Z6084 u44 44) u108 108),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨(R Z2187 u98 98),(R (R Z7022 u44 44) u108 108),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3203,(R (R (R Z7847 u44 44) u108 108) u116 116),Z3203,Z3203⟩⟩,⟨⟨(R Z589 u44 44),(R Z4809 u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1404,(R Z6438 u116 116),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7199 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3493⟩,⟨⟨(R u79 Z750 79),(R (R Z5194 u86 86) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6713,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),(R Z7446 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4228,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5531 u90 90),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2029,(R (R Z6927 u44 44) u108 108),Z2029,Z2029⟩,⟨(R Z3016 u90 90),(R Z7752 u98 98),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u24 Z365 24),Z4732,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1287,(R (R Z6150 u44 44) u108 108),Z1287,Z1287⟩,⟨Z2318,Z7052,Z2318,Z2318⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z660 79),(R Z4897 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z6516 u44 44) u108 108),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R Z2504 u128 128),(R Z7238 u98 98),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3575⟩,⟨⟨(R u15 Z767 15),(R (R Z5313 u86 86) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1808,Z6752,Z1808,Z1808⟩,⟨(R u113 Z2732 113),(R Z7596 u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3854⟩⟩,⟨⟨⟨Z167,(R Z4308 u86 86),Z167,Z167⟩,⟨(R u24 Z1078 24),Z5853,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2107,(R Z6979 u116 116),Z2107,Z2107⟩,⟨(R u127 Z3063 127),(R (R Z7782 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z459,(R Z4761 u72 72),Z459,Z459⟩,⟨Z1304,Z6220,Z1304,Z1304⟩,⟨Z2352,Z7122,Z2352,Z2352⟩,Z3317⟩,⟨⟨Z705,(R (R Z4951 u76 76) u86 86),Z705,Z705⟩,⟨Z1497,(R (R Z6582 u44 44) u108 108),Z1497,Z1497⟩,⟨(R u113 Z2530 113),Z7266,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3633⟩,⟨⟨Z886,(R (R Z5335 u86 86) u90 90),Z886,Z886⟩,⟨Z1834,(R (R Z6824 u44 44) u108 108),Z1834,Z1834⟩,⟨(R u127 (R u120 Z2834 120) 127),(R (R (R Z7647 u44 44) u98 98) u108 108),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4068 u76 76) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z964,(R Z5390 u86 86),Z964,Z964⟩,⟨(R u38 Z1929 38),Z6868,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2946 113),(R Z7702 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4468,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1168,Z6028,Z1168,Z1168⟩,⟨Z2153,Z7007,Z2153,Z2153⟩,⟨(R u127 Z3163 127),(R (R Z7823 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4792 u72 72) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1389,Z6346,Z1389,Z1389⟩,⟨Z2381,(R (R (R Z7164 u44 44) u108 108) u116 116),Z2381,Z2381⟩,Z3452⟩,⟨⟨(R u15 Z727 15),(R Z5086 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R Z6676 u44 44) u108 108),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2574 113),(R (R (R Z7357 u44 44) u98 98) u108 108),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4140,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z983 24),Z5436,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1977,Z6904,Z1977,Z1977⟩,⟨Z2991,(R (R (R Z7736 u44 44) u98 98) u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u15 Z308 15),Z4656,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1236,Z6098,Z1236,Z1236⟩,⟨(R Z2214 u44 44),(R (R Z7029 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3220⟩,⟨⟨(R u15 Z620 15),(R (R Z4816 u72 72) u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1408,Z6450,Z1408,Z1408⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7217 u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3500⟩,⟨⟨(R u79 Z754 79),(R Z5202 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6720,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2668 u56 56),(R Z7471 u116 116),(R Z2668 u56 56),(R Z2668 u56 56)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4260 u86 86) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1038,(R Z5565 u90 90),Z1038,Z1038⟩,⟨(R u38 Z2034 38),(R Z6936 u98 98),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u63 Z3023 63),(R Z7758 u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z375,(R (R Z4736 u72 72) u76 76),Z375,Z375⟩,⟨Z1292,Z6162,Z1292,Z1292⟩,⟨Z2328,(R Z7097 u98 98),Z2328,Z2328⟩,(R u127 Z3258 127)⟩,⟨⟨Z683,(R (R Z4907 u76 76) u90 90),Z683,Z683⟩,⟨Z1465,(R Z6536 u98 98),Z1465,Z1465⟩,⟨(R u49 Z2511 49),(R Z7245 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5319 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1814,(R (R Z6759 u44 44) u108 108),Z1814,Z1814⟩,⟨(R u113 Z2743 113),(R (R (R Z7624 u44 44) u108 108) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4368,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1082,Z5951,Z1082,Z1082⟩,⟨Z2113,Z6983,Z2113,Z2113⟩,⟨(R Z3094 u44 44),Z7793,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z478,(R (R Z4770 u72 72) u90 90),Z478,Z478⟩,⟨Z1308,(R Z6256 u98 98),Z1308,Z1308⟩,⟨(R u38 Z2356 38),Z7127,(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3326⟩,⟨⟨Z709,(R (R Z4977 u76 76) u90 90),Z709,Z709⟩,⟨(R u32 Z1502 32),Z6598,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u113 Z2535 113),Z7277,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3642⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z5342 u86 86),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R (R Z1867 u98 98) u116 116),Z6830,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u127 Z2847 127),(R (R Z7662 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R (R Z3986 u72 72) u86 86)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4092 u76 76),Z35,Z35⟩,⟨Z969,(R Z5398 u86 86),Z969,Z969⟩,⟨(R u38 Z1933 38),(R (R Z6877 u44 44) u108 108),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2955 113),Z7710,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z244,Z4496,Z244,Z244⟩,⟨(R Z1179 u88 88),Z6042,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2162 u44 44),Z7012,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3175,(R (R Z7833 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4797 u72 72) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1394,(R Z6410 u98 98),Z1394,Z1394⟩,⟨Z2390,Z7176,Z2390,Z2390⟩,Z3458⟩,⟨⟨(R u79 Z742 79),(R Z5103 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R Z6686 u44 44) u108 108),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2596 49),Z7423,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4164,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z988 24),Z5499,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2002,Z6909,Z2002,Z2002⟩,⟨Z3002,(R Z7742 u98 98),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z340 79),Z4676,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1260,Z6118,Z1260,Z1260⟩,⟨(R Z2236 u108 108),Z7036,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R Z3224 u128 128)⟩,⟨⟨(R u79 Z645 79),(R Z4836 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u32 Z1413 32),(R (R Z6474 u44 44) u108 108),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2454,Z7226,Z2454,Z2454⟩,Z3547⟩,⟨⟨(R u15 Z759 15),Z5212,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1765,Z6735,Z1765,Z1765⟩,⟨(R Z2672 u56 56),(R Z7486 u116 116),(R Z2672 u56 56),(R Z2672 u56 56)⟩,Z3800⟩⟩,⟨⟨⟨Z141,(R Z4276 u86 86),Z141,Z141⟩,⟨Z1063,Z5591,Z1063,Z1063⟩,⟨(R u38 Z2045 38),Z6944,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z3045 127),(R (R (R Z7762 u44 44) u98 98) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4744 u72 72) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1296,(R Z6194 u98 98),Z1296,Z1296⟩,⟨Z2343,Z7106,Z2343,Z2343⟩,(R u127 Z3262 127)⟩,⟨⟨Z693,(R Z4935 u76 76),Z693,Z693⟩,⟨Z1480,(R Z6548 u98 98),Z1480,Z1480⟩,⟨(R u49 Z2521 49),(R (R (R Z7252 u44 44) u98 98) u108 108),(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3613⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5323 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1819,(R (R Z6774 u44 44) u108 108),Z1819,Z1819⟩,⟨(R u38 Z2761 38),Z7634,(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R Z4395 u90 90),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u24 Z1087 24),Z5970,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2130,Z6988,Z2130,Z2130⟩,⟨(R (R Z3119 u116 116) u128 128),Z7801,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z503,(R Z4777 u72 72),Z503,Z503⟩,⟨Z1343,Z6280,Z1343,Z1343⟩,⟨Z2360,(R Z7133 u98 98),Z2360,Z2360⟩,Z3359⟩,⟨⟨Z713,(R Z5040 u76 76),Z713,Z713⟩,⟨Z1508,Z6616,Z1508,Z1508⟩,⟨Z2541,(R (R Z7285 u44 44) u108 108),Z2541,Z2541⟩,Z3683⟩,⟨⟨Z917,(R Z5348 u86 86),Z917,Z917⟩,⟨(R u38 Z1874 38),(R Z6839 u98 98),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R (R u120 (R Z2906 u116 116) 120) u128 128),Z7677,(R (R u120 (R Z2906 u116 116) 120) u128 128),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,(R (R Z3996 u72 72) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4032 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z940,(R Z5374 u86 86),Z940,Z940⟩,⟨(R Z1920 u102 102),(R (R Z6845 u98 98) u116 116),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2912,(R Z7689 u98 98),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z211 1),(R Z4420 u90 90),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u24 Z1092 24),(R Z5992 u98 98),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2136,(R Z6994 u98 98),Z2136,Z2136⟩,⟨(R u63 Z3128 63),(R (R (R Z7809 u44 44) u108 108) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4783 u72 72),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1369,(R Z6312 u98 98),Z1369,Z1369⟩,⟨(R u38 Z2366 38),(R (R Z7147 u44 44) u108 108),(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3418⟩,⟨⟨Z718,(R Z5076 u86 86),Z718,Z718⟩,⟨(R u32 Z1514 32),(R (R Z6636 u44 44) u108 108),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2546 49),Z7305,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4108 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z975 24),(R Z5408 u86 86),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u38 Z1939 38),Z6893,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2966,(R (R (R Z7724 u44 44) u108 108) u116 116),Z2966,Z2966⟩⟩,⟨⟨(R u38 Z267 38),Z4576,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u32 (R u24 Z1187 24) 32),Z6066,(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨(R (R Z2183 u98 98) u108 108),Z7018,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3199,(R (R Z7844 u44 44) u108 108),Z3199,Z3199⟩⟩,⟨⟨Z586,(R Z4806 u72 72),Z586,Z586⟩,⟨(R u32 Z1400 32),(R (R Z6430 u44 44) u108 108),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2398 u102 102),Z7190,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3488⟩,⟨⟨(R u79 Z747 79),Z5177,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z6706 u116 116),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2632 113),(R (R Z7439 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4188,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1010,(R Z5522 u90 90),Z1010,Z1010⟩,⟨Z2024,Z6916,Z2024,Z2024⟩,⟨(R Z3013 u90 90),(R (R (R Z7749 u44 44) u98 98) u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z349 u72 72),Z4708,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1283 u90 90),Z6138,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2295,Z7044,Z2295,Z2295⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z657 79),(R Z4887 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6498,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2479 u44 44),(R (R Z7233 u44 44) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3564⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5296,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1796,Z6748,Z1796,Z1796⟩,⟨(R u49 Z2719 49),Z7587,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3847⟩⟩,⟨⟨⟨Z161,(R Z4298 u86 86),Z161,Z161⟩,⟨(R Z1074 u86 86),Z5788,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z6972 u98 98),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u127 Z3057 127),(R (R Z7777 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4753 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1301,(R (R Z6214 u44 44) u108 108),Z1301,Z1301⟩,⟨Z2349,Z7117,Z2349,Z2349⟩,(R u63 Z3270 63)⟩,⟨⟨Z702,(R (R Z4945 u76 76) u86 86),Z702,Z702⟩,⟨Z1494,(R Z6566 u98 98),Z1494,Z1494⟩,⟨(R u113 Z2527 113),(R (R Z7260 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3619⟩,⟨⟨Z875,(R (R Z5330 u86 86) u90 90),Z875,Z875⟩,⟨Z1828,(R (R Z6813 u44 44) u108 108),Z1828,Z1828⟩,⟨(R (R Z2804 u86 86) u102 102),Z7642,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4052 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z950,(R Z5378 u86 86),Z950,Z950⟩,⟨(R u38 Z1926 38),(R Z6853 u116 116),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u49 Z2932 49),(R Z7695 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4452,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1130 24),(R (R Z6012 u44 44) u108 108),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2144,(R Z6999 u98 98),Z2144,Z2144⟩,⟨(R u127 Z3153 127),Z7814,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4787 u72 72) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1376,(R (R Z6330 u44 44) u108 108),Z1376,Z1376⟩,⟨Z2377,Z7159,Z2377,Z2377⟩,Z3434⟩,⟨⟨Z722,(R Z5082 u86 86),Z722,Z722⟩,⟨Z1519,(R Z6662 u116 116),Z1519,Z1519⟩,⟨(R u49 Z2550 49),(R Z7343 u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4128 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z980,(R Z5419 u90 90),Z980,Z980⟩,⟨(R u38 Z1943 38),Z6899,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2984,Z7729,Z2984,Z2984⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z4644,(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z6086,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨(R (R Z2188 u98 98) u108 108),Z7026,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3208,(R (R Z7848 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R Z590 u44 44),(R Z4811 u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u32 Z1405 32),Z6442,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7200,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3495⟩,⟨⟨(R u79 Z751 79),(R Z5195 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6714,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),(R (R (R Z7448 u44 44) u98 98) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4254 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z5544 u90 90),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2030,Z6930,Z2030,Z2030⟩,⟨(R Z3017 u90 90),(R Z7753 u98 98),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u24 Z367 24),(R (R Z4733 u72 72) u76 76),(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1289,(R (R Z6152 u44 44) u108 108),Z1289,Z1289⟩,⟨Z2319,Z7071,Z2319,Z2319⟩,(R u127 Z3254 127)⟩,⟨⟨Z671,(R Z4899 u72 72),Z671,Z671⟩,⟨Z1447,(R Z6522 u116 116),Z1447,Z1447⟩,⟨(R (R Z2505 u108 108) u128 128),Z7241,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3578⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5314 u86 86),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1809,Z6753,Z1809,Z1809⟩,⟨(R u113 Z2733 113),(R (R Z7600 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3860⟩⟩,⟨⟨⟨Z177,Z4340,Z177,Z177⟩,⟨(R u24 Z1079 24),Z5879,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2108,Z6980,Z2108,Z2108⟩,⟨Z3068,(R (R Z7787 u44 44) u108 108),Z3068,Z3068⟩⟩,⟨⟨Z471,(R Z4766 u72 72),Z471,Z471⟩,⟨Z1305,(R Z6222 u116 116),Z1305,Z1305⟩,⟨(R u38 Z2353 38),(R (R Z7123 u44 44) u108 108),(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3318⟩,⟨⟨Z706,(R (R Z4966 u76 76) u90 90),Z706,Z706⟩,⟨Z1499,(R (R Z6584 u44 44) u108 108),Z1499,Z1499⟩,⟨(R u113 Z2531 113),(R (R Z7267 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3637⟩,⟨⟨Z887,(R (R Z5336 u86 86) u90 90),Z887,Z887⟩,⟨Z1837,(R Z6826 u116 116),Z1837,Z1837⟩,⟨(R u127 (R u120 Z2837 120) 127),(R Z7651 u98 98),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩,(R (R Z3976 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4072 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z965,(R Z5393 u86 86),Z965,Z965⟩,⟨(R u38 Z1930 38),Z6870,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2947 113),Z7706,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4476,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1174,Z6030,Z1174,Z1174⟩,⟨Z2154,Z7009,Z2154,Z2154⟩,⟨(R u127 Z3164 127),(R (R (R Z7824 u44 44) u108 108) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4793 u72 72) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1390,Z6348,Z1390,Z1390⟩,⟨Z2384,(R (R Z7166 u44 44) u108 108),Z2384,Z2384⟩,Z3454⟩,⟨⟨(R u15 Z731 15),(R Z5087 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z6678 u44 44) u108 108) u116 116),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2576 113),(R (R (R Z7389 u44 44) u108 108) u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4144,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z985,Z5441,Z985,Z985⟩,⟨Z1978,Z6905,Z1978,Z1978⟩,⟨Z2992,(R (R Z7738 u98 98) u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z309 15),Z4660,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1247,Z6100,Z1247,Z1247⟩,⟨Z2229,(R (R Z7030 u44 44) u108 108),Z2229,Z2229⟩,Z3221⟩,⟨⟨(R u15 Z621 15),(R (R Z4819 u72 72) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1410,(R Z6454 u98 98),Z1410,Z1410⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7218,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3505⟩,⟨⟨(R u79 Z755 79),(R Z5204 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6726 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2669 u56 56),(R (R (R Z7480 u44 44) u108 108) u116 116),(R Z2669 u56 56),(R Z2669 u56 56)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4264 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1044,(R Z5568 u90 90),Z1044,Z1044⟩,⟨Z2039,Z6937,Z2039,Z2039⟩,⟨(R u63 Z3024 63),(R (R (R Z7759 u44 44) u98 98) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z406,(R (R (R Z4737 u72 72) u76 76) u90 90),Z406,Z406⟩,⟨Z1293,Z6166,Z1293,Z1293⟩,⟨Z2330,Z7098,Z2330,Z2330⟩,(R u127 Z3259 127)⟩,⟨⟨Z688,(R Z4919 u76 76),Z688,Z688⟩,⟨(R Z1470 u31 31),(R Z6538 u98 98),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2514 49),Z7247,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3593⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5320 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1815,(R Z6761 u116 116),Z1815,Z1815⟩,⟨(R u113 Z2744 113),(R (R Z7626 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3866⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4372 u90 90),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1083,Z5954,Z1083,Z1083⟩,⟨Z2115,Z6984,Z2115,Z2115⟩,⟨(R Z3096 u44 44),(R Z7795 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z483,(R Z4771 u72 72),Z483,Z483⟩,⟨Z1311,Z6264,Z1311,Z1311⟩,⟨(R u38 Z2357 38),(R Z7129 u98 98),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3327⟩,⟨⟨Z710,(R Z4989 u76 76),Z710,Z710⟩,⟨(R u32 Z1503 32),Z6608,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2536 113),(R (R Z7278 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3649⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R Z5345 u86 86),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R Z6834 u44 44) u108 108),(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R (R Z1868 u98 98) u108 108) u116 116)⟩,⟨(R u127 Z2850 127),(R (R Z7668 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R (R Z3988 u72 72) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4096 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z970,(R Z5399 u86 86),Z970,Z970⟩,⟨(R u38 Z1934 38),Z6884,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2956 113),Z7711,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z247,Z4500,Z247,Z247⟩,⟨(R Z1180 u88 88),Z6050,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2168,Z7014,Z2168,Z2168⟩,⟨Z3177,(R (R (R Z7834 u44 44) u108 108) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4798 u72 72) u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u32 Z1395 32),Z6414,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2393,Z7177,Z2393,Z2393⟩,Z3460⟩,⟨⟨(R u79 Z743 79),(R Z5108 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6688 u44 44) u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),(R (R Z7429 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3739⟩⟩,⟨⟨⟨Z88,Z4168,Z88,Z88⟩,⟨(R u24 Z989 24),Z5502,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2004,(R (R Z6912 u44 44) u108 108),Z2004,Z2004⟩,⟨Z3003,(R (R (R Z7743 u44 44) u98 98) u108 108),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z341 79),Z4680,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1261,Z6126,Z1261,Z1261⟩,⟨(R Z2237 u108 108),Z7040,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R Z3225 u128 128)⟩,⟨⟨(R u79 Z646 79),(R Z4861 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1414,(R (R Z6476 u44 44) u108 108),Z1414,Z1414⟩,⟨(R Z2475 u44 44),Z7227,(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3553⟩,⟨⟨(R u15 Z760 15),(R Z5228 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1770,(R Z6738 u98 98),Z1770,Z1770⟩,⟨(R Z2673 u56 56),Z7567,(R Z2673 u56 56),(R Z2673 u56 56)⟩,Z3823⟩⟩,⟨⟨⟨Z152,(R Z4284 u86 86),Z152,Z152⟩,⟨Z1064,Z5634,Z1064,Z1064⟩,⟨Z2048,Z6960,Z2048,Z2048⟩,⟨(R u127 Z3049 127),(R Z7764 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4747 u72 72) u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1297,(R Z6196 u98 98),Z1297,Z1297⟩,⟨Z2344,Z7107,Z2344,Z2344⟩,(R (R u127 Z3263 127) u128 128)⟩,⟨⟨Z694,(R (R Z4937 u76 76) u86 86),Z694,Z694⟩,⟨Z1481,(R (R (R Z6550 u44 44) u98 98) u108 108),Z1481,Z1481⟩,⟨(R u49 Z2522 49),(R Z7253 u98 98),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3614⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5325 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1821,(R Z6776 u116 116),Z1821,Z1821⟩,⟨Z2762,Z7636,Z2762,Z2762⟩,Z3875⟩⟩,⟨⟨⟨Z194,(R Z4396 u90 90),Z194,Z194⟩,⟨(R u24 Z1088 24),Z5978,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2131,(R Z6989 u116 116),Z2131,Z2131⟩,⟨(R (R (R Z3122 u108 108) u116 116) u128 128),Z7804,(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R (R Z3122 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4778 u72 72),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1355,Z6292,Z1355,Z1355⟩,⟨(R u38 Z2362 38),(R Z7136 u98 98),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3395⟩,⟨⟨Z714,(R Z5057 u86 86),Z714,Z714⟩,⟨Z1510,Z6622,Z1510,Z1510⟩,⟨(R u49 Z2542 49),(R (R Z7286 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3684⟩,⟨⟨Z922,(R Z5350 u86 86),Z922,Z922⟩,⟨(R u38 Z1879 38),(R Z6841 u98 98),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R u120 (R (R Z2907 u88 88) u116 116) 120) u128 128),(R (R Z7678 u44 44) u108 108),(R (R u120 (R (R Z2907 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2907 u88 88) u116 116) 120) u128 128)⟩,(R Z4012 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4036 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,(R Z5375 u86 86),Z941,Z941⟩,⟨(R Z1922 u102 102),(R Z6847 u98 98),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2920 49),(R (R (R Z7692 u44 44) u98 98) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z213 1),Z4432,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1093,Z5994,Z1093,Z1093⟩,⟨Z2141,(R Z6995 u98 98),Z2141,Z2141⟩,⟨(R u63 Z3140 63),(R (R Z7810 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4784 u72 72) u86 86),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1370,Z6314,Z1370,Z1370⟩,⟨Z2367,Z7148,Z2367,Z2367⟩,Z3420⟩,⟨⟨Z719,(R Z5078 u86 86),Z719,Z719⟩,⟨(R u32 Z1515 32),(R (R Z6654 u44 44) u108 108),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2547 49),(R (R Z7327 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4116 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z976 24),(R Z5413 u86 86),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u38 Z1940 38),Z6895,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2977,(R (R Z7725 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4624,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u32 (R u24 Z1190 24) 32),Z6078,(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨(R (R Z2184 u98 98) u108 108),Z7020,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z3200,(R (R Z7845 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R Z587 u44 44),(R Z4807 u72 72),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u32 Z1401 32),(R (R Z6432 u44 44) u108 108),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2399 u102 102),Z7193,(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3489⟩,⟨⟨(R u79 Z748 79),Z5189,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1659,Z6710,Z1659,Z1659⟩,⟨(R u113 Z2633 113),(R Z7441 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4190 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z5525 u90 90),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2025,Z6917,Z2025,Z2025⟩,⟨(R Z3014 u90 90),(R Z7750 u98 98),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u24 Z356 24),Z4716,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1285 u90 90),Z6142,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2300,(R (R Z7048 u44 44) u108 108),Z2300,Z2300⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z658 79),(R Z4888 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6504,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z7235 u116 116),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3566⟩,⟨⟨(R u15 Z765 15),Z5297,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1799,Z6749,Z1799,Z1799⟩,⟨(R u113 Z2727 113),(R (R (R Z7592 u44 44) u98 98) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3848⟩⟩,⟨⟨⟨Z164,(R Z4300 u86 86),Z164,Z164⟩,⟨Z1075,Z5848,Z1075,Z1075⟩,⟨Z2083,Z6973,Z2083,Z2083⟩,⟨(R u127 Z3061 127),(R Z7779 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4754 u72 72) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1302,(R (R Z6216 u44 44) u108 108),Z1302,Z1302⟩,⟨(R u38 Z2350 38),(R Z7118 u98 98),(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z703,(R (R Z4947 u76 76) u86 86),Z703,Z703⟩,⟨Z1495,(R Z6568 u98 98),Z1495,Z1495⟩,⟨(R u113 Z2528 113),Z7263,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3620⟩,⟨⟨Z881,(R (R Z5333 u86 86) u90 90),Z881,Z881⟩,⟨Z1830,Z6817,Z1830,Z1830⟩,⟨Z2806,(R Z7645 u98 98),Z2806,Z2806⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4056 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z952,(R Z5380 u86 86),Z952,Z952⟩,⟨(R u38 Z1927 38),(R (R Z6864 u44 44) u108 108),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2940 113),(R Z7696 u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4456,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1133 24),(R Z6018 u116 116),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2145,(R Z7000 u98 98),Z2145,Z2145⟩,⟨(R u127 Z3154 127),Z7817,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4789 u72 72) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1382,Z6334,Z1382,Z1382⟩,⟨Z2378,Z7162,Z2378,Z2378⟩,Z3437⟩,⟨⟨Z723,(R Z5083 u86 86),Z723,Z723⟩,⟨Z1525,Z6670,Z1525,Z1525⟩,⟨(R u49 Z2551 49),(R (R Z7348 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4132,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z981 24),(R Z5424 u90 90),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u38 Z1944 38),Z6900,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2989,(R Z7730 u116 116),Z2989,Z2989⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4648,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R u24 Z1205 24) u56 56),(R Z6090 u116 116),(R (R u24 Z1205 24) u56 56),(R (R u24 Z1205 24) u56 56)⟩,⟨Z2189,(R (R Z7027 u44 44) u108 108),Z2189,Z2189⟩,⟨Z3211,(R Z7850 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R Z591 u44 44),(R Z4812 u72 72),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u32 Z1406 32),Z6444,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7215,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3496⟩,⟨⟨(R u79 Z752 79),(R Z5198 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6716,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2645 u116 116),(R Z7451 u98 98),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4256 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1025,(R Z5550 u90 90),Z1025,Z1025⟩,⟨(R u38 Z2031 38),Z6934,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z3018,(R (R (R Z7754 u44 44) u98 98) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4734 u72 72) u76 76),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1290,Z6154,Z1290,Z1290⟩,⟨Z2326,Z7095,Z2326,Z2326⟩,(R u127 Z3256 127)⟩,⟨⟨Z676,(R Z4900 u72 72),Z676,Z676⟩,⟨Z1452,Z6530,Z1452,Z1452⟩,⟨(R u49 Z2509 49),(R (R Z7243 u44 44) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3579⟩,⟨⟨(R u79 Z788 79),(R Z5315 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1812,(R Z6754 u98 98),Z1812,Z1812⟩,⟨(R u113 Z2738 113),Z7604,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3861⟩⟩,⟨⟨⟨Z183,Z4344,Z183,Z183⟩,⟨(R u24 Z1080 24),(R (R Z5935 u44 44) u108 108),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2110,Z6981,Z2110,Z2110⟩,⟨Z3071,(R (R (R Z7788 u44 44) u108 108) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z472,(R (R Z4768 u72 72) u86 86),Z472,Z472⟩,⟨Z1306,Z6230,Z1306,Z1306⟩,⟨Z2354,Z7124,Z2354,Z2354⟩,Z3320⟩,⟨⟨Z707,(R (R Z4969 u76 76) u90 90),Z707,Z707⟩,⟨Z1500,Z6588,Z1500,Z1500⟩,⟨(R u113 Z2532 113),Z7268,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3639⟩,⟨⟨Z888,(R (R Z5338 u86 86) u90 90),Z888,Z888⟩,⟨Z1851,Z6828,Z1851,Z1851⟩,⟨(R u127 (R u120 Z2840 120) 127),(R (R Z7655 u44 44) u108 108),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩,(R Z3980 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4076 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z966,(R Z5395 u86 86),Z966,Z966⟩,⟨(R u38 Z1931 38),Z6873,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2952 113),(R (R Z7707 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4484,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1176 u88 88),Z6034,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2155,Z7010,Z2155,Z2155⟩,⟨(R u127 Z3165 127),(R (R Z7826 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4794 u72 72) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1392,Z6402,Z1392,Z1392⟩,⟨Z2386,Z7169,Z2386,Z2386⟩,Z3455⟩,⟨⟨(R u15 Z735 15),(R Z5088 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R (R Z6680 u44 44) u108 108) u116 116),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R (R Z2593 u98 98) u116 116),(R (R Z7391 u44 44) u108 108),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4152,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z986,Z5484,Z986,Z986⟩,⟨Z1999,(R Z6907 u98 98),Z1999,Z1999⟩,⟨Z2994,(R Z7740 u98 98),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z314 15),Z4668,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1248,Z6102,Z1248,Z1248⟩,⟨Z2230,Z7032,Z2230,Z2230⟩,Z3222⟩,⟨⟨(R u15 Z622 15),(R (R Z4822 u72 72) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u32 Z1411 32),Z6458,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7222 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3517⟩,⟨⟨(R u79 Z757 79),(R Z5206 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1723 38),Z6729,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2670 u56 56),(R (R Z7481 u44 44) u108 108),(R Z2670 u56 56),(R Z2670 u56 56)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4268 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1046,(R Z5571 u90 90),Z1046,Z1046⟩,⟨(R u38 Z2041 38),(R (R Z6941 u44 44) u108 108),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u63 Z3025 63),(R (R (R (R Z7760 u44 44) u98 98) u108 108) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4738 u72 72) u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1294,Z6174,Z1294,Z1294⟩,⟨Z2331,(R (R Z7102 u44 44) u108 108),Z2331,Z2331⟩,(R u127 Z3260 127)⟩,⟨⟨Z690,(R (R Z4921 u76 76) u86 86),Z690,Z690⟩,⟨(R Z1471 u31 31),(R Z6540 u98 98),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2515 49),(R Z7249 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3596⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5321 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1817,Z6762,Z1817,Z1817⟩,⟨(R u113 Z2745 113),(R Z7631 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3868⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z4376 u90 90),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1085,Z5958,Z1085,Z1085⟩,⟨Z2116,Z6986,Z2116,Z2116⟩,⟨Z3101,(R (R Z7798 u44 44) u108 108),Z3101,Z3101⟩⟩,⟨⟨Z484,(R Z4774 u72 72),Z484,Z484⟩,⟨Z1314,(R (R Z6274 u44 44) u108 108),Z1314,Z1314⟩,⟨Z2358,(R Z7131 u98 98),Z2358,Z2358⟩,Z3351⟩,⟨⟨Z711,(R Z5019 u76 76),Z711,Z711⟩,⟨(R u32 Z1504 32),(R (R Z6610 u44 44) u108 108),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2537 113),(R (R Z7283 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3672⟩,⟨⟨(R Z914 u90 90),(R Z5346 u86 86),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R (R (R Z1870 u98 98) u108 108) u116 116),(R Z6836 u116 116),(R (R (R Z1870 u98 98) u108 108) u116 116),(R (R (R Z1870 u98 98) u108 108) u116 116)⟩,⟨(R u127 Z2852 127),Z7672,(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z3990 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4098 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z971 24),(R Z5401 u86 86),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u38 Z1935 38),Z6889,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2958 113),Z7717,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u38 Z256 38),Z4512,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1181,Z6054,Z1181,Z1181⟩,⟨Z2169,Z7015,Z2169,Z2169⟩,⟨Z3188,(R (R Z7836 u44 44) u108 108),Z3188,Z3188⟩⟩,⟨⟨Z567,(R (R Z4799 u72 72) u90 90),Z567,Z567⟩,⟨Z1397,Z6418,Z1397,Z1397⟩,⟨(R Z2395 u102 102),(R Z7178 u98 98),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3462⟩,⟨⟨(R u79 Z744 79),(R Z5114 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6690 u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),Z7432,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4172,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z998,(R Z5509 u90 90),Z998,Z998⟩,⟨Z2007,Z6913,Z2007,Z2007⟩,⟨Z3005,(R Z7744 u98 98),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z343 79),Z4692,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1273,(R Z6130 u98 98),Z1273,Z1273⟩,⟨(R Z2238 u108 108),Z7041,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R Z3226 u128 128)⟩,⟨⟨(R u79 Z647 79),(R Z4876 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1429,(R Z6482 u116 116),Z1429,Z1429⟩,⟨(R Z2476 u44 44),(R Z7228 u98 98),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3555⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5245,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1786,Z6742,Z1786,Z1786⟩,⟨Z2700,(R (R Z7573 u44 44) u108 108),Z2700,Z2700⟩,Z3830⟩⟩,⟨⟨⟨Z158,(R Z4288 u86 86),Z158,Z158⟩,⟨(R Z1070 u86 86),Z5688,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u120 Z2062 120),(R Z6961 u98 98),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u127 Z3050 127),(R Z7765 u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4749 u72 72) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1298,Z6202,Z1298,Z1298⟩,⟨Z2345,(R Z7108 u98 98),Z2345,Z2345⟩,(R u63 Z3265 63)⟩,⟨⟨Z695,(R (R (R Z4938 u76 76) u86 86) u90 90),Z695,Z695⟩,⟨Z1482,(R (R (R Z6552 u44 44) u98 98) u108 108),Z1482,Z1482⟩,⟨(R u49 Z2524 49),(R (R Z7254 u98 98) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3615⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5326 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1822,Z6782,Z1822,Z1822⟩,⟨(R u38 Z2773 38),(R (R Z7638 u44 44) u108 108),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4400 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1089 24),Z5982,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2133,Z6990,Z2133,Z2133⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),Z7806,(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4779 u72 72),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1356,Z6298,Z1356,Z1356⟩,⟨(R u38 Z2363 38),(R (R Z7140 u44 44) u108 108),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3397⟩,⟨⟨Z715,(R Z5073 u86 86),Z715,Z715⟩,⟨(R u32 Z1511 32),Z6626,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u49 Z2543 49),(R Z7290 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3686⟩,⟨⟨Z934,(R Z5351 u86 86),Z934,Z934⟩,⟨Z1911,(R Z6842 u98 98),Z1911,Z1911⟩,⟨(R (R u120 (R Z2909 u88 88) 120) u128 128),(R (R (R Z7679 u44 44) u108 108) u116 116),(R (R u120 (R Z2909 u88 88) 120) u128 128),(R (R u120 (R Z2909 u88 88) 120) u128 128)⟩,(R Z4020 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4044 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z948,(R Z5376 u86 86),Z948,Z948⟩,⟨Z1923,Z6849,Z1923,Z1923⟩,⟨(R u49 Z2921 49),(R Z7693 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4440,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1094,Z5998,Z1094,Z1094⟩,⟨Z2142,(R (R (R Z6996 u44 44) u98 98) u108 108),Z2142,Z2142⟩,⟨(R u127 Z3151 127),(R (R Z7811 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z512,(R (R (R Z4785 u72 72) u86 86) u90 90),Z512,Z512⟩,⟨Z1371,Z6320,Z1371,Z1371⟩,⟨(R u38 Z2368 38),Z7151,(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3432⟩,⟨⟨Z720,(R Z5080 u86 86),Z720,Z720⟩,⟨(R u32 Z1516 32),(R (R Z6656 u44 44) u108 108),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2548 49),(R (R Z7338 u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4120 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z977 24),(R Z5414 u86 86),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u38 Z1941 38),(R (R Z6896 u44 44) u108 108),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2978,(R (R Z7726 u44 44) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4628,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R (R Z6082 u44 44) u108 108),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨(R (R Z2186 u98 98) u108 108),Z7021,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3201,(R (R (R Z7846 u44 44) u108 108) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R Z588 u44 44),(R Z4808 u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1403,Z6434,Z1403,Z1403⟩,⟨(R Z2400 u102 102),(R (R Z7197 u44 44) u108 108),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3491⟩,⟨⟨(R u79 Z749 79),(R Z5193 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6712,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),Z7442,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4192 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z5528 u90 90),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2027,Z6921,Z2027,Z2027⟩,⟨(R Z3015 u90 90),(R (R Z7751 u98 98) u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u24 Z359 24),Z4720,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1286 u90 90),Z6146,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2316,(R Z7050 u116 116),Z2316,Z2316⟩,(R u63 (R Z3247 u31 31) 63)⟩,⟨⟨(R u79 Z659 79),(R Z4894 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z6514 u44 44) u108 108),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R (R Z2503 u108 108) u128 128),Z7237,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3572⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5312,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1800,Z6751,Z1800,Z1800⟩,⟨(R u113 Z2731 113),(R Z7593 u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3849⟩⟩,⟨⟨⟨Z165,(R Z4306 u86 86),Z165,Z165⟩,⟨(R u24 Z1077 24),Z5849,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2084,(R (R Z6977 u44 44) u108 108),Z2084,Z2084⟩,⟨(R u127 Z3062 127),Z7781,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z455,(R Z4758 u72 72),Z455,Z455⟩,⟨Z1303,Z6218,Z1303,Z1303⟩,⟨Z2351,Z7120,Z2351,Z2351⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z704,(R (R Z4950 u76 76) u86 86),Z704,Z704⟩,⟨Z1496,Z6572,Z1496,Z1496⟩,⟨(R u113 Z2529 113),Z7264,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3632⟩,⟨⟨Z882,(R (R Z5334 u86 86) u90 90),Z882,Z882⟩,⟨Z1831,Z6818,Z1831,Z1831⟩,⟨(R u63 Z2826 63),(R Z7646 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4060 u76 76) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z961,(R Z5381 u86 86),Z961,Z961⟩,⟨(R u38 Z1928 38),(R Z6866 u116 116),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2943 113),(R (R Z7700 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4464,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,Z6026,Z1167,Z1167⟩,⟨Z2146,(R (R Z7004 u44 44) u108 108),Z2146,Z2146⟩,⟨(R u127 Z3162 127),Z7822,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4791 u72 72) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1388,(R Z6338 u116 116),Z1388,Z1388⟩,⟨Z2380,(R (R Z7163 u44 44) u108 108),Z2380,Z2380⟩,Z3439⟩,⟨⟨(R u15 Z726 15),(R Z5084 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1536,(R (R Z6674 u44 44) u108 108),Z1536,Z1536⟩,⟨(R u113 Z2572 113),Z7351,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4136 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z982 24),(R Z5430 u90 90),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u38 Z1950 38),Z6902,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2990,(R Z7734 u98 98),Z2990,Z2990⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z4652,(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1235,Z6094,Z1235,Z1235⟩,⟨(R Z2212 u44 44),(R (R (R Z7028 u44 44) u108 108) u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3212,Z7851,Z3212,Z3212⟩⟩,⟨⟨Z618,(R (R Z4813 u72 72) u90 90),Z618,Z618⟩,⟨(R u32 Z1407 32),Z6446,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7216,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3498⟩,⟨⟨(R u79 Z753 79),(R Z5201 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6719,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2667,(R (R Z7456 u44 44) u108 108),Z2667,Z2667⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4258 u86 86) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1037,(R Z5561 u90 90),Z1037,Z1037⟩,⟨(R u38 Z2032 38),Z6935,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u63 Z3019 63),(R Z7755 u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u24 Z372 24),(R (R (R Z4735 u72 72) u76 76) u86 86),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1291,(R Z6158 u116 116),Z1291,Z1291⟩,⟨Z2327,Z7096,Z2327,Z2327⟩,(R u127 Z3257 127)⟩,⟨⟨Z677,(R (R Z4905 u76 76) u86 86),Z677,Z677⟩,⟨Z1464,(R Z6534 u98 98),Z1464,Z1464⟩,⟨(R u49 Z2510 49),Z7244,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3589⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),(R Z5317 u86 86),(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨Z1813,Z6757,Z1813,Z1813⟩,⟨(R u113 Z2739 113),(R (R Z7623 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4356,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1081,(R Z5943 u116 116),Z1081,Z1081⟩,⟨Z2112,(R Z6982 u98 98),Z2112,Z2112⟩,⟨Z3086,(R (R Z7790 u44 44) u108 108),Z3086,Z3086⟩⟩,⟨⟨Z475,(R Z4769 u72 72),Z475,Z475⟩,⟨Z1307,Z6232,Z1307,Z1307⟩,⟨Z2355,Z7126,Z2355,Z2355⟩,Z3324⟩,⟨⟨Z708,(R (R Z4972 u76 76) u90 90),Z708,Z708⟩,⟨(R u32 Z1501 32),(R Z6590 u116 116),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u113 Z2534 113),(R Z7275 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3641⟩,⟨⟨Z889,(R (R Z5339 u86 86) u90 90),Z889,Z889⟩,⟨(R (R (R Z1865 u98 98) u108 108) u116 116),(R Z6829 u98 98),(R (R (R Z1865 u98 98) u108 108) u116 116),(R (R (R Z1865 u98 98) u108 108) u116 116)⟩,⟨(R u127 (R u120 Z2841 120) 127),Z7659,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩,(R Z3984 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4084 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z967,(R Z5397 u86 86),Z967,Z967⟩,⟨(R u38 Z1932 38),(R (R (R Z6875 u44 44) u108 108) u116 116),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2953 113),Z7708,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4488,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1177 u88 88),Z6036,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2156,(R (R Z7011 u44 44) u108 108),Z2156,Z2156⟩,⟨(R u127 Z3166 127),(R Z7831 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4795 u72 72) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1393,Z6406,Z1393,Z1393⟩,⟨Z2387,(R Z7171 u116 116),Z2387,Z2387⟩,Z3456⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z5102 u90 90),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z6682 u44 44) u108 108),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2594,Z7412,Z2594,Z2594⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4160,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z987 24),Z5489,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2001,Z6908,Z2001,Z2001⟩,⟨Z2997,(R Z7741 u98 98),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z320 15),Z4672,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1259,Z6110,Z1259,Z1259⟩,⟨Z2235,(R Z7034 u116 116),Z2235,Z2235⟩,Z3223⟩,⟨⟨(R u15 Z634 15),(R (R Z4824 u72 72) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u32 Z1412 32),Z6464,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7224 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3519⟩,⟨⟨Z758,(R Z5207 u86 86),Z758,Z758⟩,⟨Z1736,Z6731,Z1736,Z1736⟩,⟨Z2671,(R (R Z7482 u44 44) u108 108),Z2671,Z2671⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4274 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1048,(R Z5583 u90 90),Z1048,Z1048⟩,⟨(R u38 Z2043 38),(R Z6943 u116 116),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u63 Z3037 63),(R (R (R Z7761 u44 44) u98 98) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4739 u72 72) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1295,Z6190,Z1295,Z1295⟩,⟨Z2342,(R Z7104 u116 116),Z2342,Z2342⟩,(R u127 Z3261 127)⟩,⟨⟨Z692,(R Z4924 u76 76),Z692,Z692⟩,⟨Z1478,(R Z6546 u98 98),Z1478,Z1478⟩,⟨(R u49 Z2518 49),(R Z7250 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3602⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5322 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1818,Z6763,Z1818,Z1818⟩,⟨Z2753,(R Z7633 u98 98),Z2753,Z2753⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R Z4384 u90 90),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1086,Z5960,Z1086,Z1086⟩,⟨Z2122,(R (R Z6987 u44 44) u108 108),Z2122,Z2122⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z7799,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z492,(R Z4776 u72 72),Z492,Z492⟩,⟨Z1341,(R (R Z6276 u44 44) u108 108),Z1341,Z1341⟩,⟨(R u38 Z2359 38),(R (R (R Z7132 u44 44) u98 98) u108 108),(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3357⟩,⟨⟨Z712,(R Z5038 u76 76),Z712,Z712⟩,⟨Z1506,(R (R Z6612 u44 44) u108 108),Z1506,Z1506⟩,⟨(R u113 Z2540 113),(R (R (R Z7284 u44 44) u108 108) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3680⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5347 u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u38 Z1873 38),Z6837,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u120 Z2888 120),(R (R Z7673 u44 44) u108 108),(R u120 Z2888 120),(R u120 Z2888 120)⟩,(R Z3992 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4100 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z972,(R Z5402 u86 86),Z972,Z972⟩,⟨(R u38 Z1936 38),Z6890,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2961,Z7722,Z2961,Z2961⟩⟩,⟨⟨(R u38 Z262 38),Z4560,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u32 (R u24 Z1184 24) 32),Z6058,(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2172,Z7016,Z2172,Z2172⟩,⟨Z3197,Z7839,Z3197,Z3197⟩⟩,⟨⟨Z568,(R Z4803 u72 72),Z568,Z568⟩,⟨Z1398,Z6420,Z1398,Z1398⟩,⟨(R Z2396 u102 102),(R (R Z7183 u44 44) u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3465⟩,⟨⟨(R u79 Z745 79),Z5137,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6698,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2609 49),(R Z7434 u98 98),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4176,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z999,(R Z5514 u90 90),Z999,Z999⟩,⟨Z2009,(R Z6914 u116 116),Z2009,Z2009⟩,⟨Z3008,(R Z7746 u98 98),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z344 79),Z4696,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1274,(R Z6132 u98 98),Z1274,Z1274⟩,⟨(R Z2240 u108 108),Z7042,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R Z3227 u128 128)⟩,⟨⟨(R u79 Z648 79),(R Z4884 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z6494 u98 98),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R Z2477 u44 44),Z7229,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3559⟩,⟨⟨(R u15 Z762 15),Z5275,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1788,Z6744,Z1788,Z1788⟩,⟨(R u49 Z2707 49),Z7577,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3842⟩⟩,⟨⟨⟨Z159,(R Z4292 u86 86),Z159,Z159⟩,⟨(R Z1071 u86 86),Z5772,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u120 Z2064 120),(R (R Z6966 u44 44) u108 108),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u127 Z3051 127),(R (R Z7767 u98 98) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4751 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1299,Z6204,Z1299,Z1299⟩,⟨Z2347,Z7112,Z2347,Z2347⟩,(R u63 Z3267 63)⟩,⟨⟨Z696,(R (R Z4939 u76 76) u86 86),Z696,Z696⟩,⟨Z1491,(R (R Z6558 u98 98) u116 116),Z1491,Z1491⟩,⟨(R u113 Z2525 113),(R Z7255 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3616⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5327 u86 86) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1824,Z6791,Z1824,Z1824⟩,⟨(R u120 Z2781 120),(R Z7640 u116 116),(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4404 u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1090 24),Z5986,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2134,Z6991,Z2134,Z2134⟩,⟨Z3124,Z7807,Z3124,Z3124⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4780 u72 72),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1364 u31 31),Z6306,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2364,Z7144,Z2364,Z2364⟩,Z3412⟩,⟨⟨Z716,(R (R Z5074 u86 86) u90 90),Z716,Z716⟩,⟨(R u32 Z1512 32),Z6628,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u49 Z2544 49),(R Z7291 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3688⟩,⟨⟨Z935,(R Z5356 u86 86),Z935,Z935⟩,⟨(R Z1918 u102 102),(R (R (R Z6843 u44 44) u98 98) u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R u120 (R (R Z2910 u88 88) u116 116) 120) u128 128),(R (R Z7680 u44 44) u108 108),(R (R u120 (R (R Z2910 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2910 u88 88) u116 116) 120) u128 128)⟩,(R Z4024 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25285 ok25285)
