import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s23542 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 756683904919994384) (lf 90117) (lf 90117)) (node (lf 1507497) (lf 1004410478438940684) (lf 1507497) (lf 1507497)) (node (lf 120410953375891) (lf 6936642381429482881036) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641107641) (lf 1098997068951617596) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10537246859) (lf 1134999473395925016) (lf 10537246859) (lf 10537246859)) (node (lf 3959873587) (lf 6980100144) (lf 3959873587) (lf 3959873587)) (node (lf 121510733439131) (lf 6789203541226405904404) (lf 121510733439131) (lf 121510733439131)) (lf 8658034801)) (node (node (lf 116558702747794) (lf 102265856147496) (lf 116558702747794) (lf 116558702747794)) (node (lf 138001394393259) (lf 1004423676739420234) (lf 138001394393259) (lf 138001394393259)) (node (lf 16040911015) (lf 7231925411090868355114) (lf 16040911015) (lf 16040911015)) (lf 3440955)) (node (node (lf 221207) (lf 117660227125306) (lf 221207) (lf 221207)) (node (lf 4765294601) (lf 93461709930504) (lf 4765294601) (lf 4765294601)) (node (lf 70926083956785) (lf 129749620686896) (lf 70926083956785) (lf 70926083956785)) (lf 3539327))) (node (node (node (lf 73733) (lf 6346436645261274316816) (lf 73733) (lf 73733)) (node (lf 26941055131661) (lf 1004403881905946644) (lf 26941055131661) (lf 26941055131661)) (node (lf 64327672045589) (lf 882782497342357516) (lf 64327672045589) (lf 64327672045589)) (node (lf 9298289549712696230074) (lf 1062957271447568452) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731956871) (lf 14630469656) (lf 9731956871) (lf 9731956871)) (node (lf 7852154901) (lf 1099000916571226162) (lf 7852154901) (lf 7852154901)) (node (lf 16980353243) (lf 972880883537641492) (lf 16980353243) (lf 16980353243)) (lf 3326221)) (node (node (lf 10330320810210796666888) (lf 6715398563727063498796) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 68723570745373) (lf 122610043732050) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040960235) (lf 846774590507466800) (lf 16040960235) (lf 16040960235)) (lf 3408207)) (node (node (lf 1826959) (lf 9150666041026793046100) (lf 1826959) (lf 1826959)) (node (lf 15772278987) (lf 134148203610120) (lf 15772278987) (lf 15772278987)) (node (lf 16443662515) (lf 882803390479368242) (lf 16443662515) (lf 16443662515)) (lf 837759151358033948))) (node (node (node (lf 13355835527) (lf 8855220860888101011472) (lf 13355835527) (lf 13355835527)) (node (lf 103365704237196) (lf 1062930883168428052) (lf 103365704237196) (lf 103365704237196)) (node (lf 134705007206597) (lf 972885281047347212) (lf 134705007206597) (lf 134705007206597)) (node (lf 141304224719037) (lf 115455700910160) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 82208726765350394861289480) (lf 8855220867485170778140) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 135802102669491) (lf 1099000917242314812) (lf 135802102669491) (lf 135802102669491)) (node (lf 942187) (lf 118757188567060) (lf 942187) (lf 942187)) (lf 3522845)) (node (node (lf 12550627467) (lf 8855419034664868462636) (lf 12550627467) (lf 12550627467)) (node (lf 17248526521) (lf 129757338239080) (lf 17248526521) (lf 17248526521)) (node (lf 16175177963) (lf 103359462211632) (lf 16175177963) (lf 16175177963)) (lf 3228003)) (node (node (lf 10847144907794660253702) (lf 122605478772744) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 129757137682628) (lf 103359462211592) (lf 129757137682628) (lf 129757137682628)) (node (lf 136905641205973) (lf 9003001997752602951730) (lf 136905641205973) (lf 136905641205973)) (lf 13087637548))) (node (node (node (lf 9597722763) (lf 131951059927056) (lf 9597722763) (lf 9597722763)) (node (lf 130853629116558) (lf 1004423674591936554) (lf 130853629116558) (lf 130853629116558)) (node (lf 135804116164807) (lf 6936741465019331723284) (lf 135804116164807) (lf 135804116164807)) (lf 909407)) (node (node (lf 12013707411) (lf 7600833269868454576168) (lf 12013707411) (lf 12013707411)) (node (lf 66524279021593) (lf 1099000917779185732) (lf 66524279021593) (lf 66524279021593)) (node (lf 7852597349) (lf 828753597881057318) (lf 7852597349) (lf 7852597349)) (lf 3359023)) (node (node (lf 103914386186389) (lf 131953073193006) (lf 103914386186389) (lf 103914386186389)) (node (lf 14295801989) (lf 828743699054886920) (lf 14295801989) (lf 14295801989)) (node (lf 16175194347) (lf 108858631045168) (lf 16175194347) (lf 16175194347)) (lf 3375481)) (node (node (lf 2751782921) (lf 14496292872) (lf 2751782921) (lf 2751782921)) (node (lf 7583965263) (lf 1098987168514752520) (lf 7583965263) (lf 7583965263)) (node (lf 16577880279) (lf 118759604682808) (lf 16577880279) (lf 16577880279)) (lf 13825761358)))) (node (node (node (node (lf 1106053) (lf 954842291477086224) (lf 1106053) (lf 1106053)) (node (lf 10994736881380184383498) (lf 122604942393356) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 8929188018558074372242) (lf 9002677717688710758412) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153058410315055288) (lf 891820483728162884) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 11611021453) (lf 1080958476085461016) (lf 11611021453) (lf 11611021453)) (node (lf 133602945163411) (lf 134155384815664) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029609626) (lf 801722102901522452) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 17249018097)) (node (node (lf 1237015) (lf 116559507521576) (lf 1237015) (lf 1237015)) (node (lf 1126003273486450842) (lf 115455096930384) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1108016365720617126) (lf 882798990822244394) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3547567)) (node (node (lf 778263) (lf 138550948364346) (lf 778263) (lf 778263)) (node (lf 7047094341) (lf 93463857414152) (lf 7047094341) (lf 7047094341)) (node (lf 140753663541484) (lf 828760193340211250) (lf 140753663541484) (lf 140753663541484)) (lf 13087408144))) (node (node (node (lf 172037) (lf 92368640737296) (lf 172037) (lf 172037)) (node (lf 7315234859) (lf 891794096455729172) (lf 7315234859) (lf 7315234859)) (node (lf 134704738771155) (lf 76972793659404) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727329235005) (lf 108858631127110) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 13892706443) (lf 1117024657037197336) (lf 13892706443) (lf 13892706443)) (node (lf 466965) (lf 891813887665029176) (lf 466965) (lf 466965)) (node (lf 14832803997) (lf 7305793440084505690132) (lf 14832803997) (lf 14832803997)) (lf 3490065)) (node (node (lf 10330428900450345582600) (lf 9297942734051098345516) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 103916399599773) (lf 122609640210514) (lf 103916399599773) (lf 103916399599773)) (node (lf 16040943819) (lf 990889780730806320) (lf 16040943819) (lf 16040943819)) (lf 3227987)) (node (node (lf 2214830097) (lf 136353804124246) (lf 2214830097) (lf 2214830097)) (node (lf 129207314800843) (lf 118759201587208) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224480056519836713138) (lf 9002902918560800620594) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1080953531236483100))) (node (node (node (lf 13745036271623) (lf 9150404794865009737744) (lf 13745036271623) (lf 13745036271623)) (node (lf 1433647) (lf 1004403883113906214) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406084) (lf 76972793921548) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664395965) (lf 129756868477008) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 87970662170764) (lf 8855274910680699322396) (lf 87970662170764) (lf 87970662170764)) (node (lf 1107986675685277862) (lf 1004413780731969604) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1990885) (lf 1098959680724140052) (lf 1990885) (lf 1990885)) (lf 3490079)) (node (node (lf 1286173) (lf 9150666019036560490540) (lf 1286173) (lf 1286173)) (node (lf 17181409440) (lf 666609712007053320) (lf 17181409440) (lf 17181409440)) (node (lf 132507057823917) (lf 1062952873400696880) (lf 132507057823917) (lf 132507057823917)) (lf 3244397)) (node (node (lf 100616656707719) (lf 122607894986760) (lf 100616656707719) (lf 100616656707719)) (node (lf 1062970471896088716) (lf 1098981670956531720) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1135043461982863572) (lf 846777890384609336) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 11678277678))) (node (node (node (lf 11476885643) (lf 9298239956233342550032) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688749) (lf 1099000916034355242) (lf 62125695688749) (lf 62125695688749)) (node (lf 8191327264458147414166) (lf 9002776801278559600660) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2105583)) (node (node (lf 14161436819) (lf 8855211866882985787432) (lf 14161436819) (lf 14161436819)) (node (lf 16711622825) (lf 122610043633734) (lf 16711622825) (lf 16711622825)) (node (lf 7315693637) (lf 118758396526630) (lf 7315693637) (lf 7315693637)) (lf 3244337)) (node (node (lf 103914386137229) (lf 9298239972726016966702) (lf 103914386137229) (lf 103914386137229)) (node (lf 5839118407) (lf 81369229328392) (lf 5839118407) (lf 5839118407)) (node (lf 16040943823) (lf 129749620490288) (lf 16040943823) (lf 16040943823)) (lf 3506553)) (node (node (lf 3825606697) (lf 6980100104) (lf 3825606697) (lf 3825606697)) (node (lf 50033618231379) (lf 6979977224) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577650871) (lf 7305793462074738245692) (lf 16577650871) (lf 16577650871)) (lf 14362632278)))) (node (node (node (node (lf 1138823) (lf 1134986279256260624) (lf 1138823) (lf 1138823)) (node (lf 102816082649227) (lf 1004423672578670604) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995625029) (lf 6789167508031340363788) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980599027) (lf 9002902928456405270596) (lf 16980599027) (lf 16980599027))) (node (node (lf 6346382602072256233604) (lf 1116988373152940056) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1089971177395601554) (lf 1004411580500721714) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398294557) (lf 9002812830075578630164) (lf 51133398294557) (lf 51133398294557)) (lf 3219847)) (node (node (lf 12282159251) (lf 117659019165736) (lf 12282159251) (lf 12282159251)) (node (lf 4094124077) (lf 122610311200848) (lf 4094124077) (lf 4094124077)) (node (lf 66528037642281) (lf 118758664962090) (lf 66528037642281) (lf 66528037642281)) (lf 3293509)) (node (node (lf 1319063) (lf 131955220676686) (lf 1319063) (lf 1319063)) (node (lf 1477237857751449608) (lf 101158828245000) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 17181843694) (lf 972880885550907442) (lf 17181843694) (lf 17181843694)) (lf 107213926793240))) (node (node (node (lf 13221601413) (lf 6420241635954756255760) (lf 13221601413) (lf 13221601413)) (node (lf 7315267629) (lf 81370236452884) (lf 7315267629) (lf 7315267629)) (node (lf 117112149942421) (lf 972875385442549772) (lf 117112149942421) (lf 117112149942421)) (node (lf 114852675792889672121417788) (lf 990900776652734534) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7600842263877932630150) (lf 92369446043676) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 958525) (lf 122607895380024) (lf 958525) (lf 958525)) (node (lf 778327) (lf 8707745989688981749780) (lf 778327) (lf 778327)) (lf 3424537)) (node (node (lf 6107389979) (lf 8043708252224643252268) (lf 6107389979) (lf 6107389979)) (node (lf 16980091053) (lf 14967046248) (lf 16980091053) (lf 16980091053)) (node (lf 9224444023324234301610) (lf 846777889042399280) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490135)) (node (node (lf 1319057) (lf 138553095848026) (lf 1319057) (lf 1319057)) (node (lf 13624713357) (lf 1098976173398310920) (lf 13624713357) (lf 13624713357)) (node (lf 8121131093) (lf 990889780731052082) (lf 8121131093) (lf 8121131093)) (lf 13087604776))) (node (node (node (lf 2751602697) (lf 116557896908816) (lf 2751602697) (lf 2751602697)) (node (lf 91277957943849737030778894) (lf 122610043371558) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9003002017000365523092) (lf 1062968268711362572) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445872513900345000124) (lf 134148204068944) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10738606220) (lf 117658213859356) (lf 10738606220) (lf 10738606220)) (node (lf 1515577) (lf 1004418178778546244) (lf 1515577) (lf 1515577)) (node (lf 1892515) (lf 1098997066267262996) (lf 1892515) (lf 1892515)) (lf 3260709)) (node (node (lf 51131384569877) (lf 9150404811357684154414) (lf 51131384569877) (lf 51131384569877)) (node (lf 680003) (lf 76971182751752) (lf 680003) (lf 680003)) (node (lf 16980484325) (lf 945863679390810160) (lf 16980484325) (lf 16980484325)) (lf 3408241)) (node (node (lf 6715398561535624495238) (lf 108858027065352) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131405532717255) (lf 107759119400968) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147507) (lf 882806689014251576) (lf 8121147507) (lf 8121147507)) (lf 13087719478))) (node (node (node (lf 24740957921293) (lf 10469212184) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055115281) (lf 122608700391472) (lf 26941055115281) (lf 26941055115281)) (node (lf 136903762043093) (lf 882786895388868628) (lf 136903762043093) (lf 136903762043093)) (lf 2056415)) (node (node (lf 46731190542357) (lf 95668786282536) (lf 46731190542357) (lf 46731190542357)) (node (lf 94902964506261946789871642) (lf 1062972120894373958) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 827461) (lf 1098969576328986662) (lf 827461) (lf 827461)) (lf 3506485)) (node (node (lf 8117288054694580748428) (lf 116560447045686) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 118211393151111) (lf 1098959680723648520) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040714415) (lf 1098993765584617520) (lf 16040714415) (lf 16040714415)) (lf 3391869)) (node (node (lf 7046897705) (lf 134148203995144) (lf 7046897705) (lf 7046897705)) (node (lf 102158438020455122562727954) (lf 14496366600) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 113643749955258445950943288) (lf 891816085681651772) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 1080983768276009050)))) (node (node (node (node (lf 1335443) (lf 6862891436130552741904) (lf 1335443) (lf 1335443)) (node (lf 8633913990596238000266) (lf 1004396185324437524) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 46734814781461) (lf 8707628891700623392780) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315739) (lf 1098986069003206724) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301723147) (lf 12482723864) (lf 5301723147) (lf 5301723147)) (node (lf 499763) (lf 1004423675128807474) (lf 499763) (lf 499763)) (node (lf 1567303803656110108) (lf 8707691946493453205524) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3293449)) (node (node (lf 14429905047) (lf 138549740404776) (lf 14429905047) (lf 14429905047)) (node (lf 68723570860061) (lf 129757338239056) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925227) (lf 1062968270724628522) (lf 1925227) (lf 1925227)) (lf 3244363)) (node (node (lf 1269903) (lf 119860995244116) (lf 1269903) (lf 1269903)) (node (lf 12175328513094792527882) (lf 14495907848) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7718199347) (lf 9002857882564526833714) (lf 7718199347) (lf 7718199347)) (lf 774708756574732316))) (node (node (node (lf 2617319431) (lf 8855211853688846254096) (lf 2617319431) (lf 2617319431)) (node (lf 103915460059277) (lf 122610043224084) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510599237781) (lf 846753702739410956) (lf 121510599237781) (lf 121510599237781)) (node (lf 139105067245757) (lf 111057654382666) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 26939175837705) (lf 7822194192156302082076) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730989123407855638) (lf 990895278490615868) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827023) (lf 9002902902068126203924) (lf 1827023) (lf 1827023)) (lf 3375389)) (node (node (lf 12550643867) (lf 9298113870836938735660) (lf 12550643867) (lf 12550643867)) (node (lf 516155) (lf 122610311299164) (lf 516155) (lf 516155)) (node (lf 13429734148749317144620) (lf 101162049536048) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3342685)) (node (node (lf 368681) (lf 9298276037806919712880) (lf 368681) (lf 368681)) (node (lf 15906611397) (lf 990893079265738760) (lf 15906611397) (lf 15906611397)) (node (lf 136905641320661) (lf 990910677223440434) (lf 136905641320661) (lf 136905641320661)) (lf 837764099630121004))) (node (node (node (lf 2885787659) (lf 117657408552976) (lf 2885787659) (lf 2885787659)) (node (lf 131403384938639) (lf 882798991828877354) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748119) (lf 9003074034455920082956) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056863) (lf 129756868477032) (lf 1056863) (lf 1056863))) (node (node (lf 5570207763) (lf 138548935098396) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136281) (lf 107759119622212) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990819) (lf 846767993437683750) (lf 1990819) (lf 1990819)) (lf 3211559)) (node (node (lf 85837127663781805736280076) (lf 113261375242286) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 1062926485121237000) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 1062957271447273520) (lf 1957999) (lf 1957999)) (lf 3539313)) (node (node (lf 8486322024707295297670) (lf 6375997448) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 999912930287337614) (lf 118760543928328) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712130803) (lf 990893079265935416) (lf 16712130803) (lf 16712130803)) (lf 13087752250))) (node (node (node (lf 9887652997285959254020) (lf 819747494782369816) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11215841098488869093392) (lf 14965932080) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16644776150) (lf 990873288056373268) (lf 16644776150) (lf 16644776150)) (lf 1153058960071049438)) (node (node (lf 117108525670547) (lf 100066832859176) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916399648939) (lf 1004418179181199434) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047274567) (lf 118758664699946) (lf 7047274567) (lf 7047274567)) (lf 3506487)) (node (node (lf 8117414157133615890572) (lf 136351656640566) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1035945575395639430) (lf 91264834125832) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129722695729) (lf 134154915053616) (lf 62129722695729) (lf 62129722695729)) (lf 3359103)) (node (node (lf 12349415590) (lf 765688908842614796) (lf 12349415590) (lf 12349415590)) (node (lf 118211795902611) (lf 134148204068872) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905775554777) (lf 103361072988220) (lf 136905775554777) (lf 136905775554777)) (lf 16913031292))))) (node (node (node (node (node (lf 90119) (lf 774698303697911824) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 1004411577950584844) (lf 1400875) (lf 1400875)) (node (lf 133605092909203) (lf 666609716033650700) (lf 133605092909203) (lf 133605092909203)) (node (lf 141303956054201) (lf 9003002003250161090620) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 11610988683) (lf 783720896249823256) (lf 11610988683) (lf 11610988683)) (node (lf 3691405331) (lf 14966128688) (lf 3691405331) (lf 3691405331)) (node (lf 9224371956933029675210) (lf 6936777493816350752788) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 17249050873)) (node (node (lf 116558232961156) (lf 8855274917277769089064) (lf 116558232961156) (lf 116558232961156)) (node (lf 138001394393243) (lf 111057654505546) (lf 138001394393243) (lf 138001394393243)) (node (lf 16577781959) (lf 801734197529428010) (lf 16577781959) (lf 16577781959)) (lf 3506491)) (node (node (lf 221199) (lf 119859250413626) (lf 221199) (lf 221199)) (node (lf 7047094343) (lf 846770192460890120) (lf 7047094343) (lf 7047094343)) (node (lf 111225898279995991999184976) (lf 134148204068912) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 734172510832263184))) (node (node (node (lf 1409392645) (lf 6420223621556246741008) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416811) (lf 846758100181942292) (lf 59926672416811) (lf 59926672416811)) (node (lf 64327135043605) (lf 76971183046668) (lf 64327135043605) (lf 64327135043605)) (node (lf 2072701) (lf 1098986069003403332) (lf 2072701) (lf 2072701))) (node (node (lf 11745239183) (lf 16107044888) (lf 11745239183) (lf 11745239183)) (node (lf 499769) (lf 1004406083345154104) (lf 499769) (lf 499769)) (node (lf 14832853149) (lf 846758100785922068) (lf 14832853149) (lf 14832853149)) (lf 3375377)) (node (node (lf 10330428900450345598996) (lf 95669054717996) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12685107373) (lf 990907373118521426) (lf 12685107373) (lf 12685107373)) (node (lf 16846266603) (lf 882803388063301680) (lf 16846266603) (lf 16846266603)) (lf 3440975)) (node (node (lf 999887088542466190) (lf 9298239993616737894484) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 13893197963) (lf 846774590507466760) (lf 13893197963) (lf 13893197963)) (node (lf 16577880243) (lf 8707746006181656166450) (lf 16577880243) (lf 16577880243)) (lf 10940022812))) (node (node (node (lf 11208417415) (lf 9150368766067990708240) (lf 11208417415) (lf 11208417415)) (node (lf 129754989961386) (lf 1062972117538930708) (lf 129754989961386) (lf 129754989961386)) (node (lf 121510330671253) (lf 8707745985290935238668) (lf 121510330671253) (lf 121510330671253)) (node (lf 141304224653501) (lf 1098993765584617552) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 82209907356971112272592904) (lf 9150368772665060474908) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 101717107859607) (lf 891820484734795844) (lf 101717107859607) (lf 101717107859607)) (node (lf 13060808272824844976194) (lf 990873288056635412) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3359007)) (node (node (lf 14698111115) (lf 131952938975276) (lf 14698111115) (lf 14698111115)) (node (lf 12617973920) (lf 134148204068959) (lf 12617973920) (lf 12617973920)) (node (lf 16980484331) (lf 118759872757808) (lf 16980484331) (lf 16980484331)) (lf 3260771)) (node (node (lf 100617059377319) (lf 122606686879752) (lf 100617059377319) (lf 100617059377319)) (node (lf 120959836651660) (lf 118759872757768) (lf 120959836651660) (lf 120959836651660)) (node (lf 139104664461525) (lf 1062947375842918450) (lf 139104664461525) (lf 139104664461525)) (lf 1080958479508570156))) (node (node (node (lf 10403029131) (lf 136349106503696) (lf 10403029131) (lf 10403029131)) (node (lf 1071952929991475342) (lf 93465468461098) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 118211661586583) (lf 7231889370199221420052) (lf 118211661586583) (lf 118211661586583)) (lf 115457138689183988937637950)) (node (node (lf 14161191059) (lf 7895981175048344272936) (lf 14161191059) (lf 14161191059)) (node (lf 12416639145) (lf 1004413780866187334) (lf 12416639145) (lf 12416639145)) (node (lf 7047258181) (lf 846767996390572070) (lf 7047258181) (lf 7047258181)) (lf 3440943)) (node (node (lf 103914386186381) (lf 136351119769646) (lf 103914386186381) (lf 103914386186381)) (node (lf 15369543813) (lf 846758097832804360) (lf 15369543813) (lf 15369543813)) (node (lf 16175194343) (lf 14496170032) (lf 16175194343) (lf 16175194343)) (lf 3408249)) (node (node (lf 7046766631) (lf 14967046152) (lf 7046766631) (lf 7046766631)) (node (lf 5436465169) (lf 115454224498696) (lf 5436465169) (lf 5436465169)) (node (lf 16577880247) (lf 1062968271664152632) (lf 16577880247) (lf 16577880247)) (lf 13826023502)))) (node (node (node (node (lf 1138821) (lf 9663873040) (lf 1138821) (lf 1138821)) (node (lf 102816082665643) (lf 945832893937762316) (lf 102816082665643) (lf 102816082665643)) (node (lf 8929206032956583854226) (lf 747674507178983436) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389615707) (lf 972886384317087812) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537246853) (lf 1116987273641295896) (lf 10537246853) (lf 10537246853)) (node (lf 133603213598867) (lf 1004406082942500914) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956382669815962) (lf 972875385979420692) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105593)) (node (node (lf 3691192343) (lf 8855392010868080934952) (lf 3691192343) (lf 3691192343)) (node (lf 1126003273486385306) (lf 14496292944) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 8121032807) (lf 882798992432857130) (lf 8121032807) (lf 8121032807)) (lf 3178821)) (node (node (lf 778255) (lf 116562057658446) (lf 778255) (lf 778255)) (node (lf 5436383241) (lf 93465468026888) (lf 5436383241) (lf 5436383241)) (node (lf 140753663541484) (lf 9002839868166017318962) (lf 140753663541484) (lf 140753663541484)) (lf 1080953530431176720))) (node (node (node (lf 4630683653) (lf 8855193839290336739344) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964941) (lf 1004411578487455764) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311307530389) (lf 1062926485121531916) (lf 119311307530389) (lf 119311307530389)) (node (lf 68726792364093) (lf 1062958370958999622) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 11745222791) (lf 6346436651858344083484) (lf 11745222791) (lf 11745222791)) (node (lf 958521) (lf 1004411580903374904) (lf 958521) (lf 958521)) (node (lf 1135028616763703452) (lf 882786896194338836) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3522833)) (node (node (lf 1269787) (lf 100067101294636) (lf 1269787) (lf 1269787)) (node (lf 139100906021037) (lf 1062964968028889170) (lf 139100906021037) (lf 139100906021037)) (node (lf 16040943787) (lf 97863514603568) (lf 16040943787) (lf 16040943787)) (lf 3277139)) (node (node (lf 2214797329) (lf 138552827412566) (lf 2214797329) (lf 2214797329)) (node (lf 8634058124478159274122) (lf 990889780730806280) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007157) (lf 909824988243640370) (lf 2007157) (lf 2007157)) (lf 774711505823563816))) (node (node (node (lf 1677795333) (lf 102264245534736) (lf 1677795333) (lf 1677795333)) (node (lf 26941189349415) (lf 1004406082137194534) (lf 26941189349415) (lf 26941189349415)) (node (lf 8117540287063797563540) (lf 1062926485121794060) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104127525053) (lf 134154915053648) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 87970662170764) (lf 113260167282716) (lf 87970662170764) (lf 87970662170764)) (node (lf 1107986675685277846) (lf 107758515519556) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1876131) (lf 990910675210174484) (lf 1876131) (lf 1876131)) (lf 3178789)) (node (node (lf 33537051025421) (lf 9298239971626505338924) (lf 33537051025421) (lf 33537051025421)) (node (lf 17181376672) (lf 76969035268104) (lf 17181376672) (lf 17181376672)) (node (lf 16980517101) (lf 1098981670956531760) (lf 16980517101) (lf 16980517101)) (lf 3260781)) (node (node (lf 127005875314855) (lf 122608163454984) (lf 127005875314855) (lf 127005875314855)) (node (lf 129757137633420) (lf 891820483057057800) (lf 129757137633420) (lf 129757137633420)) (node (lf 1117027414004498644) (lf 9002857885863061717048) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 13087653934))) (node (node (node (lf 13624500363) (lf 9298275985030361579536) (lf 13624500363) (lf 13624500363)) (node (lf 26941189333009) (lf 122607492284464) (lf 26941189333009) (lf 26941189333009)) (node (lf 9076798002144061571222) (lf 801722100888240148) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2105567)) (node (node (lf 7748434236364146507923) (lf 9150359772062875484200) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136351858475176) (lf 1004423676470984774) (lf 136351858475176) (lf 136351858475176)) (node (lf 893029) (lf 91266445082662) (lf 893029) (lf 893029)) (lf 3375413)) (node (node (lf 121506572181645) (lf 9298276001523035996206) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687948871) (lf 118757188075528) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943791) (lf 134148203872304) (lf 16040943791) (lf 16040943791)) (lf 3187075)) (node (node (lf 3288670217) (lf 14966128648) (lf 3288670217) (lf 3288670217)) (node (lf 63228026216531) (lf 129749620490248) (lf 63228026216531) (lf 63228026216531)) (node (lf 9150697582724241866934) (lf 882808886426894396) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 14362894422)))) (node (node (node (node (lf 1204359) (lf 6198808649475800924176) (lf 1204359) (lf 1204359)) (node (lf 6862972516324592599178) (lf 76972794044428) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327672045651) (lf 6936741460621285212172) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980599019) (lf 118760409792580) (lf 16980599019) (lf 16980599019))) (node (node (lf 1171471) (lf 12214255640) (lf 1171471) (lf 1171471)) (node (lf 1089973376418857106) (lf 97862910869554) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725718605853) (lf 6936804515414115024916) (lf 68725718605853) (lf 68725718605853)) (lf 3227907)) (node (node (lf 14429642899) (lf 119858042454056) (lf 14429642899) (lf 14429642899)) (node (lf 4094124061) (lf 6980100176) (lf 4094124061) (lf 4094124061)) (node (lf 7584161833) (lf 93465468338218) (lf 7584161833) (lf 7584161833)) (lf 3342661)) (node (node (lf 1319055) (lf 136353267253326) (lf 1319055) (lf 1319055)) (node (lf 1663051) (lf 103358119936008) (lf 1663051) (lf 1663051)) (node (lf 17181843692) (lf 8117414167024857743410) (lf 17181843692) (lf 17181843692)) (lf 1335320))) (node (node (node (lf 13221666949) (lf 6715389541134645952528) (lf 13221666949) (lf 13221666949)) (node (lf 4094009357) (lf 122605479264276) (lf 4094009357) (lf 4094009357)) (node (lf 134704470319253) (lf 8707664920497642422284) (lf 134704470319253) (lf 134704470319253)) (node (lf 114852675792886373586534460) (lf 1062958370959196230) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1187857) (lf 8855193845887406506012) (lf 1187857) (lf 1187857)) (node (lf 958485) (lf 882808887433527356) (lf 958485) (lf 958485)) (node (lf 778319) (lf 9002893894868871446548) (lf 778319) (lf 778319)) (lf 3473689)) (node (node (lf 85232590957988797898440714) (lf 113261241024556) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16980091037) (lf 129757339123820) (lf 16980091037) (lf 16980091037)) (node (lf 1941613) (lf 882806686598234160) (lf 1941613) (lf 1941613)) (lf 3178845)) (node (node (lf 1368227) (lf 136355548954736) (lf 1368227) (lf 1368227)) (node (lf 15906611403) (lf 882806686598234120) (lf 15906611403) (lf 15906611403)) (node (lf 8389566549) (lf 97863514849330) (lf 8389566549) (lf 8389566549)) (lf 1080956280485314600))) (node (node (node (lf 2751668233) (lf 8855391997673941401616) (lf 2751668233) (lf 2751668233)) (node (lf 96218744414351) (lf 1004423674323501094) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104422856248573974) (lf 1098997065730392076) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9445872513899808129212) (lf 1099008059235991632) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1204243) (lf 119857237147676) (lf 1204243) (lf 1204243)) (node (lf 3825655849) (lf 118760409915460) (lf 3825655849) (lf 3825655849)) (node (lf 1990891) (lf 1062930883168501780) (lf 1990891) (lf 1990891)) (lf 3309861)) (node (node (lf 51131384569869) (lf 102266258800686) (lf 51131384569869) (lf 51131384569869)) (node (lf 1614019) (lf 118756651139080) (lf 1614019) (lf 1614019)) (node (lf 15906676909) (lf 118760409694256) (lf 15906676909) (lf 15906676909)) (lf 3441009)) (node (node (lf 8486322024707362447522) (lf 122608834625544) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 113813078204559) (lf 1062957271447273480) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147479) (lf 891813886658396216) (lf 8121147479) (lf 8121147479)) (lf 1080963977066709046))) (node (node (node (lf 9887580933094851559428) (lf 1080949679992307736) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 62125695672361) (lf 122608834625584) (lf 62125695672361) (lf 62125695672361)) (node (lf 136354006221012) (lf 891794094777827348) (lf 136354006221012) (lf 136354006221012)) (lf 2023663)) (node (node (lf 1677893637) (lf 8855220874082240544808) (lf 1677893637) (lf 1677893637)) (node (lf 94905178124558541550665770) (lf 1099000917913403462) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16443613413) (lf 801734195516145706) (lf 16443613413) (lf 16443613413)) (lf 3359031)) (node (node (lf 8117414157133615939732) (lf 117659958689846) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1035945575865442498) (lf 91262686642184) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8855513644349823500462) (lf 120960775323696) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3416479)) (node (node (lf 7046766601) (lf 134155384815624) (lf 7046766601) (lf 7046766601)) (node (lf 102158438020456222074355730) (lf 134154915053576) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872528070710259515448) (lf 891816087292264508) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 16107462768)))) (node (node (node (node (lf 1597587) (lf 7822122127965194256400) (lf 1597587) (lf 1597587)) (node (lf 8633913991695749628042) (lf 122605479002132) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135158293) (lf 801717702841729036) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315707) (lf 972892981386952772) (lf 16846315707) (lf 16846315707))) (node (node (lf 5301723143) (lf 13825064984) (lf 5301723143) (lf 5301723143)) (node (lf 7852236851) (lf 97863514972210) (lf 7852236851) (lf 7852236851)) (node (lf 14832853205) (lf 9002839851673342902292) (lf 14832853205) (lf 14832853205)) (lf 3178765)) (node (node (lf 963870385950048390) (lf 9150666016837537234984) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094009373) (lf 134148203995216) (lf 4094009373) (lf 4094009373)) (node (lf 7315742795) (lf 1062942977796407338) (lf 7315742795) (lf 7315742795)) (lf 3260747)) (node (node (lf 1826971) (lf 131955623329876) (lf 1826971) (lf 1826971)) (node (lf 12175328519691862294538) (lf 120952453464072) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577896691) (lf 7305793456577180106802) (lf 16577896691) (lf 16577896691)) (lf 783715955829489692))) (node (node (node (lf 4764803079) (lf 9150359758868735950864) (lf 4764803079) (lf 4764803079)) (node (lf 130304812884139) (lf 1004423673115541524) (lf 130304812884139) (lf 130304812884139)) (node (lf 134704738771141) (lf 8707709956493916209164) (lf 134704738771141) (lf 134704738771141)) (node (lf 139105067180221) (lf 1098989367538090058) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 44531361882121) (lf 94568469331996) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407757334) (lf 103361073111100) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 843877) (lf 909808493958610964) (lf 843877) (lf 843877)) (lf 3391773)) (node (node (lf 14698127515) (lf 117659287601196) (lf 14698127515) (lf 14698127515)) (node (lf 516151) (lf 1062970465587028060) (lf 516151) (lf 516151)) (node (lf 13429788193594314407980) (lf 1062950674377408560) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3318163)) (node (node (lf 1315106069726691332) (lf 76972189384712) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 14832672909) (lf 101162049536008) (lf 14832672909) (lf 14832672909)) (node (lf 139104664576213) (lf 118759202029618) (lf 139104664576213) (lf 139104664576213)) (lf 963864889196724268))) (node (node (node (lf 5033271307) (lf 8855401004873196158992) (lf 5033271307) (lf 5033271307)) (node (lf 96218677297294) (lf 1004410480452206634) (lf 96218677297294) (lf 96218677297294)) (node (lf 135804250415303) (lf 6936723450620822208532) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007735) (lf 134154915053672) (lf 1007735) (lf 1007735))) (node (node (lf 5570453523) (lf 9150666010240467468316) (lf 5570453523) (lf 5570453523)) (node (lf 3825541145) (lf 122608700686404) (lf 3825541145) (lf 3825541145)) (node (lf 8929278100447367282850) (lf 91264834207782) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162411)) (node (node (lf 85837127663780156267462668) (lf 116559910174766) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1613893) (lf 1098955282677071880) (lf 1613893) (lf 1613893)) (node (lf 7584211023) (lf 1098986069003108400) (lf 7584211023) (lf 7584211023)) (lf 3277173)) (node (node (lf 1384489) (lf 14965932040) (lf 1384489) (lf 1384489)) (node (lf 1071978770998050958) (lf 990900775847247880) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712130791) (lf 101162049732664) (lf 16712130791) (lf 16712130791)) (lf 1080966176089964602))) (node (node (node (lf 9887652997286160605188) (lf 11274616856) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11216124826914795126824) (lf 122609640030256) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16644776148) (lf 81370840170516) (lf 16644776148) (lf 16644776148)) (lf 2105473)) (node (node (lf 117108525670533) (lf 8855256902879259574312) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916399648923) (lf 118760812568650) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047274535) (lf 93465468076074) (lf 7047274535) (lf 7047274535)) (lf 3522871)) (node (node (lf 270363) (lf 138550679928886) (lf 270363) (lf 270363)) (node (lf 8486466157489704943750) (lf 118758396182536) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 70926084186161) (lf 120953259130928) (lf 70926084186161) (lf 70926084186161)) (lf 3383707)) (node (node (lf 1384614) (lf 122604942131212) (lf 1384614) (lf 1384614)) (node (lf 133605361361107) (lf 1099008059235991560) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905775554745) (lf 1062952873400860732) (lf 136905775554745) (lf 136905775554745)) (lf 1117024659922944112))))) (node (node (node (node (node (lf 155659) (lf 819734300642705424) (lf 155659) (lf 155659)) (node (lf 32438747504683) (lf 909804096918732812) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929206034056162730178) (lf 972858892767887372) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1153058410315284696) (lf 1062952873401057340) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 9731940485) (lf 954857684640038936) (lf 9731940485) (lf 9731940485)) (node (lf 102816619585683) (lf 129749620613168) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191345281055680184474) (lf 7231925398996240449556) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 17249050865)) (node (node (lf 954848892909928580) (lf 9297996775047603634216) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 846779546229620890) (lf 122609103339594) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16577781927) (lf 8117414162626811232298) (lf 16577781927) (lf 16577781927)) (lf 3522875)) (node (node (lf 778267) (lf 131953878499386) (lf 778267) (lf 778267)) (node (lf 5436399625) (lf 882798990016725000) (lf 5436399625) (lf 5436399625)) (node (lf 111225898279995991999184944) (lf 1099008059235991600) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 837759150552727568))) (node (node (node (lf 106501) (lf 6715371526736136437776) (lf 106501) (lf 106501)) (node (lf 4094009387) (lf 1004406080929234964) (lf 4094009387) (lf 4094009387)) (node (lf 121510599237843) (lf 118756651433996) (lf 121510599237843) (lf 121510599237843)) (node (lf 68727329366109) (lf 9003074065242245660740) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13892722831) (lf 16643981336) (lf 13892722831) (lf 13892722831)) (node (lf 4094107669) (lf 882806688410271800) (lf 4094107669) (lf 4094107669)) (node (lf 139103053766813) (lf 8707709960891962720276) (lf 139103053766813) (lf 139103053766813)) (lf 3440913)) (node (node (lf 10330428896601853558792) (lf 8855220876281263800364) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12685107357) (lf 1004423677276291154) (lf 12685107357) (lf 12685107357)) (node (lf 15906726091) (lf 97861903990832) (lf 15906726091) (lf 15906726091)) (lf 3490127)) (node (node (lf 1318945) (lf 119861129461846) (lf 1318945) (lf 1318945)) (node (lf 15772377291) (lf 882803388063301640) (lf 15772377291) (lf 15772377291)) (node (lf 16846315699) (lf 9002893911361545863218) (lf 16846315699) (lf 16846315699)) (lf 10469531676))) (node (node (node (lf 13355901063) (lf 9297942718657935556624) (lf 13355901063) (lf 13355901063)) (node (lf 129753983303820) (lf 1099000914557960212) (lf 129753983303820) (lf 129753983303820)) (node (lf 134705007206549) (lf 118756651696140) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664527069) (lf 120960775323728) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 82209907429036952849072140) (lf 100066027552796) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135801968418983) (lf 1004411581708681284) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892581) (lf 81370840432660) (lf 1892581) (lf 1892581)) (lf 3408159)) (node (node (lf 14698373275) (lf 136350985551916) (lf 14698373275) (lf 14698373275)) (node (lf 17181409464) (lf 134155384815720) (lf 17181409464) (lf 17181409464)) (node (lf 15906726061) (lf 990895278289027120) (lf 15906726061) (lf 15906726061)) (lf 3211625)) (node (node (lf 96218610196615) (lf 122606955347976) (lf 96218610196615) (lf 96218610196615)) (node (lf 129755929673868) (lf 103361072824328) (lf 129755929673868) (lf 129755929673868)) (node (lf 9298276040563618513108) (lf 1098976173398753330) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 1116987276527599660))) (node (node (node (lf 11476770955) (lf 138548129792016) (lf 11476770955) (lf 11476770955)) (node (lf 26941189365801) (lf 122606955855914) (lf 26941189365801) (lf 26941189365801)) (node (lf 135804116066455) (lf 972870987932844052) (lf 135804116066455) (lf 135804116066455)) (lf 2105595)) (node (node (lf 12013723795) (lf 8043555127638289121320) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 108858027147334) (lf 16711622839) (lf 16711622839)) (node (lf 860261) (lf 8707709970787567370278) (lf 860261) (lf 860261)) (lf 3178801)) (node (node (lf 88521223348365) (lf 138550143057966) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026937276495052932) (lf 882786895388639240) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175194319) (lf 120952453726256) (lf 16175194319) (lf 16175194319)) (lf 3424633)) (node (node (lf 57727649128487) (lf 120952655151112) (lf 57727649128487) (lf 57727649128487)) (node (lf 62127843434513) (lf 14496169992) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577781975) (lf 990893080071340088) (lf 16577781975) (lf 16577781975)) (lf 14228414548)))) (node (node (node (node (lf 1204357) (lf 1080943082922508304) (lf 1204357) (lf 1204357)) (node (lf 96218878664843) (lf 118756651819020) (lf 96218878664843) (lf 96218878664843)) (node (lf 8929206034056095482002) (lf 8707610877302113878028) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615675) (lf 891820485338775620) (lf 8389615675) (lf 8389615675))) (node (node (lf 11610988677) (lf 1135001672419213336) (lf 11610988677) (lf 11610988677)) (node (lf 837769598262853778) (lf 882803389875388466) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1810525) (lf 801722104512135188) (lf 1810525) (lf 1810525)) (lf 2105585)) (node (node (lf 5838675991) (lf 9150539916047970631720) (lf 5838675991) (lf 5838675991)) (node (lf 1126002723126591642) (lf 14967046224) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8121032805) (lf 891806191687614506) (lf 8121032805) (lf 8121032805)) (lf 3227973)) (node (node (lf 86441664369572614215221262) (lf 117661569302606) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7046995977) (lf 1062942977795899400) (lf 7046995977) (lf 7046995977)) (node (lf 16175186156) (lf 7231970451485188653106) (lf 16175186156) (lf 16175186156)) (lf 1116982327450206224))) (node (node (node (lf 565253) (lf 9150341744470226436112) (lf 565253) (lf 565253)) (node (lf 4094042157) (lf 909808494965243924) (lf 4094042157) (lf 4094042157)) (node (lf 121510330785941) (lf 1098955282677366796) (lf 121510330785941) (lf 121510330785941)) (node (lf 114852675792889672658419772) (lf 1098987168514834502) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 13892706439) (lf 6420223628153316507676) (lf 13892706439) (lf 13892706439)) (node (lf 7852204053) (lf 122610043519032) (lf 7852204053) (lf 7852204053)) (node (lf 1826911) (lf 972885281584218132) (lf 1826911) (lf 1826911)) (lf 3375385)) (node (node (lf 3959660571) (lf 9297978762848117375020) (lf 3959660571) (lf 3959660571)) (node (lf 139100906021021) (lf 122610312216668) (lf 139100906021021) (lf 139100906021021)) (node (lf 16846250155) (lf 1062947375842476080) (lf 16846250155) (lf 16846250155)) (lf 3359063)) (node (node (lf 10805813393) (lf 131956025983066) (lf 10805813393) (lf 10805813393)) (node (lf 14832722117) (lf 97863514603528) (lf 14832722117) (lf 14832722117)) (node (lf 68727597867093) (lf 945853783786258482) (lf 68727597867093) (lf 68727597867093)) (lf 819747502097350696))) (node (node (node (lf 22541666230281) (lf 9297996761853464100880) (lf 22541666230281) (lf 22541666230281)) (node (lf 91277957943850287122169870) (lf 1004410480183771174) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9003002018649834406036) (lf 1098955282677628940) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445872513900345131228) (lf 1098999263142838352) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 87970662170764) (lf 116558702215196) (lf 87970662170764) (lf 87970662170764)) (node (lf 1107986675685179542) (lf 122608700489796) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1925351) (lf 118757188763668) (lf 1925351) (lf 1925351)) (lf 3195173)) (node (node (lf 33537050976269) (lf 9298276000423524368428) (lf 33537050976269) (lf 33537050976269)) (node (lf 565315) (lf 801717702841434120) (lf 565315) (lf 565315)) (node (lf 139104396091565) (lf 891820483057057840) (lf 139104396091565) (lf 139104396091565)) (lf 3342701)) (node (node (lf 100617059360903) (lf 107758515421192) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644900102929465358) (lf 107757508788232) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135041812513980628) (lf 7305793459875714990136) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 981884785264377910))) (node (node (node (lf 7453250302387237781643) (lf 756690501989793816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688745) (lf 103360468844592) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076798002144061472918) (lf 828743699055116308) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056439)) (node (node (lf 1220629) (lf 9297933724652820332584) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 108858631249990) (lf 1531963) (lf 1531963)) (node (lf 7852564549) (lf 1098969576328790054) (lf 7852564549) (lf 7852564549)) (lf 3391797)) (node (node (lf 121508719730837) (lf 102266795671606) (lf 121508719730837) (lf 121508719730837)) (node (lf 47834057990151) (lf 81370839941128) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911055) (lf 118761349333040) (lf 16040911055) (lf 16040911055)) (lf 3219847)) (node (node (lf 7046832169) (lf 129749620613128) (lf 7046832169) (lf 7046832169)) (node (lf 102158438020456222141603906) (lf 134148203872264) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2039929) (lf 882808888037507132) (lf 2039929) (lf 2039929)) (lf 14631067738)))) (node (node (node (node (lf 1204363) (lf 6346382602065745772560) (lf 1204363) (lf 1204363)) (node (lf 8633913991695816810658) (lf 122604942589964) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 51132995624981) (lf 765688907835981836) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599003) (lf 107759119499332) (lf 16980599003) (lf 16980599003))) (node (node (lf 3154255887) (lf 1080963973643681816) (lf 3154255887) (lf 3154255887)) (node (lf 466995) (lf 118759201955890) (lf 466995) (lf 466995)) (node (lf 68725718556701) (lf 828743700665794580) (lf 68725718556701) (lf 68725718556701)) (lf 3260675)) (node (node (lf 12282159239) (lf 131952670539816) (lf 12282159239) (lf 12282159239)) (node (lf 8389107771) (lf 14966128720) (lf 8389107771) (lf 8389107771)) (node (lf 8121032745) (lf 1062942977796210730) (lf 8121032745) (lf 8121032745)) (lf 3490121)) (node (node (lf 1826977) (lf 138552290541646) (lf 1826977) (lf 1826977)) (node (lf 12175328519692063694914) (lf 107756703318024) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1990771) (lf 846774593460338738) (lf 1990771) (lf 1990771)) (lf 1597464))) (node (node (node (lf 107762072780933) (lf 7600833256674315042832) (lf 107762072780933) (lf 107762072780933)) (node (lf 7315365933) (lf 945837291984273428) (lf 7315365933) (lf 7315365933)) (node (lf 121510599237829) (lf 846753701128798220) (lf 121510599237829) (lf 121510599237829)) (node (lf 139105067245805) (lf 1098987168515031110) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 26939175854093) (lf 9150341751067296202780) (lf 26939175854093) (lf 26939175854093)) (node (lf 11363716799950966112276) (lf 1004411581171810364) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1827035) (lf 891794095449096212) (lf 1827035) (lf 1827035)) (lf 3490073)) (node (node (lf 10537361555) (lf 116559775957036) (lf 10537361555) (lf 10537361555)) (node (lf 139100905906333) (lf 134155385634932) (lf 139100905906333) (lf 139100905906333)) (node (lf 68727060930605) (lf 101160438923312) (lf 68727060930605) (lf 68727060930605)) (lf 3244381)) (node (node (lf 1400995) (lf 138554572243056) (lf 1400995) (lf 1400995)) (node (lf 14832722061) (lf 101160438923272) (lf 14832722061) (lf 14832722061)) (node (lf 112434676557187077582389332) (lf 1062947375842721842) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 1080956277062393896))) (node (node (node (lf 79790579942186610048679940) (lf 9150539902853831098384) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 131403384971431) (lf 1099000915765919782) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311441748167) (lf 1062926485121990668) (lf 119311441748167) (lf 119311441748167)) (node (lf 9335178535360133824700) (lf 1098997070428012626) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1812111379) (lf 131951865233436) (lf 1812111379) (lf 1812111379)) (node (lf 3825655833) (lf 122610043617348) (lf 3825655833) (lf 3825655833)) (node (lf 1925283) (lf 1098959680724336660) (lf 1925283) (lf 1925283)) (lf 3326245)) (node (node (lf 85835946946058649289785356) (lf 9150422825756193669166) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630403) (lf 990868890009567240) (lf 1630403) (lf 1630403)) (node (lf 16980484269) (lf 990899676335603760) (lf 16980484269) (lf 16980484269)) (lf 3482023)) (node (node (lf 8486285992611741450374) (lf 111057050353672) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131405532684431) (lf 1098986069003108360) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121147447) (lf 891813888269008952) (lf 8121147447) (lf 8121147447)) (lf 1135007172595253302))) (node (node (node (lf 9887652990688889487364) (lf 774711497837576216) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695672337) (lf 122609103093808) (lf 62125695672337) (lf 62125695672337)) (node (lf 14564376788) (lf 81369229557780) (lf 14564376788) (lf 14564376788)) (lf 2023647)) (node (node (lf 5704458261) (lf 9150368779262130241576) (lf 5704458261) (lf 5704458261)) (node (lf 94905178124558541550665754) (lf 111057050402890) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906676933) (lf 846770192460939306) (lf 15906676933) (lf 15906676933)) (lf 3408183)) (node (node (lf 8117414157133615939724) (lf 119858981978166) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 963883583311200390) (lf 828753594659684360) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1974385) (lf 14496366640) (lf 1974385) (lf 1974385)) (lf 3506557)) (node (node (lf 57727649128457) (lf 666609717040283660) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410953392339) (lf 120953259130888) (lf 120410953392339) (lf 120410953392339)) (node (lf 13872528070710259417144) (lf 909830485801779260) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 16644333688)))) (node (node (node (node (lf 7158066364012550996100) (lf 85771570872336) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 1004400583371014164) (lf 1417261) (lf 1417261)) (node (lf 64327672045637) (lf 828739301008605196) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846250203) (lf 118760409989188) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301985295) (lf 14227767320) (lf 5301985295) (lf 5301985295)) (node (lf 417813) (lf 122607492726834) (lf 417813) (lf 417813)) (node (lf 139103053766869) (lf 7231970434992514236436) (lf 139103053766869) (lf 139103053766869)) (lf 3244301)) (node (node (lf 31337759285257) (lf 9298239969427482083368) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107757) (lf 134155384815696) (lf 8389107757) (lf 8389107757)) (node (lf 7315742763) (lf 9003074050948594499626) (lf 7315742763) (lf 7315742763)) (lf 3342667)) (node (node (lf 1237135) (lf 136353669906516) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385788735498) (lf 6979715080) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846332147) (lf 882803388868755506) (lf 16846332147) (lf 16846332147)) (lf 878297595318222876))) (node (node (node (lf 4765048839) (lf 9297933711458680799248) (lf 4765048839) (lf 4765048839)) (node (lf 130303739125901) (lf 81370840555540) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307415701) (lf 9002857861673805905932) (lf 119311307415701) (lf 119311307415701)) (node (lf 141304224719085) (lf 118761349333072) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 44533509398541) (lf 8855211860285916020764) (lf 44533509398541) (lf 44533509398541)) (node (lf 101717107957927) (lf 122608163815484) (lf 101717107957927) (lf 101717107957927)) (node (lf 876645) (lf 909808495569223700) (lf 876645) (lf 876645)) (lf 3440925)) (node (node (lf 12550627475) (lf 8855401020266358947884) (lf 12550627475) (lf 12550627475)) (node (lf 516143) (lf 1062972122370768988) (lf 516143) (lf 516143)) (node (lf 13429788191944845590572) (lf 1098979471933243440) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3514795)) (node (node (lf 1368103) (lf 122604941836296) (lf 1368103) (lf 1368103)) (node (lf 15906414733) (lf 882808885621522440) (lf 15906414733) (lf 15906414733)) (node (lf 139104933028069) (lf 1062968271261499442) (lf 139104933028069) (lf 139104933028069)) (lf 11544059948))) (node (node (node (lf 5033385995) (lf 119856431841296) (lf 5033385995) (lf 5033385995)) (node (lf 130853629149350) (lf 93464864358442) (lf 130853629149350) (lf 130853629149350)) (node (lf 119311441649815) (lf 765693303735009300) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007711) (lf 1062970465587101788) (lf 1007711) (lf 1007711))) (node (node (lf 10134659219) (lf 9298239962830412316700) (lf 10134659219) (lf 10134659219)) (node (lf 8120639529) (lf 1062957271447494724) (lf 8120639529) (lf 8120639529)) (node (lf 1876069) (lf 91266444820518) (lf 1876069) (lf 1876069)) (lf 3195179)) (node (node (lf 85837127663781805736230924) (lf 117659421818926) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11953940565910645915652) (lf 81367081844744) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584210991) (lf 108857020432432) (lf 7584210991) (lf 7584210991)) (lf 3309941)) (node (node (lf 3288670247) (lf 115455096930312) (lf 3288670247) (lf 3288670247)) (node (lf 1071978770998018190) (lf 108858631045128) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712130775) (lf 1062950674377605176) (lf 16712130775) (lf 16712130775)) (lf 1116994973108994106))) (node (node (node (lf 86321394720907) (lf 1080956277062172696) (lf 86321394720907) (lf 86321394720907)) (node (lf 91882494582086001678942224) (lf 14967046192) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 51133398278219) (lf 1062930883168043028) (lf 51133398278219) (lf 51133398278219)) (lf 8658067577)) (node (node (lf 85771907383428) (lf 9150404808059149271080) (lf 85771907383428) (lf 85771907383428)) (node (lf 138001394393267) (lf 122610043666506) (lf 138001394393267) (lf 138001394393267)) (node (lf 6912794663) (lf 1062942977795948586) (lf 6912794663) (lf 6912794663)) (lf 3359035)) (node (node (lf 270359) (lf 9150666024534118629430) (lf 270359) (lf 270359)) (node (lf 5436399685) (lf 91266444738568) (lf 5436399685) (lf 5436399685)) (node (lf 62129722499121) (lf 1062970465587003440) (lf 62129722499121) (lf 62129722499121)) (lf 3408255)) (node (node (lf 12349415590) (lf 846753702135431180) (lf 12349415590) (lf 12349415590)) (node (lf 120410819158163) (lf 666609713886167052) (lf 120410819158163) (lf 120410819158163)) (node (lf 141303956283609) (lf 1098981670956695612) (lf 141303956283609) (lf 141303956283609)) (lf 1135039058432458864))))) (node (node (node (node (node (lf 9518817189505810874372) (lf 837748699420622864) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 10994736874783114616842) (lf 76972189941772) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8043744303020015894674) (lf 8707529812508821061644) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153058410315284664) (lf 9003074060844199149628) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537279629) (lf 11543085080) (lf 10537279629) (lf 10537279629)) (node (lf 133603213631667) (lf 129757338239024) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029675162) (lf 7305712375291212873748) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105597)) (node (node (lf 116558702747780) (lf 113260972589096) (lf 116558702747780) (lf 116558702747780)) (node (lf 1126003273486450858) (lf 1099000918181838922) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15503777959) (lf 7305793452179133595690) (lf 15503777959) (lf 15503777959)) (lf 3350935)) (node (node (lf 188431) (lf 136351925076026) (lf 188431) (lf 188431)) (node (lf 7047012361) (lf 891806189405683720) (lf 7047012361) (lf 7047012361)) (node (lf 111225898279995991730552880) (lf 6936804531906789441586) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 10939924496))) (node (node (node (lf 4630618117) (lf 7600815242275805528080) (lf 4630618117) (lf 4630618117)) (node (lf 3020251149) (lf 1004410478975811604) (lf 3020251149) (lf 3020251149)) (node (lf 119311307530437) (lf 990868890009862156) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727329366077) (lf 118760544010310) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11745222795) (lf 16912449560) (lf 11745222795) (lf 11745222795)) (node (lf 7852236857) (lf 1004410481391730744) (lf 7852236857) (lf 7852236857)) (node (lf 16980353237) (lf 9002857866071852417044) (lf 16980353237) (lf 16980353237)) (lf 3457297)) (node (node (lf 10330428900450345598984) (lf 9150368781461153497132) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16980091067) (lf 115455701016658) (lf 16980091067) (lf 16980091067)) (node (lf 15906726059) (lf 118759201587248) (lf 15906726059) (lf 15906726059)) (lf 3162451)) (node (node (lf 2214830105) (lf 131955757547606) (lf 2214830105) (lf 2214830105)) (node (lf 14698504331) (lf 891810587452260360) (lf 14698504331) (lf 14698504331)) (node (lf 16309182643) (lf 891810589734125618) (lf 16309182643) (lf 16309182643)) (lf 13087506460))) (node (node (node (lf 13356032135) (lf 100065222246416) (lf 13356032135) (lf 13356032135)) (node (lf 129754989961356) (lf 1004400584578973734) (lf 129754989961356) (lf 129754989961356)) (node (lf 134704470204565) (lf 990868890010124300) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664527037) (lf 14496366672) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 82209907429036952849072136) (lf 102265050841116) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 828762948696850582) (lf 909834883244310596) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1925349) (lf 1062930883168305172) (lf 1925349) (lf 1925349)) (lf 3440927)) (node (node (lf 8043618171440365453450) (lf 138550008840236) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 140750106329248) (lf 1099008066416705644) (lf 140750106329248) (lf 140750106329248)) (node (lf 16175177957) (lf 103361072824368) (lf 16175177957) (lf 16175177957)) (lf 3178861)) (node (node (lf 127005338443943) (lf 122607492284424) (lf 127005338443943) (lf 127005338443943)) (node (lf 129757137682572) (lf 1062952873400696840) (lf 129757137682572) (lf 129757137682572)) (node (lf 1135043461982863588) (lf 9003074055346641010738) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 1135001675037114412))) (node (node (node (lf 11476787339) (lf 9150666003643397701648) (lf 11476787339) (lf 11476787339)) (node (lf 26941189365777) (lf 1062972119015325738) (lf 26941189365777) (lf 26941189365777)) (node (lf 9076798002144061571270) (lf 8707628896098669903892) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105591)) (node (node (lf 12013756563) (lf 94569274638376) (lf 12013756563) (lf 12013756563)) (node (lf 136901614297257) (lf 118760544133190) (lf 136901614297257) (lf 136901614297257)) (node (lf 7852630117) (lf 882796791798988838) (lf 7852630117) (lf 7852630117)) (lf 3211569)) (node (node (lf 103914654638229) (lf 9150666020136072118318) (lf 103914654638229) (lf 103914654638229)) (node (lf 1630279) (lf 891794094777597960) (lf 1630279) (lf 1630279)) (node (lf 16175194287) (lf 6979977264) (lf 16175194287) (lf 16175194287)) (lf 3449251)) (node (node (lf 57727112241161) (lf 122610311200776) (lf 57727112241161) (lf 57727112241161)) (node (lf 7583965201) (lf 120952453726216) (lf 7583965201) (lf 7583965201)) (node (lf 16577781943) (lf 1062950674377801784) (lf 16577781943) (lf 16577781943)) (lf 14228676692)))) (node (node (node (node (lf 1335429) (lf 1116971880478343184) (lf 1335429) (lf 1335429)) (node (lf 129204361732267) (lf 990868890211549196) (lf 129204361732267) (lf 129204361732267)) (node (lf 1744981) (lf 765688905688498188) (lf 1744981) (lf 1744981)) (node (lf 8255135803) (lf 8707755023276515573828) (lf 8255135803) (lf 8255135803))) (node (node (lf 11611119757) (lf 11677319192) (lf 11611119757) (lf 11611119757)) (node (lf 1089973376620322978) (lf 1004410480989077554) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725718605909) (lf 8707664924895688933396) (lf 68725718605909) (lf 68725718605909)) (lf 3162371)) (node (node (lf 5838921751) (lf 9298113868637915480104) (lf 5838921751) (lf 5838921751)) (node (lf 1548349) (lf 120952655151184) (lf 1548349) (lf 1548349)) (node (lf 8121098345) (lf 8707755008982864412714) (lf 8121098345) (lf 8121098345)) (lf 3260741)) (node (node (lf 1319067) (lf 119860592590926) (lf 1319067) (lf 1319067)) (node (lf 7047094281) (lf 97859890708488) (lf 7047094281) (lf 7047094281)) (node (lf 140753663541484) (lf 846774591849726002) (lf 140753663541484) (lf 140753663541484)) (lf 94568939094040))) (node (node (node (lf 10000375941) (lf 9297915697060171284496) (lf 10000375941) (lf 10000375941)) (node (lf 3288702989) (lf 1004413777510744084) (lf 3288702989) (lf 3288702989)) (node (lf 134704470319301) (lf 801717704855011340) (lf 134704470319301) (lf 134704470319301)) (node (lf 114852675792889672658288700) (lf 118760544206918) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 13892968591) (lf 7822176177757792567324) (lf 13892968591) (lf 13892968591)) (node (lf 499733) (lf 101162049855544) (lf 499733) (lf 499733)) (node (lf 778331) (lf 882786897804951572) (lf 778331) (lf 778331)) (lf 3408153)) (node (node (lf 6107144219) (lf 102266124582956) (lf 6107144219) (lf 6107144219)) (node (lf 12684992669) (lf 14496366687) (lf 12684992669) (lf 12684992669)) (node (lf 15772246187) (lf 1098976173398310960) (lf 15772246187) (lf 15772246187)) (lf 3424599)) (node (node (lf 1319069) (lf 136354072559706) (lf 1319069) (lf 1319069)) (node (lf 15906463941) (lf 1062947375842476040) (lf 15906463941) (lf 15906463941)) (node (lf 8389599349) (lf 118759201833010) (lf 8389599349) (lf 8389599349)) (lf 11275624488))) (node (node (node (lf 1677860873) (lf 113259361976336) (lf 1677860873) (lf 1677860873)) (node (lf 91277957943850287122137102) (lf 1004413778718703654) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9002984002601856041108) (lf 118756651892748) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445872513900345131196) (lf 129749620686928) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10738606222) (lf 8855392004271011168284) (lf 10738606222) (lf 10738606222)) (node (lf 1107986125593821334) (lf 945863680263340100) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990887) (lf 1062968269248233492) (lf 1990887) (lf 1990887)) (lf 3227941)) (node (node (lf 51129237020685) (lf 100067235512366) (lf 51129237020685) (lf 51129237020685)) (node (lf 614467) (lf 846753699786227720) (lf 614467) (lf 614467)) (node (lf 16175177901) (lf 107757508788272) (lf 16175177901) (lf 16175177901)) (lf 3285391)) (node (node (lf 127005875364007) (lf 122608700391432) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644900102929432590) (lf 118760409694216) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135043461982748884) (lf 882806687403638840) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 12215148598))) (node (node (node (lf 1155085) (lf 774704900767711256) (lf 1155085) (lf 1155085)) (node (lf 62125695688721) (lf 122608163455024) (lf 62125695688721) (lf 62125695688721)) (node (lf 9076798001593970114710) (lf 846758097833033748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056431)) (node (node (lf 1946361877) (lf 6715398561528040243240) (lf 1946361877) (lf 1946361877)) (node (lf 67623924883483) (lf 122608834904134) (lf 67623924883483) (lf 67623924883483)) (node (lf 958565) (lf 118758396723238) (lf 958565) (lf 958565)) (lf 3424565)) (node (node (lf 6936696433977169445004) (lf 113261912113206) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 127008023109831) (lf 1062930883167813640) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911023) (lf 990907372917112880) (lf 16040911023) (lf 16040911023)) (lf 3375485)) (node (node (lf 3825541129) (lf 129757338238984) (lf 3825541129) (lf 3825541129)) (node (lf 102157552558725185994768402) (lf 118761349333000) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528306077753) (lf 9002893916859104002108) (lf 66528306077753) (lf 66528306077753)) (lf 14631329882)))) (node (node (node (node (lf 1335435) (lf 6420169578360718196752) (lf 1335435) (lf 1335435)) (node (lf 8633859947400709554314) (lf 1099000914021089292) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327135158341) (lf 8117333081340843999244) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980598971) (lf 1062957271447371844) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301739535) (lf 1116992771199516696) (lf 5301739535) (lf 5301739535)) (node (lf 3825623061) (lf 122610043469874) (lf 3825623061) (lf 3825623061)) (node (lf 1567320846287716436) (lf 828743702276407316) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3285391)) (node (node (lf 14429642887) (lf 136350717116456) (lf 14429642887) (lf 14429642887)) (node (lf 33539064438813) (lf 129749620613200) (lf 33539064438813) (lf 33539064438813)) (node (lf 108807751488355205487820840) (lf 1098971775352045610) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3162443)) (node (node (lf 1269911) (lf 117661971955796) (lf 1269911) (lf 1269911)) (node (lf 12175256455500754599946) (lf 5369102344) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7852679251) (lf 8707709977384637136946) (lf 7852679251) (lf 7852679251)) (lf 131952334995480))) (node (node (node (lf 1105927) (lf 94567664025616) (lf 1105927) (lf 1105927)) (node (lf 7315234829) (lf 1004418175557320724) (lf 7315234829) (lf 7315234829)) (node (lf 134705007239381) (lf 8117414146134136815628) (lf 134705007239381) (lf 134705007239381)) (node (lf 139105067245789) (lf 118760812445770) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 26939175854089) (lf 9297915703657241051164) (lf 26939175854089) (lf 26939175854089)) (node (lf 93694038668630720082395158) (lf 122610043551804) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827031) (lf 891794097059708948) (lf 1827031) (lf 1827031)) (lf 3244315)) (node (node (lf 10537361547) (lf 9150539918246993887276) (lf 10537361547) (lf 10537361547)) (node (lf 1135011022429847708) (lf 120953259155548) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 13429788193594314408036) (lf 118759604289584) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277149)) (node (node (lf 1466531) (lf 138555109113976) (lf 1466531) (lf 1466531)) (node (lf 15906463885) (lf 118759604289544) (lf 15906463885) (lf 15906463885)) (node (lf 139104933028083) (lf 1098976173398556722) (lf 139104933028083) (lf 139104933028083)) (lf 819749701120606252))) (node (node (node (lf 1138699) (lf 9298113855443775946768) (lf 1138699) (lf 1138699)) (node (lf 131403384971407) (lf 122606955397162) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804250415315) (lf 1098955282677825548) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445872510601273245884) (lf 1098999269853921372) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 3422724115) (lf 136349911810076) (lf 3422724115) (lf 3422724115)) (node (lf 8120639543) (lf 1004423676336767044) (lf 8120639543) (lf 8120639543)) (node (lf 1990851) (lf 9003074038853966594068) (lf 1990851) (lf 1990851)) (lf 3162407)) (node (node (lf 85837127663781805736280084) (lf 9297996778346138517550) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 76972793364488) (lf 1663171) (lf 1663171)) (node (lf 9298240007368016167084) (lf 107759119401008) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3506545)) (node (node (lf 8486322021408760414342) (lf 122609103093768) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1071978770998051014) (lf 108857020432392) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986667575) (lf 118759604486200) (lf 7986667575) (lf 7986667575)) (lf 12483584058))) (node (node (node (lf 9887652997286160605194) (lf 783718697226534936) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 62125695639569) (lf 6375997488) (lf 62125695639569) (lf 62125695639569)) (node (lf 136354006221012) (lf 118757188304916) (lf 136354006221012) (lf 136354006221012)) (lf 1958111)) (node (node (lf 5704491029) (lf 9297942731852075089960) (lf 5704491029) (lf 5704491029)) (node (lf 94905178124558541550600218) (lf 945866978798223434) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443547845) (lf 93463857463338) (lf 16443547845) (lf 16443547845)) (lf 3424567)) (node (node (lf 8117414155484147122316) (lf 131953610063926) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035941177349128326) (lf 846767993437601800) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129722695761) (lf 129756868476976) (lf 62129722695761) (lf 62129722695761)) (lf 3539325)) (node (node (lf 12349415590) (lf 1004393985764278284) (lf 12349415590) (lf 12349415590)) (node (lf 133605092925651) (lf 129749620686856) (lf 133605092925651) (lf 133605092925651)) (node (lf 13872528070710125199416) (lf 118759872921660) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 16912769148)))) (node (node (node (node (lf 872488965) (lf 9297861653864642740240) (lf 872488965) (lf 872488965)) (node (lf 3288703019) (lf 828743701672427540) (lf 3288703019) (lf 3288703019)) (node (lf 51132995510293) (lf 846753699786522636) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846119099) (lf 1098997069488488516) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731956875) (lf 14362001432) (lf 9731956875) (lf 9731956875)) (node (lf 958515) (lf 1098976173398679602) (lf 958515) (lf 958515)) (node (lf 121510733455517) (lf 846758099175309332) (lf 121510733455517) (lf 121510733455517)) (lf 3293453)) (node (node (lf 84626873552489231146975240) (lf 9298275998224501112872) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8389107741) (lf 118761349439570) (lf 8389107741) (lf 8389107741)) (node (lf 7181262891) (lf 828760191729549360) (lf 7181262891) (lf 7181262891)) (lf 3359055)) (node (node (lf 1826967) (lf 138552693194836) (lf 1826967) (lf 1826967)) (node (lf 14698537163) (lf 129749620228104) (lf 14698537163) (lf 14698537163)) (node (lf 16443662547) (lf 972885283597484082) (lf 16443662547) (lf 16443662547)) (lf 819744752848519196))) (node (node (node (lf 11208351879) (lf 95667175669776) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884109) (lf 122605479460884) (lf 130304812884109) (lf 130304812884109)) (node (lf 134704738771093) (lf 882782498147827724) (lf 134704738771093) (lf 134704738771093)) (node (lf 141304224719069) (lf 990907372917112912) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 44533509398537) (lf 95667980976156) (lf 44533509398537) (lf 44533509398537)) (node (lf 101717107957911) (lf 1062952873400983612) (lf 101717107957911) (lf 101717107957911)) (node (lf 876647) (lf 945837291111841812) (lf 876647) (lf 876647)) (lf 3490077)) (node (node (lf 14698111123) (lf 119858310889516) (lf 14698111123) (lf 14698111123)) (node (lf 12685090977) (lf 129749620686943) (lf 12685090977) (lf 12685090977)) (node (lf 13429788193594314358828) (lf 882808885621522480) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3162467)) (node (node (lf 30239724216359) (lf 81370235961352) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906611341) (lf 891816085010481160) (lf 15906611341) (lf 15906611341)) (node (lf 139104933028053) (lf 1098997068280528946) (lf 139104933028053) (lf 139104933028053)) (lf 11543273516))) (node (node (node (lf 5033517067) (lf 8855419019271705673744) (lf 5033517067) (lf 5033517067)) (node (lf 130853629149326) (lf 118758665084970) (lf 130853629149326) (lf 130853629149326)) (node (lf 135804250415255) (lf 6789167512429386874900) (lf 135804250415255) (lf 135804250415255)) (node (lf 974943) (lf 1099008059235991656) (lf 974943) (lf 974943))) (node (node (lf 10403094675) (lf 6420241649148895789096) (lf 10403094675) (lf 10403094675)) (node (lf 8120639513) (lf 1062972120760156228) (lf 8120639513) (lf 8120639513)) (node (lf 7315726437) (lf 6936777503711955402790) (lf 7315726437) (lf 7315726437)) (lf 3326251)) (node (node (lf 86322065875085) (lf 119858445107246) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369674949) (lf 801722100888010760) (lf 15369674949) (lf 15369674949)) (node (lf 7449731119) (lf 118760543928368) (lf 7449731119) (lf 7449731119)) (lf 3252619)) (node (node (lf 3825541159) (lf 122609640030216) (lf 3825541159) (lf 3825541159)) (node (lf 8781650092016033906830) (lf 1062958370958917640) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130743) (lf 1098979471933440056) (lf 16712130743) (lf 16712130743)) (lf 1135009371618508858))) (node (node (node (lf 9731940491) (lf 1116985074618007576) (lf 9731940491) (lf 9731940491)) (node (lf 1466419) (lf 122610311200816) (lf 1466419) (lf 1466419)) (node (lf 121510733439179) (lf 1098959680723877908) (lf 121510733439179) (lf 121510733439179)) (lf 8658067569)) (node (node (lf 954848892909928580) (lf 9297978760649094119464) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399583387) (lf 990902975072010314) (lf 103916399583387) (lf 103916399583387)) (node (lf 16040911047) (lf 6936777505910978658346) (lf 16040911047) (lf 16040911047)) (lf 3391803)) (node (node (lf 778273) (lf 113262180548666) (lf 778273) (lf 778273)) (node (lf 7047012421) (lf 1098969576328445960) (lf 7047012421) (lf 7047012421)) (node (lf 62129454063665) (lf 1098999263142838320) (lf 62129454063665) (lf 62129454063665)) (lf 3441023)) (node (node (lf 12349415590) (lf 882782499154460684) (lf 12349415590) (lf 12349415590)) (node (lf 133605361377491) (lf 6567707499954620760076) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303956283577) (lf 118759873118268) (lf 141303956283577) (lf 141303956283577)) (lf 702640708586242064))))))
set_option maxRecDepth 524288 in
private def p23542 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c8a011c0231d411d6e2738eba8e7b0b6474b424f867a093a39dc34d1ddd1c9628f8eda8e13139475c424d867a09321cec34f07390aee19d82ba87330d3c1cc42b786760ada179c33905e5094619e825086bb0d341ae43ed86a20fb21f9c35107e50fbe1a883ee879b12cc1e647058e121c1237dc7090df51aae38486aa831b1cf40c646bf8e7a1afa38ac73d0e491aa639e86a88e0f1cf438a46b58e7a1ad236ac7070da91a8638386a08d3f1cec34f46ef8ece1bba397c7670e5d1d3e3b987708dff1dcc37f46ed8ee61bb2364c77b0d911a563bd86948e5b1dec396471f8ef61c7a37ec77b0df91bce3bd86f28e871d3c3ad47378e9e1cda099c75f02651cd63af87348e331d7c38c46e98ebe1ba234ec75f0d391b9e3b686e68d871dac361468f8ed61a3a393c76b0e4d198e3c086628e831df4331473f8efe198a364c7790cc5130e3a184c28d8f1d0426146c38e7e130a0c6c6c903191ade363818c8d2b1b0c0c641338d6e04ca003c695000d1a4e34980068d1f1a3c00342f186720bc217ac33905e90bde19c82f688a712c422943cf89660f3a1cbc34f072d0e6e1a7839a872b0d3c1ca43f186a20fc2083c4b5020d3c461ac8f109da7141c769440d8b4e1032015c34d005504c619c81309d9312d47644e81894a3a021efc4b907bd084e0da8212842f06d410b4215836a0852241c4b509050eae1ab83aa9cef06dc73b43d989720f621ebc4b907ad0f7625c83dc880b0d6420241d78366075a0e9c1b303a507660d981d8843306d410c428d836e0a32148c1b70521101e1ac840683a306cc0e8437986aa0de2237c4b708dd11b625b846c88d712dc235428f836e0a3a149c1b70525086e0da821a86f70d541bd437786aa0dda1b9c35506e50dd61aa837488170d642054467896e119a234c4b708d1122e25a848a890f12d42434485896a1212244c4b509113c661aa8f189e0306d47804ee1835e3b82752c4b71d493b160db8ec49e4f159c2c84f25819e00fc0ea46b18ece1ac22e7c1a900e2173c0c181549e4707440eb850104bd3c8607181048d8b1b140c64f1f899e171a398c73d0e611bde3b386f69e3b00fc0d14f1b8cf209640d14f19808e141c1bd4c798156029c00e414d98f235140a68c2688130d6420446c18e121b0278bc617060d3c562b1856109b51d963b387649e27199c336864c8813169c07484088dbf1c1c36f4f1181c6102a787c4b708ed141628285010cf13c361ac80e308113c2e30b83089e131a1c1a34f0786b2102234cc73b0d31093e04a824e9e0b185c1854f03827205d2780c52f00d6086277fc67d0b5e18ba77ec1af06853bee12e8ef98ade15ac26d420980b20822705cef91c3a0e1c70546db84561b6a77cc38d070238ba77bc66d0cca182277ac67f0c5d3bce2ce85a106193bc60138eef89d20d7236dc4e90a3a0d3402c802704121b6c1ae47118e761c42776c4f30c8e171a775c6491dd310dc2e44ee7899a133c3104ee5898e13243104e7f8a0e39fa329c6870ca53b8e2ae833d04de025412647518ee21dcc3a84ee186663b7e34383489dbb06c41a44e8b89ce3a2a76dc05f040d3b6605280ca9daf13bc2758e24881b03a420642b986760ae276ac355008202bc1bd4ed3857a39fa144c01d02220a2416546e1896e3a0c00e813503451aee3bd86e08c271dcc35d46118c26184426d4ed183623b3e05180ce99b7336c0f08b969d9b14a42b941d58366075273fc1b31cfd3b2e34582e5069503460d880d087b712e405783da9d9318641fd84869d8f06c406741318c1e04c417a4ec58b4e03a41484179814606c4064417782ee063c0bc4ec3805e05a407e4ec18e921b3a75fc72d0ef61ab275ec1f303753aee312853c9d7307b410f81ba9d6f130c3a3876b0e7d3ad62bc85389d6708dc758c5771d5f146c29c4ead8122057c0b281a29d570bfc0d14ea78e1a1d263af87488db73a9c36d4ea98bd2046416547178e2e3a9e3b5870a805713b4015842306b93a962f4811908d53a8e38b876b0d353a860a7807a9d3f049c74ec5f51d371ad439e87689d3310fc080458f8aca163a74bc33b0216175415d85f50de61dec3b041078c2a121a080c107001a04025acc231045e2d6229fc065012114ee29f84bd0a75164e06e80fc8b1b163433485929d2b146c29e40dd81be03740d14e9388ca17aa1edc57107b5195e25c857107bd195632a86650cad39c60db8e709d2312e41ed4e8f8ed61c5a746c76b0db53a2e313853c8e8b0244395c01501f91a5e34b872a8d231a443a24e898e321d7c3944e878a7a1b7638b876b0e8d1b6636c876d0db93a1621e83648daf1dac36b436586a60d923aac0e308560412353c7550d4d3a0e08981170039044608a811100393a0630a813b090d39fe02381d69cfb12d41cf83da9cf70c9473cc1af069139de07082908b9f01c406045c98b9e13242e44e759832303c11b8cfc983308c4117821f183139ce11b82311859379e2bf857d1bcd39c607085a1052139a61bf838d17b1362e6c58e711cd1399673282a3052a363a738c2ab052a36626c5c2a31b1539ae1518e6a9cdf199409c83089cdb0a7c6904e699cd2362e15882991b1539ae1588d3c9cd3361c14f8dca9ccf399c2be85771a8d399e6a4857f1c0939966c482991b91398e01f80430345398601781049693008401480251691) (q (ReplayFast.packedGroup 6 0x2a748388169142a0cd414f8b450c8e2d0411b88868ebb41c40b48a15065a188c59c866b0cea0384149876b0b2a16845948b45082613bc01290770bda18142da875d0e220d7456d9079806610f40815077896e41aa83ac22f150541c6338866b032a066c55e865120e241d40ba802f05322a740708103087e2cc283ad0710ce219ac8338650a0e700241ba5071957a0abc51f5069a0d22d141558ab0a0df229c2d788a4a0db21c44508493114d41ae23c8b30a0d32ac483482a305520a5455e8a3f153a05a42d080e1142a0a4c19482f914ca089c443506995620aa451f90679d322cc2832c60708f1157e04e855e9fa712dc23a8b308c1f183c7e98130a0c712dc44f50619662278c1c78b0c937b26f450a4407896e12d40718406a0bf0d642064a03896e17b423c49f794063c644fb49bd871a26f2818c51b09d240c201ec03d0381417605e80749f2317547c8505b8e82416637f82f4a0af0a7c1598b5ea0ab0be415e828ca00b3adc80246df8a3e0164113839b0e3a1b7c35086d5040e01d413581baa0a718542415051899e075a827c217099a0752826c05b00e9412e23d85dd08e9412617c82928733016c28d8398841314741158208a08f0af40eb50458c2e193a821c2bd052141062f48fba9d0f016c28d8e87073140fe01684f106b940f63008eea8b33036c2cc83f0a07713cc2e650398a3a14f281bc6010b9140d636b81c0a067147429c503186ba40be7538538a05b105c1ae4fff83763ffc369502b846e06ea814c05b08fa0e6a813cec10a71409603c84931d29408e2cf8f06a043091c120852704351a4637b86b681ff05b407f45178d22145a80fc10d1f72407674d8122a037133c0e95019887e182280bc4d30b8d10ce2cf80e308663c1a80ac28f051a133c809c01303b1404602c8074a01f13340ec500d8a5e01ac10d500b8e62114a804c4b3013a0632803c507008e0762802c5770a71400e02d8078a003115423a4fff8e220d727fec69d00e93fee26f8eb49ff316841474ff780b201e234ec69d0d9d3d7e0198f5e9feb1b3434886cf0e92139411885790a7212fc28b4ff388aa3c327f8c0e302053d7e27b8f5e9fdf00cc1b24fed867218343644403899e0ddc2014feb836a06cc12e4403880611ba7f4c6890b153d2e2d28f4a9fcf32541598dde841b007463c820c9fcb16ec2e18ef89fc7051430f84869fc3027c050801c9fbf04b430682f49fbb0cbc1a442bb8bae043c15d4fdb83623f661748fce9faf098479786691cf53f5637b87009fa71bfc3a04fd19b0207ac5fb4fcf8d160d2a7e6cfcd03e607ac69c4fcd972207b45dd4fcb885211ba7e4c4930922267a7e3c2d90216175415d4fc5846e08c46144fc39b0208bc62a4fc1846a08b46c04fbf910e250c495850f0e793ef6287891e98a3314411b8231184931466bb822f18a13eee08c846e9f73174c2f94fb7899a086279dc903123a3cec4594fb582720c2a7d9c13b074a12227d8c6650b213d560278f549f5f021c0684fad8ae202bc1ee4fab983e089c67a4f83821e3e0a06ec16701b93ea60328fa78a4e085a7d2c21700ce01940664fa38b42172a35cc10f0bae063437c82b8816f0fd423540b5825a0ce40d480b702aa02d405c86b70d62047a05bc6bd0d721ac434a80b7023d3e5e7cb813f05193e8627985c69f0b15c47c24f9f84b606741674f979d8a3e5c147452d8a5a08627cec0ef034e055a318c60b0c613e6e35a86f88eef1ddc0ae4f2d9e5a055a7ccc29f17413e5e2d28486826b04d407c817082630a040984f93821e3e4a7cac0e105193e4e25883390bae0a047c8c2b91f1f1bec3314f8d84c207140e682ea9f1731e41304f819f020fd433684869f130d641ab84849f0f0a046904f85815e09827c1c5d705713e061fa848508d60e9c7414f7f802603f27bec39f1ef51dee3bd81549e6b3cd43914f7b8cca19a47bcc4891eef066474841598d820562796c6bf0e05030e0948f2d01853dd635886b69ee700bc29f462f8d8218ba7b8c02f01210836106825e82130ce437e869505ea042413f82ca9edf06642444f6d8216048a7b5c507008e0de27b4c3f506f13ae61918eb88ef302bc3bc4f67810e3b627b2c06b042d3d8e0cc80ce9ec3140c1bc4ea18c2a3a827afc44706c93d7607081029eb7080c1854b7997d2078c5bc4f598952172279fc5651e6d3ae675c820b0692063c0c98f3e9dbb1a3476e4f57826a04dc00e4f558216049a76fc1b11dbd1aae28980510d553d4e09a80f902e53d4629e8f4f8d421d327a6c5e10cf13d2e2d186789e9306bc7a3c68d0691157e2af824c9e8b06bc7814f438aaa091a75cc20b0cca19a418581991d713d0610582429e7f3ae479ec66f06153cee096860d05ed3ce627b8364982b08bc60a4f378d1a164279ac72f08a53cce09d8ea09e63022c07d81709e5f096c130856b04313cb635886a49e571aec3514f29813a0f3a791c23f01a13bbe2eb810f08a53b6e2a7858c9d77305410f8c22827b186c09e828b06193ae6105825e8eef1af435881228d8b184c36246c18d821dda756c13b09113a861cf84889d2f051430f84888f0303c40ab477f811203323bec54b0b1d1dee30986ae8ef315c412f46ab818e1aac2c347738d2e1c3a3acc43902011aae35587588ee3159c12e476d81d21dae2d382928ecf00bc756475f8366) (ReplayFast.packedGroup 6 0x147475a400780e6001c15084e5004a0fa40f3885f080e01e428ccfff166501e603984e5004a08bc42f840700f2214a203c6d30e22101c2218445087214620f3c00705420fa40128a75150e146c11b86c314de05b429e810080f3146c02d840700f2103c221844503cd1b0e0ca866b061e0d221f4c9d7077201cc203885b0d860fa456849d780e6111421c83b9004a139420385190e261b5442f8a7c939f038407e485f804a139411781ed03750fa6538806f0342065456680cd0afe02f425b84b507d1216e33586770b211b0e39380728a7b001c1508443081e01cc26f84070a7a2be453a8ac906a215e48178ef08a7b001c15084390886103c0398ad5206215dc2bc8a7883cf0d3c36586d30e220d745688ae103ce165c3614079896a1b4c367869f0e9201e429e81490c4612aa429cfff15f90fa6429885f07d2216a4e5c4e51d79271e27281ba938b05b425a844520cd239629382188e4f0e341c489da880f10b4203451995aa2cd48168b20800f001c150c07314660e3c4e040078542275c00385190e4e0d34838866b0cea181425a8b2108fa26ba393c0070e4e41823b5c38316191c9e2f6843d1e1d146657e834d887a3ffa003c9d7054201cc830907b000e0d3427180270a321c9c57c8b070822165c1ae870b0d8612dc25c84fb09f2293c78c8ae28e4f01cc271876b071a1c9a3b5c027082240a438b835c8e4f41ec4ef451993ae0a84830800700e641ec28c838d13bd14664eb82a120c2001c03985190ed516667ba81208a33275c1509061000e01cc28c838d13e5146626082a113ae41840038411004e01cc271835d0e161c9c23e83f101a6166428f851b0e1e1cdc3a18519140616d4314838d138e272c4e289ef20ee0be411d800b0431001e0038ac883cf12dc25c84fb09f200de5268f191589001e570907b15a2104c039866b0cea28ec3038007158a0e1c4e74007a0f62b4423e805b00de12dc0ca819b096a12e478c837306ea29342678009006e004c4e7801f03ce001c54782931cee03f4173817506520be4472822714b5001e1a7859901b6001a51bc4b70972294478c8ae8942b12dc25c8a551e322bca4ebca15146e275a51dc4b708f128de21e8b2c945f00cc36fc4f506c90cd65298f1915d50a8615083350dbe275a50acfff165927ae293855693af01bc1e1476b871a275a36fc4f71fdd0cd67ff8a38854301bc03981950336103c1508a3b145e05c402d8335148627ac36f842f144e138c013835d0e161c4c35086d500f2054c512876b047628643848a1a8dbf28ec0378195033605c425a8a3708fa285427286df144a054c46946df804a08ec50c86df1435285625a893e93d70a841178a1a8b3311f42cc476b8c8e1c9c747840f066e1dac51b847d2052166428f8a1d05f228623b5c42914710cd602d840f00e6137c28d876b146e10bc513802706ba1c2c389870d1d1e1a843a4839b046e0cd23b5c51b00e640a47478747046e146c26f8eb5143510362d0836b81c20a4a19ac05b20490a8621f8447081e01cc272802505422b541ae87130daa06ec0f68a7c854308bc53e40cb8b424122039cfd300e60cd425b8b31087e28fc23c8601156204744f5409b8eca1cfa039cb450ce219ac25a807315b6026c59883bb16723f4c2138b2907620ef45828b410c9a11f431289b0813701cc56d8b311ffe27ac04d8b39142a06840ca819b087a28fc0b8814f162a032c05d881c800f1a5c003409b886a2cc2039cb4500e6103c1504073805a2d14159836b147e2d1404d8597081a13b41ae870f0e861c4c35085b514ca2ce40398b410c4e2af40b6876a80e728fc59c807302921dae3ac8b3080e70efc1d98a15162a2c1402d876b00e5299625a84b908fa124c3128b05168241ac1db85250756299450a8057044e01e204dcb45096e12d404d440d968a12dc25a8aef01372ca41ac840d153a2cc404d907b8856101a577cb4509da0d7438787430e161c9c2cb83f101b228fc5778b3920f616d42f68b3108723c3a83dcb39147e2d143358675096a266421c85af0c0a26ba577caef168941de07e814909312bbe4f584ed06ba1c2c393859707e20364069870f0e6e28fc25b84b9093205241c08aef01f90a862118417054228fa839c4f708763fba577d07315dd41d62678290a0e310c4203506b896a12e4834c06b0a5e0eaa833c64909552a0e2d082928ed702f45414335866a2cc47e98439147e10dc3b55063802202427ffc4b708e90a862038b2881370a8451f40998132026c3474335866a229c59c84b5066a41b47ff8887065e417e335819506913ffe7ff831d15793ffe59c84b5066a41b47ff8a83045e087c50a8a6502d20be451f829d15393ffe541823116823ffc10f8a649fff0874293821900ca08bc50a436b896e17b48354335866a28fc1b5876b85662d121b5c4b511420cd451f829d153a11dc5948b3906d63ffa23bc4b7096a417a1b5c76b066a28fc14e8a9d20e2191c5a084eb005241a483184b7096a0d5c2068b2901b20fa41f5836b15de0db625b84b509720dcc1ba84cd00220eaa1b5c351096e12d425c836d06d62cc4300847708762b6c1ae870b0d861a3c28c805707551dae25c889a866b0cd4833876a9fff11f4582476b866a2d143b58a15005e03f4070829f15391dae3b59075110d1dae19890708ebb00b47ff43358eba))) (q (ReplayFast.packedGroup 6 0x212416f82d71009212642482d5101d379e13a8828912b379c16f82d71129379e4be82d5115137766f38ddd0af2376a75ec4c7098a05e475e80cc91bf018c46f4841908209d41348273104540be2b9902d814a3b1a7e9c14506193a7602381d49cd3010c7e946ed8b8221f407a890a8d27175474e8a4682671bb437a40f38b6203d466840798b5e01e206acbf11cd22f3a02ecbe117f20dfc5ea40498b5e19f404b84b3035617cc3b487610d6a1c540c68fed0d92048c09383cd01aa017430580ef01e60124099869291e7051409d8336908323cc4158265108123ce133827111e53aae022845d06f1299617d82928db31b645328eaaa05740b4415826520562102816c26704e223cc815c57106ee290a7c9c60d1f2540a672885791ca53aae2b8867706f63b540088eaaa01315e470b5005a0124012812ce470af2392236cc5710db129962b8867708ba29c400880ab14c940262bf857d19a54016663857919893fd633e85af0be53fce00490629fbf0be44eb4fdd906e09dc4734f2f8e2a1da246fc163012120c646f826d04ee20c2758c02f1d613bc626384c51de1220e137804f11053aae0228a659e5e3aac12d46d994e20dcc00880ab14ca3cbc17f825a83831b640e04fd38586075a46fc82104de237a7e1c04706ed2486490826f10653eee207847a99731a0465c4fb385fe086262bcc5701722fe27d8c80304ee21d27d4c67705220a3c17d80e503453e361b484529eab0c9c1494f33824606040aa4f318a2a23a2787c67702d2164a064c19d01913bc676880cf1d7b02942b94e0f870e0e347074eb583620d2a759c50f124f20ec13789269273312c05c8bea926f24e42d789369d6305a43a24ea1802a0242740c4a70c991dde0d387769cc32dbc1c68cb09c53070c16648b981ea22e240ac27710293836300847a80f717542fa407780f6000403b4e09828a122a6d4c38b1bf132e62ea85830bea321e3b2875297bb028c12d4bd784aa15ca5a0cb4111d12f2e2d985b112992d162b88a709667131c2628b329683143c47549a3857a268c8234b399c320e345f64b3384aa0754598c011042d2cb601f804707b22ca61d88a42841b3fac10646b989621ae2590c66f1f61135e0558f8c8513135c1444b1589d63aca0f3c4e703cd2c360f68ff4960f3f147e14a4783563d5251fca47147d2c16012902a95fb009c1ae4af989be3ac2578c33d20112bbe2548f30956b08ac55a4ae98d1a0d2a0e4c115039128ce2f48a32939700844e54ae386323f7a56fc42b1fe52b6e2518fb295a312847504acd89463cca564c23d1f5112d625a8e80958b063c0cc80cc957b07a47e64ab580b214741034ab1835e3f72548c49f15212aae2ea82b8953b0194030825e95230fd453e4a8f877a034253ec13b090d29ee339866f0b523c5253ac04506e929ce0cb819102e1100e0098113080514a629483e307ce2642294c84f07c221821d5c529075529c627f837694cb19cc25b811708da296e02081a2839307241664a5794ae296c05d80bf1849296e5a980bd1731295e6b18be50172311252ac2af0532322a521ca5514ae291c1c38a4294af295451f8bcd07062f4252aca57148e29545214a57947e2f2a52aca47071e3822521ca431c29291e1c58a4694a329441bf837d1ca1294671a83891c59293e27d81c0949b293414e82b31b6d2936664829f1911292e525829f053a32e2525cc87056636a2524ca491b8a0acc6464a49853e0a7466a4a47871a0e047144a43871e0e147064a3f947e2fa41bf8bd6947f0e241be8bdc94773d2c1494a37897202940d14a339f760464214846c94371cd43944a19896226a250ac2810569280e2c881fb0ac607624fbccc3056639324f7c56909b5277e3378e9093af019410c49d38cd219bc32649c38d0618123bfc0a503621dfa0d6c1ad1ecd1dae0d783468d871b0c3b58036928305a403282391ee124f613b80c690a7168482146ef8b42171a361c6c30dde2b341c180368ddf10ec7ff409b81363ee2361c37f006f270c3618a1510a60e3451b8037087a0acc15046c39282001c15086c3146e10fc203893d0ddd250615486ef146e180451d4037896e12e401b493d805e0a8c14a8941127a05a4082c0e10209270e7ff8a36937b0dd40048364928312dc25c89409347004c148493d896e12e449e4941956a3c64525493d95223c645234853896e12e44e98f1913851c9e25b84b906e51bbe25b84b915563c6452446c3896e12e44fb453d80ca085a27cc1691cc1101e300843f1e1d0fae4de8a0087d30af4147436d82da04021a8c72714b50d363938acc83cf18942da40798b62268a003c00700e6079c03c8a4306da2bc41bf8b33069a2b7a03cc0791436101c003906b03ce0fa403c807300de19dc335858b048a0d4453d907b14f90d46272835106da29ca1a8c51d09f229e41a884b7096a15dc802893d07d6250228cc2b50dde1c02203c00720d601e452b43e9846e089c53341e780e61c9c00383af14e201e60128073000e12d425c822f10be1b4c34f80790a4a0ebc1d5872700ae4174566407980e6217c3678749045e1394003906b03ce286403c8a4283cf41ac03782450cee19ac2c58073045e079c1f4851883cf41ac037824510be1b3c3a486d30e2208bc01284e5081e41ac1ae81e7087a2ccc1f4c5791285079e56f8a5b00f3) (q (ReplayFast.packedGroup 6 0x253c1408952818706ac03880ef01850bce37982f29f230b7c4a38f8f8cfa24cc497892b096618341408f7582163e42179c6fd056e092c1794d139a260e346844f3582320b3a787c54702f52d4641b826b1245292e0f68e508bef32cc48a417b8bee05ec45142199492292c1c3863282f73c3c13485f7111e3cd405184c91e6a06c4334834902f63ad41718fa9043213cc5a84f359e1e09d42fb880a9e1f17dc4434c4987c231220bdc17b0bee3ec4139827510013c1e48e827110d1233e07780f5119d30261178c08917303bc45c4ef1928a0b644954ebf8baa0cec33485591cf63b844c289b50502183433e8ebd9f1e2aaa6f3c6690ab239ec770884b10ca18347f685af1bcd183e19d860e9d67321c4a14e9b85c6070c0fc4e2b85ca181a659c86104e2250a413c82704ea23825a8c66903620d2475e8a65149a15fc524473d99aa0e24659465b8b5e19f435786b50e9e1da4316865b0be51b665a286d88bef17dc0bd8943190e15c45a8821909ea07ec0e2873c99730b8c1004c11845e087c6084c8790c2099c4b04b5182f617dc10c84f5098a20c42b88529187623a4415902b1486013c00480110156411c5a2822f1fae14fc5a84c498a1e32e22fbc17b1c5620c42b8821909ea13142948a431876411c5a2837704ae00240088fd70a7e17dc11788e68bef2d44624838d187d160e2c18c870bed39a62d789469cc319a433982e90c0d393e727827504de248a727c83f04d220da71cc29f175938ae10082e902f60b8c0fd81bd1c56251413a88629c5713f44958275108d382e79a83ce824f264409389a69b8709fc7854127821a303475f812699a7044c2054c0d821a303261dc1ed187531a60cb82ce98ab042c5554c438912120c09f8f06987707ac5f44c33821603bc3bd4c0d86d2174c229477b834e1dec0914ab5843e31a239eca7114851bb60c383ce81ab382c06a44fd8a1e1cf210cc6ed043e08c410c8ab509f92dbe016835c956b07ec12a8c0c89fb1bb410f823109fa131c606853d01a129960178f0e92733dd4091492781ce068a490c3e11265220e74d81268ddb1bb44a1483588f60fd423c472597aa0acc5b246ed89fa086406886ed07c240b449946ed898e131481781fb09ba15c40e28a71166615e4392457b824e3a6c2f944fd8432249c263866909fa15c42bd8231183208bc3768215042e39ec17c800b002a30cc07e8a6489fb086449384c7098a15cc41a84fd183120ee08c82cc906b0864493857b8af6250a40ac6cf0dd209ea2bdc8150af51a7677085c88b0310e41b6457b83b613740fd85810afa15ec2bc89390d961b3c74686e91892220c124825504f22ad405c8b8a8b0307ec0de820105d20b8c34e857f0b0220d45fb8c550ae202e4490469d83f606f410082e905c61a745fb8c550172200c419883b0e7b1a0439e469d84020ba426e869d1d652d5e1c58bf6960f40d4365493983762c140108b568d3b076c6258b6f12721a72493c219098e249c118821f160e14f4606cb8d1a2a0e3c68d4b078ae22c1a493c92712852cb62ea810b0091249e59685790af615f41188c0d110708040fd8be905c60ba40de888312432484493873d1005303659685790afa08c426e872496530d141a581af066d1c962b8824903b607ec5f48255038a00846898a7103761b2c7468725165238e25b7c1fb04aa34542bf8d1a96b32fdc71083811c652cb626384c516b215cc262820103f60b8c59681d896b315c40fd81c514e214a4599cbeb1c9e0e1c7154b078a52345427ec25503f500f627e803c906b0f9c1f0883494cb0a746034903999a0a746dd477581ce2992373c6e70d9a06ea34ec0250d3a404203bc02500ee1a7634e81ba82bb2dbc14e8bae80fb19a40d8834900fa058c0ae46bd9b860a746694633a0ae2dc414e8bb08be32c1c5b64219843205ee0d88ef082bb06c43348eb5014624947eb415b8be2056c0bd815c8be316bc33f86bd0d7e1d943ba8eff0c66196c2f84333805206ea10cc333043207744818231183208bc5998c0c9207240c4a14b07853a2eb2481c8ab043122f62fb87690d6a04a6094817d02492056118822f160e15fc6254219843213dc473872b846208bc5838c43071a2d6210cc72b11ce08c460c822f04320be462c829f1865086626484c704623064117821918b2005414f829318651cae47386ed845a08c41178c3a86670ccc55e8d1d12290cce418872b1d620ccc0f681dd03d620540dc8e61117a1bb4444481583d607740f68eb104e6398448188149cc30cfc262816316fa249633786770cd219cc7348f1a92073ec4376c0ef16d90cce3958eb1124a13dc68e88e90462087c19988b310fa03bc7308cd2866716ac18784c706660c9448e89d71206319c30686ed053a0bcc48d86fd0cfa379e3b7862c9a3b379c47349258e563ac439584c711ce08c410f892505660a7468e8fdf1b8d249666b8c67053e275c17c8c8e90731bdc55545f18af217c2395c669069239e40c881930e5620e445581b9128522ae1398277106d20e63348e79107223a4459887d045a08c40778ca49073205441c822d046209d465280ef100120e640a8fb101de4012395c6770ece00bc3954815907209cc40a4839902609d44554831908220c4474883904d62492823c4c5168a131c262857320630ddc055825a968b3a740238b449093) (ReplayFast.packedGroup 6 0x15d624d8ec8893f042c2ea81f7024624e442886ad0b5616bc379886505723cb4193828110950aee24e83fb1f2e16a215bc59f0b7611ec04c42838462087c63341dd893e0a0a092c1b5036606dc7cf409b9e0e09cc13a882e807b026c2ba8125007a05ec0ee42518ce60724754811914e2012c23741dd8ac615942b08e6103ba16e479841dd85d219a41a286730c123f640d78191031e398423a8f310ce616dc2cf833708de3bcc598837682af16842e684db00363d52092c5750ac615942b0809b007a05ec334867315e2049475a82e505a224cc4918f3111ce24ac0ee81bf12760aec2eb900b0df104964438af10cd23ad45788575013600f4473893500a63b7417282d10aca0c3c33786690ab224cc491892b013a03d408581bf024a1ab435786bb0de6184c12882b7040609fc140892f1cf60c3419388bb0256251c0d3849502ad15d62ba89429f1f03d449c4e81899e134c2b94e698d6e3c52360c1570d823bfa5a8ca7108dd24e608585d50ef520e624e8ec8822b0b2c164811503a9026e04d88868d6f16ec33786691d01026e4a2866916a206c41a48eb505a215d401e89431246159419e89330966027404d892b021624e47708327117624bc0d3812d050220e435b493992460cf43348eb505a215944a3867d1256175408585591cd23e3c73d8f8d11751f060ce80ce813700f4491857512861594499809d096605ec3e087bd1e2a0cf42b185610cd22d4475a82d1036219cc3df8fa51e4a2a7c497809b1dc222ec0d380ef025a419c49d810d1271026e3348b511d6a1efc2ba89430aca24cc259817b0f821ef478a803d12460cf42b1856103620d2416885590ce6251c734867d1f2241c473d892f0c1a3c94833809b127541c64a3867d1cd222ec19b81a701de0a1c80f893b02320fdc1678e9d20813e463348b510f7e239c2e48f908137174c04d4e818a963a0254fc66f0ce60a1c54f82cea0cf0464167804b20820ddc02080cea0af19bc1fa9041090613fc1cf8ecc9f2311ec82b4b5196a22512787c31301692d4601e8837110e2d447878669069606bc45d8345061e06442ba89430aca24cc25981ab05be03bc7c8892b021617548334f918aea250c2b28933096605ec3de87c11e2a158c2b0867303920b2c0258287125e02d4086870712753c3e01e8923067a15d44a18565110e19a42ac82e31e1e3b8473d8f909e1f0b8c49585d5110e042c16885751286159449984b3007a248c04a833d035622ec0778f0f061e419e05a892f064e251c734867d0ef53c3e443810b0cde19a41a4818f1e1e1ab40914f0f8de61a5415c812d04fe3c3a666c18f06912bc601e8b508aeb15d4443470786ee41022bac03d0aea1c1c7ed8ccc953f065c1864575928a1c1c01e8a9f099e15d4269857303623d9c578506381de0a0481ac1231f362aaa7eec3fb073e120a7c6c1a71de303bc3bd4a9f8cd23bc40bd8f8d1dc239ec2e3828f128a19a43838e7b1dc23ad4168803d0ab22a7a7c6c94515e319a438381b106920c3c75a82d11de200f449188bb1256069c08580ef1f1a0c9c497812d05022aac37c86bf15e20554499806f1db13e3677886690e0e3ad445d80ef1256175408581a70d020b44734877a9d7b00bc07e45218a42155a54fc681124624bc49589471cd20cf4140860d0216175454f8ebc9e5b19bc33484a70ca13bc6383803d0cd21efc666431995c60c640968f2c9c1729c48204ccd91ce3266136892293df11ec07947bf85c63ad2383c03d1c9d1b962b689ee8b330a1c165403d807a159c4a144fd993215e464b4391999e15e4666428387f629f2087c10f1f1907de07a85b10ef5077623883f7013311ac233811706ed01ee1ac835508cd012e0db83590b4e136a01ec1dd03b615ac2b7857102f615643398e9b110e24cc4958f3109660f8419d810b007a3f6c7ec82e9106e06940c881af009e025c0fb88bb0096382c49d404b88de0fdc1ff8935127e03c40978598807b221c495810b07c21efc12489451de2143c34084fd00f61da43b086b50e0e1c543798a47155609e437286d7007a0a0c1e7839100960262419c2d510653f5e14685a883ef0ddc0e281f68f231e3c3c884da9e631ef43e084da94cb07ac31941dd8ace250c47381dd117307ac7eb41dd917219a475a81dd11ce144c0d883490c0207ac5fc82b3014606c40bc8a6516d907762b3894302f622e4442856f0cd206c41a486d91d6a0bac0ee8bdd11ce144c23c85711c5e40d44994bdda0820d641fb8ef883bb159c4a188b908f6077447349258a1e3cc245cc5671fb922160da81b317b921be45c888501ee21ba0eec6691d6a0bac4a2866903620d2475a856f0a2207746778925057a36ec14e8ccd02c2040282ec59f0b95415e0f68e5aa09319242e44fdd9fba250a823c5470b19402e1b4810f2015243e2d885af121d2d465a888e6a06b0da449d4cd388da334c233502f80ce085a815c48b032e11ba457c0f5115d34561188d149c17043c705418383061dba68ac21f1a29407643d8265111d280e06780a1140540461c9848a9c170da42eb8e0a9fdb1bdc15c4d19843e08c468c4fd783da2fc27d8c1ed03ba2df26e9cddb1ba60dfc6e74f0f861224ba756c42708dd05ee787858d02f512962528eac8ef740742f9418785f208520c1c5d51fd9030e061831b01de060c0c3877a9f53)))) (q (q (ReplayFast.packedGroup 6 0x20740d3826510520cf416f80ef063605f419381571096081409681dd05c6211c0858281031a1c0c17841dd807a317c7588c1082fb3b8440e831b01de0cf43378669068a0d24171818f108e05f40ab884b040a0a046308f9519fd05f6423810b05be069c1858f0b042e01ac13f8ec50916315442e86f9025e06320aac0f31dc200f40938265018601f43348eb31d6a3b7c168830f064e245446a89850f7e08140968977050231547ea82f081e703cc03e812702aa3b743348eb502f605f47d782d10aca158419e866f066e077446c87f70ff226544bd81a701de3c54259809d0216048c35686f30e5a1a5462a8c0d025604bc13f89ab13620c341ff8f650915077619e867d061e0b442b185650ab219cc2d781dd118a1e8c3d388cb0baa3c5425985f30ed21d8439886f30d92303462a860b11a209fc46983ff1fc629ec81e809883bb19bc0d380ef04e208840ee835906ae38243f74221836a06dc7e987ec83bb19f407785af034e3c54110893903ba25d2138c60b092604bc36042218cfa03bc2d781a70b92040449c818393de25c20bec6691d6a0b4476e81b10ac600f4132817b0ce61efc3d787b11e2a3ebc48c867d0b5e0cdc4588287034e03bc80f817d1221055601e826704ca20a42b2884f096605ec3c487871e2a219433e803d063a055442385d5030608c46f341838b5e0b7c33e81831039055633482e302aa2ca2079c03d024e0994061807d0cd23acc48a81b11d6a1efc1688977044203cc2598f671321088606189b50b5e19f446a8183834e060a0eec1450ae90556334867305c60a1c1a581910595049e0938ee1018601f401e817b12c21f243e588bf0ac215942b184db034e0b7c18d80ef12b212cc0ee894f0216088441f8edf064e254c7d4812d15561be435f822f02a9088677088bf01de00f418d866f0cd201c47878953064e0d240c78f0b06160a2c10b8065001603f460041dd80fa030c4b08565024e00f40bd85630ac219a433981dd107e1efc0dc88f083bb25642598ee1117e03bc18d82df04e223c417181c906960d140c883270596254c02580b5021a1c1c4ae412780fa030c09381dd044215943348eb505a215644b288bf12b219f473d84b312a60ce430682b9129e3ea47ba42b980fa030c09381dd044205ec33487bf03620d247d785630ac21e743cd833709b63e947928a9e844319a401e817b1182148473d8157010e30620eec669024e3ad4061807d12c207740d382d100fa08820eec563034e052433481b106923ad4168817b0ce61efc19b87c90f96259478a867d01de16bc143901f12ba05f608c8f25059d049e16f80c300fa05ec33786690ab2049c0be82b912c215943e487cb12ca22fc4ac894f1e2a19f473d8e79096617540ee8953061e183c4af42b982fa09460d3822192ca253c33e85af030717540858ef082fb00f4334825102fa060c0d7834b05c608820c1c03d02f619a4339879d0f36060c78a82e306960d140c88599066d094601e817b034e25842b085650ac620fc4b282710cfa16bc07788f1203e0b8c128895c824f01f4093895b107e25944a781ab0cfa16b47c7412780fa00f4334812704420b8c1a581af117d08864788271107d060e40b8271115905f64608831035e0b8c1a5412780fa05244ad80f10b92040403e803d0b62127c55a8ac91811030e061807d1c9e05f4770803d04d222fc33487bf007a09a476f830f064e3ad41688953024e253a0bec07d007a09cc13488f0818701f401e82690186258a0abc52b0429030e03e86691c9e3ad41688681007a09a413988f112ca1efc4a785d5021616bc2f987610de60ae47d48e7b1f1a22fa03ec56700fa228c03e88a5007a09cc0618ee10cd239e41878e7b00fa15c42ac8681113621ec83788a7113212cc74d85350c1a224c0c1862c818701f42b388a3018601f401e817b04e6055c0be866903620d24193830f110a15c433785590ce622943ca889b10f622643408ef91fca12cc74d88930baa183c15d88a082fb19a406181b10692055c193803d04e60c3c75a82d100fa2294438887b113a226474d85b101ee04b44498a1505021bc437586bf0de61bf455582f102fa08840aa4157807a09cc061807d0cd23ad416885710ab2229444d887b114e3a6c29a8c491125030e03e8567114601f401e8275101501f62b3807d13663b440614127825a026a061c03d04ea01f4431409b845e30ca03ec09b0186159c2b88991096603cc4bb8e9b00fa17da079c669035e0d2c168810b1d7d030e2b3809b11aa069c2b8817b007a19a416f80ef01863ad4079812712ee0bac08581230d5a1bcc7e381bd03f5049e33481b10692159c3f9856f0ae21efc48a86d900a62f7409340f38cd200f42b885670136235416f80c303620d2407787f30ad615bc0bd899b08f60404413858301e63a6c193815712ee26141408c8a818714a4430804f00e2030a413c567013600f40dc89148baf08c41178c068b0705ec290803d119e01e424fc1010b9208c466b407d8ade01f40bc409b9da200f413a85710cd2127c0d78ee106960b4404d8e9b0bad026e340803d04e6159c2b88559104e026c1f0850f0a6a16bc2c1449f95e200f413a884705b2127a578c03d04e63a6c68e45d78cd239e41878ee10d02213c42388650966175429a8de6893f1a0401e8275108e20740d380ef093d) (q (ReplayFast.packedGroup 6 0x1db417a810d06321c0c4d484930e2a0bcc4d7411f8aca264c25980ef035601f4337866912f2042c787898706460d240c78191061209fc76282210d5a047c05c8c348443156433986f30e3e3e0c1e7822113511bb603e8565136e23644ca82df09661bb407782df035619bc334897b02163c3c4c483230692063c184827f20691bb64ca84b311b219a4077867305c607241a2834b064606444c482cb1e1e1db40868e0b13551b2603e82b710c6219440e867d05be03bc2d7831f034e09c480f885d10b21e240d380ef0cd219bc171834506963aa4191818f04fe1db442585198632123424343938eda4102179c559079e0f341b383930d81069608688831f71048e334807d15620adc03e866f0cd219cc09182e3068a0d2c1878323066206940c78191059609fc3b682f30dda146445f826f11a914663cd851901de26144da831904e2123424386c88a3309bc16f80ef12ca254c2d7851915c50bce376881d10c603bc179848d090e2194138885c85e7219418c884a826712543c04123856e01f4091830f06460cc417987010dda04cc4bb826f129d04ce2ac833b05b21754099873111ba232433e82810c1a315437a86f70dfe1cfc0c282f48e632614077810b05b21cc2099c26f117e09bc3ca80ef0b5e0b644a98fa9142a04cc62a479582160b644ab80ef0e630a040968f0f18aa197482c86f48e031cc438087c112f91c063ca810b05aa2554461896b050203bc5718f0f0e02197c7f642f38ab2212443182f3101a20143ff880710221a0419d85d50502183457187010dfe1bdc3a0818915550bce423810b10c6175442487cb102e207c40c8ff505020bca3e5c09d034e042c831884c8bef0b6404e412382b60adc03e824704020b443e581230dda01f42aa85f6824708041688669069206943e5818f056e1bb4423810b103a03bc3c481230d5a1bcc62a827f05023c2c42547cb856e20e23bbc097012a25620adc07d1db6056a27ec31f04e10dae18f8988851315fc2be8e5e82b701f4047815a83ef0abc664415b80de0adc03e86691072056c198834506920b4417186ed034a063c14481f6853709bc4ad4289853623544bb80ef02160a2409186590d5a3c3c37989851b86315214dc68104de22fc144894e83ef19a403e833106920694376834505a219bc43088470d02175408581f70fb22142144c10b01de19bc3348939024616ac35686510de6123462a829b0eed0946027812882b70adc376815b00fa023404182b710720b7c0d5825111aa26d4077831f0cfa16bc04e901f04e225dc4d389ad05c61f4424d905684a319a4339826f0f9209443e588bf05c60444077834505120b2c11f832306d613f20adc2b7107201bc3768861103a219434081a701de0c7c13882df0b5e407c364815b10b2123424a885120ae1e220adc31f02b517be6eb8e4b0bde391a41cc79b10c5209e649829d1b0d1fe619887f8901f182c00e449f8cee127c78e81d88ff3155432947d98662155425386528fa3040446780790b92326a3e0c26f12a11ec60708ebc881703a420547a78b5e16c442b479d834e03bc79945f78bee09bc128c251117d1e6e4b1879584de26ca3c4c8651016211c04e881c8e6322a4448826f101d1bb644788a304de202a36cc34b03220b3208ecbe5023a375a364c85d135a09bc4af416f82ea10e40b746c18cde19cc81546bf8a921632098c8c512f604c44ba46b7804a3012307c3e111350bce30682f30ec1182e33b80e5124d17de46a89b5013a25da098c1a7026116b603482fa8b330a646db45839b1e0a7c6fe437b89fe0dea2bacdfb0af237e22b9c5730afe15e45f5457397d215f45fb45638b420a422b0c0a507b113e614f8c8e872319bc11c830905f50da61c8829d06d1127e021809a85e30bc424f838f07062f6224fcbf1070a38ba229d0250afe15f472c44039c3e0a7c6cf43699b7615e46de42fb8a56086a178cbe51c8e0e1c71342cf97ca384c1c68e46823b047466042bb89fe0dca0eec4c503b90a260e48288857306443e042b780fa0a2e04480d083bb131c2b9409b8cde19dc334809a831b039c17d828c82fb01041bb417b8ba60da4376845282af14ac10b413d81c613e2079c21f0462346c68783871719026e28281d880fb00f404d807d01e609a444740f38136228c01e807d013603cc80e410f81ee21c2061c18f1ec5026e08780c3013626ca087c09b007a043c132891701e703cc0d8807d0cd21efc501401b8036006409e8f1482ab0e345a9413181de09c2093c49b090503260c880c881e7049c079803d04ce202a093c07d01e6223a087c09b00fa258a079c07d0136258c04d803d04ce218a04ec0ef034e19f42d78938813701f4079817d1dbe0c9c0ab830f0cd23ad416881550ac615947708127007a05ec3378673031a026c46287a30f4e232c46385d505023c5462a86f90dea1cc437f810f026223444698403056e0ffc7eb409b81de0274096820501de077404d87cf0fa239a2110c36708dd02760d38565067a25b43eb87d912fe042c78a84b3013a048c35686f30d2a3f1c095812f0496260c41c81dc831b3b7c1938ee1007a09940bd86690f7e1ebc3d888b112023c5407782050d6e063448441dd820211ec632418d820216c455a82310c8e319a0bec1550aca1584079803d024e099c03e884f09660274770803d04ce) (ReplayFast.packedGroup 6 0xe7c202498986e6278422a89dc880b27844ee84550809261e1c78497075a27924c1c4b30962263450c85651fd125f61e9817c92f30acc4bc497b85660ac451e816d157525e67908a3c92ef08d4745496b8b663a1a3d8c1690f61256625984af12b1257e257895e87db12bc258859707d925964b2838b071227a24b2cad912c70e3c4e64497895e12c42cb8413092e286c1f64497895e189420984968ee712bc25884170b2e1dcc39d495f8c4a125a3b9c77307d90e5625984af0a360e524acc05b072d0fbe0a783ef143612624abc14f09310fbe25784b101b20fba4aac3970e673a3c399495393e20e3c5a149518d0e0d121cdc51b0735253e2db85bd0dc924e62ef86789223011c48849279cc6076248fcd071a160e1c5c249118a0e0dda487c5e508d914b6180852c902b3d2c14746e7845e217c0f6881484f71b9c13d490d8b3a166c33c490b8c323f7246ec0f901f631e2464caad034517662ed85d909b517d62e985f491871a2c75a47578d06193218cc4eb06310aee1b982bb0ea7140c33c4587921e161a397c3c70dbe0f0a38acf6b04c215c415d4587921a16cc48f42638366098a0bdc55b0d02143c2c387530eae1cbc38a817a808301041eb48c1899e05f245fc4c5099a155a020c37900823a42456cd55071a2e6a454c90d0a1e242a453c5230aad229625386549123399c6a046c38d8601ca441c6890b211d9e04780870ecd215e28d884d84623fea424c14f02a631ba3ecc3550fb120ee4d689b50926235241cc919092622c240fcc29044e33ea110cdd3044237441be8dd48f8330643e047d18a561f42216c16b0859206616c8c54902f13ac58244a58c2a1292408c5e91075203e2838e9c901b187456d48079f123e02355c3e70d5520162808b448fb313fc26d47c18f8239d41138c2a8e1b125c39a870c8e6314040e946ff8e621bfa3e8c50117ad1f2e5f881e316f51f061148e748f4b07cc5cf479d9bae2edc1c78de08f3734e4699838d17211e5620e835c8f1324541f089068f030e341c08e348edf145428989a08e8306d4121473183d63ec2390c4e51cbd077e398872103e2077c5be47218e422eea398c1ef03e6078467047238a020752390c1e316e9118e231848a8e3f15dc5cf470599f208a46bb442d805e10b479046ff8e0a1bfc5ce470583e6078466e470183e22e7237fc1f303c62dca37dc6fb178a078c5bb46fb83c207cc67146f9973e08a45c043cf879e358a37bcd69045233da37acd5f17320e1c6ba46eb8dd61bc65cb8d670ddb0e346a746eb8dd60e241c78b948dd72e741c58d568d930ae406180cf146e05f235fcb9903e635d22d6c5ad16f11ae66e78bb5071a376a331ccaf07162db22d6c1f303c233aa0c0c181170a2e2c1c48b888303344c1c781808a3314645e28bbd07122f0228cc40b071e0e346f5440b9b5237b20abc25502ad0f3e5cc838b1aa50f361e88ecc86cf06dc40743398b4e102a014c02916c90c6628e822b00b23d4403a4309846208bc62542b7846e308a15ac2b705690bd667d82291b010bce60c803c83070bcc0c18d5706fa3582179cd4f1aba0dfc6b342b7846a089467e42b599ea08a46a4427188f63ab423c42219ba60e241c18dcc8393357c6ba837f1aa5060e1c183891a9906061c58d0a82b70e7c1ec4131887211ea097c089078904b627986ee824716bc725411f8cee14ac10d85ad00ce068a084c3390baa0b5c14086630df61c1404ecaab03020bd2024c07d009219a455840498246056c03e80490a9a0cc41234049824615940ad82b700fa19bc3348049114a202c438889b114e41bc447877703520c7c259833d02120c8c1a28349031e0c2408f82d10139047e05e86bf0dde30f2084c8a710e20c7c33786690ab219cc44c812d0c1a047c44982e3069604240c781910ede0b2c77f876d091a121c836411f8c1a19f42ea82810e821bfc571409d867a12cc18f867d0cde19a42ac834506920b8c0c781911126175404e889f023e3b141848899025a1834140905a823f1564339846f06ce17cc7978f28813b224c3378559013a0c247c98898813b224c337855904fe3b147c186b90df204bc38a88a120220f32024c1230aca056c36487770dda047c02482df013a0f8c465409d80fa048c02486c90dda056c2b28777023e0f8c110404982b6048c36485650eee1bb408f866900fa1564339809d119622fc3d2833d0262231417181c9068a0d2c191819105961db40248b5111a1012616f85d3021a0122098c2df0aca232c3d28559165902760ad81230d9215943bb86ed023e0b7c09186c90dda056c2b28777023e19f40d5866900fa1564339822101de16bc18f901f013a0b8c1a2834b06460644165827f0eda0ad437886eb0e2a1bf41e78ae306ce41044c0409d82461b24376815b0aca1ddc08f867d00fa06ac11080ef0b5e407c18f809d026225cc0c182f30e461c8435886130f3a02e4094418387ea04042e48182844319f40d586690cde03bc2d7831f203e09c44c6898f013a25bc171834506963aa4191818f04fe1db428c897e823f06ac2b288d7132608841f1811e844303bc03e866f0cd219cc16882d5068a0d2c4bc8323031e06444c382cb04fe1db418c848d0926121c4d7411f8aca264c259866900fa0c7c07781ab0ce6047c171834506960c8c0c88987059604b43068f0f04fe))) (q (ReplayFast.packedGroup 6 0x167c2d0859500f5036e015859f0b42165403d8577071215fc1c789ed072e2a341c880da872f167c264840f06ca0ee44ee803313ca10544df40db895e12c45638acf13fe036c1f98e8912b10e4625784b107220ef45638acf14b2036c1f98e8900bd0e465648a8480f712bc2588b0315362c9c06d83f30e521c641ca805f12b22cfc5318ac91425015e01584b3095e12c403d84810ce615a42b887350b2a16842cf812708d60f440cb8afb163e2a5406d83f30e521c6402f839712b2297c02b8a0d072214f239ac6730ad2103c0158cd308ce13dc1b2800f0fb11206207802b095a3a441ee890d06de119c231c35709ee0d9400780d286c70d5c279836280f739f4349802b0902167c339807b0ad215b423184da8d2700ac2f0c4f708cd15861c48b3e890319cc093846b07a210e2231c66f0902065c1cf846307b1120600785710aca15a43378673081e00ac236846b07a20d9456687f30f921e8c1f387870ac228dc240814507860f043eb80890f7a155c18b82690c8e29b22b0c4d9081e00ac0c78ad10b990e9626784d106de137204cc6190132136c1d2848287ff2b9c1c289e081330ffc2f0809889bb1b941eb83dd0752067448784da88cf2b4c1c589e08873065c0ce89df0915050e0cc83d30915049e2348467033a19cc1ee40ff85b21a4a015c02b01fe2cba069c3a109b500ae25984af096200ac0a189a5131e034c22a83d70ac2159442e83e71359034e09380ff01a6254c2078b27082e106c39a436787ae0f64339819d08dd050e1b3802b01a612c421c814306b213743a589ab0fee25723a5c36700561d2c25084048e97050c093840f200113762588e9107ae066422a8ad11355050e21c83670056034c26e897906aa050c748898703321fdc30a848a828700ac337848b06ce10e426e897906e20fec3a583e7094221943fb81428e9700ac1b3856508720fec25089b489bb0fec25884a1135510e609385b312a5050e09f8143031e0d544c8801c880b0f5c1ec866f1edd0fee24184850cde3dda1b3c4b312a6049c202812701fe034c4a984a1081e1d2a093c02b096612c41b38439024e26344c5899507ea1274829412789620fec21c83670056034c26e8471024d13763f287e7133e261c30a86e507fe1284241412781a600ac21c836708f620d40938e9107ae06641aa8485130e12743fb4127887220d423d802b0cde049a21cc02b01fe12cc25784b1134a263c4cc83db08e222844d784dd0872244c748804915010d9e4a984af10b20d9c4cc84710b5e26ba21cc4af0966263c0c980a510ba0f9c02789ad08720b44574436790b2254c2598367131611c42d7899286cf034c015885906ce3a441eb819906aa11544c384850d83126c3f2436780562164337836707ea049a1b3c5650cde19cc069802b10b21f943f3899b0dca0f9c1ff88510d82122c2d480a506e2063c0a183671323021476c495d87fe1b9242cc4b107f7265c258802b096626341ed895d095e269407f80d307f63a441eb80a5015202b442c837907ce13344d3849b1d2e3dec4c0821b0b12298c2a7820512750fee25887e90966263425789a50fd619bc37283fb024d261e1eb8e9108aa0dbc0cc8619091525e636083d68c33186430e84da805712cc2588979073e26344bc839f005603fc0698953166e1d2c07f840f07ea261c593474b89661d2c4c54979805603fc59b89790a3e11ec2078987164e1154213898995da0df456c498781fe254c24b83ed167e1a5c1d783b70e1e2b6450984ed15f9137602984dc92f702941ee49798056147c07f80d312a612bc23889990e972cdc20e84210e6b2b647f78a3c8a3f12bc25889a4805712bc258802b134a12cc258839f131913761708438805700ac1d680ff15b110e632f817f0312196474f402b805611541be838b13a100ae01584dd01fe254c21c8417164d10e621c84af133100ae4a984ed076a147c20b83ed0d2e1c3c015835d004e27d228fc953056628d226ec953096612841cf849b131610162d9899481ff101407f873512a6034c21a836500660e3c15989be81ff101428f838f01a6254c07f840f0842137207fc95309c203fc2bb86250a6e257c39b874b0a7627541d88237137525de019843106c9258e1c18ac281ff0e2407f8962880b0e244b140ff81fe0ef41dc83af080a1cd61c789e0880b034c202840f12a6147c210838f09b9147e1c789e4880b034c4a984050a3e0e3c4dd451f8a3e25641c789d48a3f1c6c39b838f13ca12bc24c814f09bb3fbc4df4405895e10f421384050e520fb45058b2315ee28d44ac814f0e361cdc24c4405896612bc38c8735080a283c50289f509320e5c02f815100ae27e44fe823b1f4e23941ed8e97131d101639a8719095e256457f895714590e76018836486c7149426d405f896612bc02f851f0739034e4a9896509ea034c59f80ff871e27b2069c40509ea132426384dd06be0d8c06983ad166e125c59382b31fe228f2069cb030a360e5438d8e8f0d2e1cdc3a389771576034c59380ff166e0f1c312895f1d2a108410e8229147a298c7888e9713ad03fe4bd897881a712bc2588597092e0fb41f98b370836034c07f8a3c880b0e3c202857709ba27541ca85371d1e18943a389e5162a0eec4dd45378a360e5436e85368e670e54399895e880b0e3c1c18987098a13241af89d11312) (q (ReplayFast.packedGroup 6 0x3061ff8057096612c44c6802b0b56197c0bf81890cb2226c060899308f610ec5198363026625ba060c0570966022c465807b09622634238898b072203c41b2803314520e144df408b80ae12cc257898f0946015c25984af131e04ec3f084b1131a00ac04580c108760d8440340c180ae12cc257898f0962263403d808b019204ec1b280330181032609d83b1006212141fa83648117022c1e584b10966015c4c687e1005612bc4c7807b0276030406481af02e90326097813b0c8e059c2e385cd15de11c440340c1835e05c2045c02b00ae12cc03d865d030a05fc0c5806f011e021c499884f019214cc1e08231045208d4045897f1e020bdc52c87030d520e2c060408b896212cc4c687e30fc202040458e83095e263c406812f095a187c7f18a910802262c06d8143065a17320a1cab91566107c51140db8116023c040876702d231e48178fb4819300ac02b84b3095e263c097813b00f612c44c680c9076e129424283f50b9903262b08adc80f700ac27b896480af036c3498057019201ec0158f7d0c7e126c2e640d38d121a142e240c9895e032406982df1141049e0d8834281a7015c25780d30d0e26c2069c0d300ae12bc34689ad07ce14d442e877f127d034e06480d30ec61d3c02b802b0b56197425786590d1a26b41f3885d0d0e1dfc4d8893f035a18b419088d281a700ac2d5865f0cb217ca064c0570a3e01ec334802b095e1fbc3f689af0bfa1a244d6869307ce2174052839701a63a4203dc07b0056167c02b86690cce12bc25889a501b611ac0ce88a11d222784257804f08ce21741d880c881b7015c01585fd12ca10ec23d407b8056167c02b86690cca0e7c1eb81431d21015e015805702b20e8406d859d0b3e166c09383db06ce0fec21c814308d63a4421b856513360f9c03d88510a1e144c4ce8fdb1211049e01580db0b3e0e840ac8057095e12b41cf8999086e24341e8812681b70e840ac8057005610a41ab815b086e1f9406d86e5073e261a06dc05700560e840ad8437085213cc2c7899b073e00ac27984f7091a16ac32e818502fe128c25083c5119a267c037831f01b5056e349815908520d5c1d08057095a1b040ad435786b20d5c1aa897882b71b941d284dd0c32136c1d48e9102b619e2214c3a100ae0fee01584af1332110421b84668743056401584af095a0fec3f787ed08520e841b783d1121a10cc34980d2886700ac25783fb00ae266421d8964874312bc02b83fb1332056401585ab0cbe05fc0c48659146625d41d085b90b3e26bc09388a105ae10ec1b1857a874305641fd84af00ae266421984290fda1fbc01586e507ba06741d084db0bca3f2c4874433805613dc1c84429895e0fec3f687ef02b200ac219842906ce0f5c2cf86e488530fec2578057133200ac2d5865f02fe062432c84290b7226bc45082df0ef615ec077804f11a606b442e442987f610cc25787ed0fde1b942144433805613dc219442987f612bc0ac836f0fda1fbc0158e91014a21741f389ad08c2136c2a0858e87f7056402b802b073e0fec20283590b3e0fd41b784550fca10a47bc861d0c320fcc219c4f3078110a6015856907e6119a1eac39f1ef105660ac80570962265c25784b1134a0e7c25784b1134a00ac1fd8429085e119a0acc4b100ae265c257849b134904be2ce859f14f9036e0ac8ef480af036c2f6840f0056172425784b100ae269401584a1095e12c44d28615081e0e7c621859f07f5036e02b84b1113e015c50c84af0962269401580db11a203d41ea89ab096a10cc09743d58962015c0158a1901b6234425789a507aa0c544c0861f15990f5631184b100ae00ac50c80f501b6234425789a5081e0f542e6859d15990f5601584b109ee13cc4c189a707aa2b745208abf086605b4595841116750f562be85771501036e25880f10292103c2d5865d030a05fc32c8101025e036c4d5412f89621fa43f584af134a12b430a894f127219e44b985fb05aa287a06dc31f025d015e02b80a501b60f5401584af095a1fbc3f6885d135e17741f389ad0aca243433c858909e6148c26d836f07220ebc1eb43d5895e036c02b80a510ba103c01583e7135a15941ea846189e616221eac4ad005612bc052885d07ce26b42b2890d0bda1df42e2436387160e14561415b8cda11840a140db81b6015c0cc8ad1095a00ac486840f02b6171423d85e082b7036c1cf83d706de0d5402b84ad005624340c9840f0bba19e430e83f306c6119a06dc057033a103c01586730ada15a41ea846f06b2167c1f9839080af036c73e805701b6056c22a802b08c60f441fd84a11dd1118e06d866f00ae056c22a83d10916063c01583638c020d2a099c2d90af504be24a862f0265036e20780db06c63a4409783d887e713dc1b2800f09b504be1aa85650ad200ac25787ed135a1f641f384f709e621741e283c1025e021c49f88d30956253c32489af0636143c55d436381b60e5c02b840f0056118c1b1845507210e5e2b6836f07b90e464c4838912c50d8e207805701b611ec01584af0c0222843f6839107ba0dbc23183630b1226b41f3885d072e0b5416d89750f7e244a1cbcaaf07122a921c8c56d07a2118c820822105aa25d206dc057005612bc25685a101b63eec3008ea9114225d416a8aaf121a0e0c1e88aa881b70f6c7488565095e036c4d6407b8056) (ReplayFast.packedGroup 6 0x31a2164c4cb09aa027476e865f0aae06c426c81b7036a0b1c7ed83490cca171c18382ef06760df41a382c886fb132c26a809d1dba197c2ab87fd02561f1a1a3c347010e20321a3c7c5030a1ee2095c093036a04aa19dc093036a1f4c3db812b84d20ad204ec09d02660b1c3e7409d813a13640db84cb1b161c0c2e3409d82660ba426584d90b8e024c12481b70032005c0da800f013a165407e874b05de023c810409d82661fdc17484cb09b2171c0958093013a09bc0db81b505921d2c19d85af1a950cee0db8f870fb90b260db8019001e03f41d283a0813b06dc00c81b5001e1dc43c6809d0b5e1e141d0874b01f904ae164878b012602540db81b505921e5c3fd81ab030a1f6c0a2874b060a1fc43d4812b095e124c18f8690859306dc00c800f1e920df407e859507420cec2d787c4858f06dc0d982e305920b1c3338191068d10ce21986308e9f0b943a7478389b2132c26a84d10f2101c63d080710f091dc60db81b5062a0c7c3c2874b0f0504ce09987ae8ab706cc66c81e117250df60da87e28677087400b800f1e920244406431d863a1ee418d87a0863b0c44189879885df0bbc18a831d0f710bbe3e383110fbd04ce0d986fe824b096c334810983260d2a049c7c902661f8442487af0ee21fcc2ad84b3036e06cc0da88851fd6096c3c388210ce619a433780930332064c092830d0f9e1f5c19d83491fb20c3c3c987f503561a0408482811a060bbc1be4771836606d43b848498f9206cc0da87710f9222140d987f30f0e09dc66d88218f0e1f2409983e50fc104ce0578571026520360da880d043e08bc609480d836a3eaa403c0ef009a04a2362ce03053e364a121c1b50aaa090a060c2c9058e199c060465f836a1b1230fc305031e197c18343a1836e0e820a2c1450c3d1fbe22a8f6a8fdb17e42fe86788fd719cc3348604892339b46a5414d892212544d840cd819a05323f4c5651105187e0db81b50c3e0c323f3c7e7177a0e1c6f647e787020dfc5e2435585d20bda1a9c35306aa290a3f2c2390a591f8e2a782428fb319bc328477d871a34323bdc5df059903fe340850f01fd1d9e22f85ea8ec701241eb474b864a1d2a1c9c0a307251aae13b86aa8ec33d54784475d87ae14a23a8c68b1cf11c1668c87048e9f177c164474b82720c12278c4f10eb91cd615882af19a11ca601084eb204e06ea381c68b0689113e227864908951bce27881ba8dbb19b432746c581120902360c475209611ba316c3250c591aa61d283a08d3706ac026893c8d2706bc7ec469182160cec3628f9c8d1f0cc47a146858662195232fc66506911976694829f1afd194e3438327199a3c2a31fc56507ad18be05786568c5b39bc73c461d95061db407381068c2b0b941a245f385ca177c16581911d95178673f8f848b8b377c1518dfc8b3732941598e068b2b0ac41d0458f894e1142181c8f306063b9a2c4c5891229162e497818512551626414826f11e1161643b826f1001120624083488aeb167c2e6456999a20a7c64545618aa6151426d4523919e03dc439451f898e405a274c52d068219e2271c1130941137633986690c1112f62db85bd09b512ee1978efc896b12d42bf9008896b38542be8e2082b31a2c0ac44ad9cfe0982255ce670ae9129647a826f1059088e3439044840f088c125851d149e000c10344a18bba11aa245c23b1f4d0ea626983a88903064c130447f8ace0122233c24700ca090a231c6670ce61642230c76d1d5110e60518260886f149c11e89d688671d442c24429845a08d41198c2a87ff0ffc410805310050ffe028804f10e90ff62f48f3487f734bc14e8c7e87e311fc19c43a9841e3bea1d2c29f05620acc64143a187420a741578d988743329c14c8c908727070c13043918dba0e6a1bec10b0d2220621b1c3931d510d66220904886af107457e4335896e3d3209fc13f07fa1212196c6170ca50bde198895084c71cc42c841c18ace3cda0c4c4c5099e17320c2c3150139059e13b81bf02b702542ae824f1e56031a0acc2e50bbe18220a8c3392081050e27484e309da397a09dc57d1d5d04ce0da826280eb02e403a40d989d6409c40b40d7802a002c07e40cd90922ff40a88c1e80b30334294403b962201cc06c805915ae279c4e586cf0e9200ec1d88b0115f204ca02cc13b13cd00ee4f38a1114fe00ec575838700e500ee0f5803b004a036425b84b91e32294c06b8b0120d62984125805881af016c1a780b90076009406c80750d361a3c06b8006807712dc25c803900760cd209dc38d00e5036606c8a61043e29fa099c3bd1679036633b81a1096e12e406c8a7f045e28445648261077a3c6456b8b1106fa2baa06ccb3d046229fa06bc0d901ae2a6423b8b24825f165c1f8405980b204bc25e84bb0382081a097c1bb02421b2c25f8e8d040d048658381ba81e321f407788b2813b0b5c14085d50c1a02743b08ff481b71a342c5409d8de61bf404e40d3901e02bc48840c9809e0482060c191069502662e085b909b5022e2b7867880f72d3414f8b5a80af3c542c8402b92ca01ec04c83650062034402b80c100f602641b2800906ee133c5388031005612cc4c5808b1196213c29480d30b120ee42a5854f132a24cc24a8071141d026602b84b300f61f8c3f084b1131a12bc4c7802b087611041fa83610132201c2f28197016d))))) (q (q (q (ReplayFast.packedGroup 6 0x146c1a7847d0b2e1b1c26187190d2e00122c9c2af056231fa2b4c56905660a746df43e387c60aa414a8c8887c7325414e8d88874f0e9c242407590520f8c483401f803e01d2232c4651ec108463648182828308440a08f3d04bd141623b81eb03da2fe2021c043007e01ca274c0e90b4e410a25ec617064e194225cc06900e512de2ef8e2a88ef360c0f98ba0830f08ec0c3425584aa0bea003c0070e0d112e00384bc880f001c3f643eb800e20521d2c00709d1022e003808a8737001c51d434d800e243215dc00705750a8600389268513001c49c41a3800e3d2a06ec00701b906860038f1a8337001c2824195800e164a0b6c0070cf101ce00381a280770b440f78abd0e0100de7608eae800f417c003803b20c216048308007007612dc01b843508e900de0b6807306fe418401b8073032a066c1c6816c8337001c01d84b709721c9c21a84c5137900de01b8a2b05662bca0cac03713e60acc4e0416d806e2b841598a26825f110c1b64037a0be0654003803b207a01cc097905f000e00ec3248195207a00dc22084f70b9a168454b403785320a7413f819b000e00ec01b816d14421e0c81e8a38833f00247bf416d800e00ec0b689c5053e1d6459a4037806e28940cd8aa3080e2ada0cdc2d1032b19ac0ca834a800f067c33a8787000e06841a681a1073612dc23c819a83430a8400381a1154e01cc1c689c88343001c3c3866b096e19d40d0828885430aa415041a1887641920cdc0070342067c0ca819b11920aac59a434d8d8610fc0de82cd06990e6e00387870cd619d480c860686a308a481c434d800e06840cf8195033623247388295152d0a26003819b0342067c0ca88c880b308c40f58728806f016456082991541001e00381bd00e600dc1c38007037a00dc1c189da800f01cc0038787051210ec83042898512001c25b834d0c0211e21a6c0ed0f0e123422584770f090a260038787054210fc223812f95aa0e344f14059853e0ac4545400587360014097400780e6139433b81a104c20a2402c834d074a0d440038a0086a301cc3c3840f16de1c4c36a885f07d50d360d0867704c20a2442d834d053e0ac41598a6b14de1ec4150434d80e6068433b8261051201643388ac9069a12e4294857f0112250c10f83508ce3123425c83c120d60d34294857f0112250c3c7821f14cd0166039848d0ce219ac42d8059077a19343c68791163215e438447918342065425c80cf0a511e3e3358671091a1934384478d94f22a1c2bb87098c4a26d21d2c00713f5016642d80070342065425c80591411001e1598006851301cc2728a8903da0e94570885b0512285c003814f045e01dc05e8b1c851312e41de8b1d168e14a414482310112250a1d2c1ed0f0e103c5b7802d0e261b5442f8709074a285c534823115922d1a3c5c50f0a2622d23c3cfff20c11d963b2898a8f0b0a7454b47838f06291414f8a1c8f070acc14e8aa089f30acc27c47718a82151c265476587ca266a3a9c2b319011d3e692829f1ad51d2e60d829f185904ce69e829f1a3d005e00b81328e833e645c7473f98fe0a7c6354707808a296a379c06b0a5e085a372c0ad00391b8640783db12211a461b18911102119fe33986690c0d197e01980e30862040a25ec4ff0ea50d4e1a984bc8ac30d4c2b0463186a63e2a1d4c353075102661a9809887e70d4c1f9461986a6186202bc35300ad18561a988dc8c230d4c7ab45d986a61762306c353129d17d61a986e48ba70d4c53d420d86a608322cac3531fc1156e1a98ef88a6b0d4c78a451186a63bea26dc3530dc113661a9861082230d4c08844d586a63a0a00ec3530039132e1a984da8963087c60a449f8c4a14ea179c255048a0bca219c22f046231620a2c3f702890e9601686f287431a2c30a435789da0d5a1bec49b12150d1e03287e4805700ac518433b805629da190c02b15950c7601589d8862f00ac58942ef80562c3a170c02b15250b260158a5c858f00ac503426780562c5a132c02b15e9092e0158b08848700ac58d420580562b920dfc02b1615051626787068257140424f409d85b2291a038c0a51d2100661128c0e801f0064770800e802f06cc0fd400f801e00642aa8741001f06dc0da80191e2e005c00787b900e2027414087b7058e156c3d54071836e06d400c8f170639003e00781b7036a006478b8093040a1f5a00bc00f043e1ef2007c00f0f7a090c00c400f825608740db81b500323c5c0498017001e0514048878500e2099c607412b80323b7c09541459dbe0062095c21d002e003c04887a3062e203204ec093036e06cc0da8cff1a42092c66f4019812606dc00c81b3036a003c04e865f0592051409587ab0f8e06fc132874b0f321e0c18f80ef01fa316a132c09d0cbe04ac049814505921eac0df81b703661ee4177828119bd051604982650aba0b2426584d5013a3b7432f8557036e06cc0da82e1028a1d2c1a387cd0f3e1eb43ea87b709260c84136867f0a6a33940f1843285c3132c26a809d1dba197c2ab833b012609942ae82c9013a197c19e81b703660ff409587ab0f8e1e3c3dc87bb0cfe1834258837d0f8a174c39f87650a220b842fa437d836e06cc3a7412b84ca132c26a809d1dba197c2ab812a84cb0b2426584d5013a3b7432f8557012606d43d987c304ca0ad21a3c1b7036606d418383050cda) (q (ReplayFast.packedGroup 6 0x1a342c88565045a290c1bb821f0022122c0c040a1808a006c10e808500fa03cc032868d002e08b42a385410bb2181c302833f0142046c0dc81c30aca01d4037411b877a0cd2050c7b71f4e061c81780a100220054039816d023611642e9407d843a01f40e1cf3700c9030e07784fc810b019410e808481430c0410a40858d1a1644069807c80ff0e8c748401b81a2021c032858d01a201942a58065008a2b24116821d066e06c4823807f010a030c5908f37019e0c3400d80a1036e0072095c4611d490196032804504e9034e174820080cb0344069804500ca32e442040f38d1612da069c04500ca32e403f81b10386033c1de80a104d2011410e904f01a603ca032c21d045a071c0228841074a07ec100833f0062237c0958065200e0ef41d8875d0961071e11683a5077a06c4022821d00fe021c15c80c3019e28dc0508435064e084c22b81c71fb6117c07986ff06ea3464078847102020a0a0e3c2cb03f6071a21ac0c30362021c1168045043a0cdc21a8fdb08be09a637f88f104d2245221ac3a50362033c06182b9010e0ef40188045043a0b2c0fd82eb1d6a128c21a8667036a14f42ca84cd098e1b241b283f908dd0b2e022821d200e0b2c0794457896215f42bf821f1a3509d6643827504d220fa1d2c04508ae0e94420445f8086074222bc1b10387070c022821d0d92087c266853d030110d637f82eb1d6a199418689cf050603c41548ddc874f11e438243a583f6401c0e14347a0ea0dda19ac21f0301070e02281c3043e2b243be430983360a8217fd01305210b2e0c9902f099a0a82139c66d05fa0b2a12fc25d04be00fc10c4231809e20aa0e3c68705d60d2a0e0c0331d0901160e08ed1008a071c139821d196508be2b3824901261a242ec816c8433066c0eb41c7905209d448a41a3866a179426541639b460a746584045838201120a3c3530cfd040e2258ed4812302446578b6d070232da048c091071a0dfc5b3409196ca0e1c65440798bce178c2654045808a0802035c75907950116081806b18a207ec0e382e9043a01f426b822d067e3a6c76881030492024c54e8045064a0e9c2d883a50ece275c0e184d30062136c2f5404582063b44174806b045a0874758807900fa2a740fd85b104be02440188045064e129c78083c0808b040c76882e9045a087403e8a9d03f616c412f83a5012200c419f833705fe01cc02281c280f31eb4118406b85d2087403e84d7045a0cfc76881030492024c0a3806b1dc201e4395843d086a05c41b0861080d707ec08181471832094c0e382e9043a01f426b822d067e3a6c76885d702c610ec21e843500d6068c00a80690f31068e7b5821d00fa08b41a083a50bd6068c10c406b98320874174807d045a0cfc117806b00d201cc75586570a520c22117c33f068214b41d2864d08be1ebc19b416382061cac0a3c1fb038e0874174807d1d36040c1168a9d028e058c192862d074d051e10e82e900fa2a741168ed103f602440068031093a08bc19f82e9068e094c1d2847908ae117c0a3449d85d211ea0a3c07305fe0cdc0a38f01093a120a3b3c32502c60cfc12983a513ae01cc2698e9280f3172403c84328baf1eb408085d68c5b0cfc12983a513ae01cc2698766826b064c09a456f8492024c2b7856b01321faa2d8c0af04a614a468a42318462333a251c47908a622541188de2874f1de448880f2838708c43d541558bf617fc0b64103845a08740fd8201038e070c0e282e906820cfc03e8ed1020613d41de81550ef216c20aac2490126149c4f584cb0c760c9c19a87b882070874116820105d201f419f834103f607140e181c7045e094c3c88103064e3c043164103843a08b411787b704a601cc293807d0aae1324081816d0bd6117c0aa41038f6e0c042968ee5066e1ee40058015094605c41d383f5020508be3bc89110f75055611781548f77087c3be47b984a61edc4728073002a046a3d3c29f185d16c6294806e80f316c403c885504ea268203cc7a704ea01e22d8c5b30b6221ac13a89b88f6f0bfc3d9c06911c91ebe17f80728f5b1ca413a8523919e148c44e44659d5211e2022c04508c902c603380b08f572d647078bd306fe2f7a3bec91f0f561df45c347ab86fe0e045c547a98f522f143d58bc08f531ea46f983851bf11ea63d487ab87060e3c5df47978fce1e5c6f447a9870e37c20aacc4f02aa3102316ce910c591e8e341864e8f4311c47b5479f8cda19943034791876e0f6c316c911148508b6116862d04621e423ccc11b00e51e5e6f9838d177d1e3e6e582b3192518b6316878e8ce319c46fe479383da07ac5e2462d877a08b428c41d98d0e1202032c21d0a7a134c2668065042621040fd82e303b20024009853f208618b23c8cdfb1c0a0e3c5e3478f845a08bc61c8c35045a08bc1c78b4e8f1b0af48034787887e17223c2c19b03b11e0e070801c8c5718943158d4a8aeb13dc21785748e531ca407a80f70ffd1ca640480ef10351c9e26c864c8e3339cc6c242b786120adc6b447098c32120a383cd79053e349a1fdc2b307f519d610e87c10cea3c02380cec1093d1bde1558cc88d8f009482646c3855631fa33cce4b0cef0a7c6d744b19a2a1bda037cebb00de12c41138cf68ceb3f8c83446718566327a335c2b31c01130e0d1829089131864244434f98ee0a74693400589ce) (ReplayFast.packedGroup 6 0xc4c1b54493892626da43ac2e30ac91df63be88fa830b21944238185109509de6b28c4701722f9a135c27704d62582439cb5d053a2e3a435cec507f501a60ba8f0300d121a66a88d5b08263552433c1fb05ce401a106c0fb041921763dd85ca90b73dac75290068e470f641eb80ad0e45216622a840889b71de448884db1182096a42ac38d172d21261cf8ee6854307ec17382a0908b30ec421cd6703e62e5a420cd7b03e62e6a416c82d05622fe40f08cf0905b0ac40f981e316fd20865ea838f1c450f7e40781d10e6200fc1ef46e581521b9240dcb391ca11f6633487d88e7b0ac402e459983ee0ac4157873c8b0716642c144d585ca11ea036c06d09a9194670a8e41082e3942090c4fb0241136626c8650902b363414f8dee8b4b3e5473b85a51f691e2e7de891c89731e2c20e84b88f171e2c70f46718cce19c2247c8d9091e234a30bc61707d51b1640a86c4862b236418a88c68b330ac42cc481585620a646e047818f020ac414c8dbe8f03380414f8d9087cb235440e83e5119519c63368673034512e62098e1a83ef07dc338405d80ba1e0470883871c45019e03384b890270034750480d81c20e6a0ffcedb0dd607fc00d81df11cd202647c82d510f51ffe31c84068ffb0dbc23a47fb9d221f8c05683788fe7352c6a486251a891fc6614838d16951f9e5e780b9188116ee7c29068800f03e40af800700390b5e0d4880a85a70b4c16b4493892626ba265c5bb0b86132a106c0f904191c0627587010375144e289894886e724441b946078c0e36223f2ce6b0fca0aac6a5407980f20b321b9c81106e629d428182cc859f0b3c3f38bf107122f3a3f3c38f071638723e4c1911e11126e5cf823716950ce674b833887ab126c1ea47c58562372216bc7c510fe0b5c43c47c585be1f22303c29f1bbd1186249885c87ff181c23042dd8fe61f1416e8bb708c20ffa3e2c7f30fce00ec3f8887b043e006c3e28b988fe3006c3f8887f10fa1fde2878d748fe71e7401d87f28c0f07bc30347f390f60b543f947f5809e20a23f9c15911f10ffe1ff88eb043e24946f047c585be046a16ec7c505b60b7444547f185be245a3f6c0a3205d1f9e00d8d3681cb039414947e59cd634c23b5c68b0ed50b4e16d82dd05a51f8e2fa83d68fbf1f7c65647e1853a36323efc29d1b3d1d9e6dc829d19951be626987668a130a746d941cf8ace005c2a086f900f2073c28441f7856207da3eec9b510ca0f944ca47db9c4a0a7c6d147d79c320a7c6ce47d585620a646d2437b8ae20dea3e9c57718f91f3e2628f1e8f9b0cbc0bb47cb8ac6039607380e500e50b4e16988968f930b6c16a88fc8f8f0abc14e8d208f8b23ac16f88748a471ca413b85228d870acc63a44b78d8612da3e1c58510f91ef62d085cc8f773a041a644a18cd239e2200c4010941183e30788a2825303bc09446c385521b0a25bc4b71a791ee61548c748f6f0a2410c46318d162ac208fc3d907ae3eb40c9819d023d177e34585df0c611ebe63a82b31ad51eb616d889c8e7f31ec1598d8287f70fec39f45e18bc23eb23d5c7791e0218ba3ccc66d0cca18122d4c6730cde16a42fa478b882239523b3c4c90aad14563c588db0a2a22ca252c76709491e461f2897e8efb09bc47747718ee209b413b88448ee321a413589688ecf1d9c136827710851d9e4b3826b10cd1296252891a8ebb17d41ee472b8e560abc14c8c8c8e57365414e8ca28e3331ec14e8d2a8db336ac14e8cbc8c630b9436c4511807a3cda219c4330e310bd600d82f4814308e4050435189d60d421f0cfeb0c610ea626383a882f70f840bd42b580360ad226dc0170a2109e600d827884fb006c13e41418b4a136a053c0a7028112f634384bc8df3005c3b846f784761eda13dc01b04f5173e00d85ce81b308dc06c403d803600f236dcea9039e012a35cc2af0562326a32bcc71053a348a316cd5b056631c2305cd771aa633e436d8c24838f071c7f340c3834e030a10fcedb043d181e0f48b988bcf07ac5da45d7848a0be4123414588f2051423d444f86561db422745b191f2246448b81851201116652a84588acb401c0fd448589aa11aa1fac3f5090901a6034821a8347068c0b643fb81da0fea29ec60b051914b604882af0f2d136e17e828e843f087c26d8f3689fb0bf41cd44db807a163410ac21501a112de1598c6c89471f2c0f981e119dd12761c18be089172f0c6ff838f1bed11866f081f3176d08ce0cd81d2844b08cc1128c1688b3328414e8d90844f34141138c3688af2ee40f98de4807700ec7e6443588f20fdc23744299ab60a7c69143a5801e0d4c32743358d720cd41c7838b1ba10cd65d98389177508a6114823517050c3621d85c885972ccc1658e33071e2f7a165c383070a2fda143c28709950ae61c68b9e8507351c5c9838d1a7d09d600d86f884d3351c0f98b92803309a4119801b003109ce6a582b318dd09a600d8faa845b006c2148c1f046e352210fc0d10036163410ac3bd0dd5071e15486f6838706ac40e418780d23eca0c0c04f1025046e027882c81430be414784d313ad02160d78ae880fb41b4722406f84e60a22032c4f30a3e155a022c34d1f41006e032858d010a006c02280a109e601f4032868d002e08b402b8591099e16e42d085650be6098c37f811b077a0d940058075091601ba08dc065008a))) (q (ReplayFast.packedGroup 6 0x2d92038c07110d7358c6ba838f173120961598e2280e315b41eb850700e20f6c43581fb104921ae2b683d700e20f6c4358edb0a0e2252435c56d07ae141c0fd48258a2220c23f9c23709e11d165b8874519a9054e0a985148e8b0e3c6644673852a1b320b8c199032605c20bbc177117519c621f8e0c810300bc3a2843d002e02040178007148514c629888ec8c07180c73c466d805e02040034629871a2f8a298c7f30c5221aa1fcc3f90cda19cc298867085370a6c4cd44119aa610446b6477d8efa209210dd00f0435169621e8100860b04e42d28304844f0f5c11383d882c33f6448440df81be058246cc1fd05b9235e28e8eb72065235601282371ffa205a457c0ef115d21a627b843b073920ce2238f5c900710ec7064783806610f47ae406589e6229c290815500c91b366db8dc5071e2ec228bc23d041912fe419880281b3205c06c86cd097e145a2c9c51d109909ce2c98272828b051435f42fb8ab60bea36ec6670db907c6434878303e1234e1b9904091a300940108b4a919f18047d148cb9fee3d3c81c48c9899213144d148c184020b72088c2eb0102044245cc10118ed22d601780d091670114327469d9d3210fc34e485d883a13c20ecc33103b107760ee885c915305b416083ea90ab21546a7454d8a9a011240cc09d1f362062236c36f08d9228669581f3171d1f660cc87d8912303fc496445d88ba11e23d1c0e109850ae615c8d588c9f0cbc12345f79176221c4a285f71255185e341864f0c2e1e8a321ccc50c770acc72842ff898a132417f44ff89ea01120d1c6430c76068a1e6c4ff07990e0e448838f07062f6a448ce31070a2fd224ec891071e1272448ce35070a2fe2210cbed1ca20e1c716441b8842106a315ce53046e3132034c06900b90286050823e8c5318a43158d8490d735f43138d7e8f6721ac638464f8cd219bc32744ab8956224200cc22d0f6600621bcc44b06f1225e5478044910b0af480d90428edf1dbc454415182a23aa227ccb571c41115e27c8dc7053a335a0d9c1b3008e00720f7c1ef08ad21e64a1850f128911be338846e90ef1684073414382863b5a435cc7b071a2d72433c867175a0e245d24867871e0e2c6d048599c420e3c5e9451396822494289422184420aac02e476583da1d9235fc8b90d7d20be5d7829f17f5208671c8bf8902b396c14f8dba8fcf36e414f8e5682f32b140bc845e8fbb2fe41598b6c8fb3067407586e485af069c16b44858df240ea1fcc01507f212123eac29918d51f165ae82b317411e5e43584508a871f5440a41a38a86068a2c5c58b12891e4662682b318051e3e3e38c6e8f0710742088d7082c3058407e44cb8a86132a081c10304c1179e629829f186107a60f485e68ecb07ac5fa471597da313405c8d6a8c5f153c022435386a6176404545e39a820abc63a43e58f22261213bc7e71aa502f613b80bd0f2d07c66b784171afd02c612980b083df07bc0f88bf4840f0f942f141e583ca081a04dc62f013513f633284fc8db70c947a24445888a4122111c3270445100608984008753005c1d442278a56089a308c1b70f05001620980048bd71b6c40844fd8cde13f21d2c6830749123e24788cc8bc71d9442844938926235a250c735139e362a24ac26f128510ae00d8929107a09bc4a5419788562162036c197033a01b21f2c3e5092a1f721cdc4a10e29095e3ec84bd0d0e0e6a07dc61102e902fe07d80f9003902f605f80bd16a9039e148828f01ce3c120d0c5eb0341089e12b902e844b08941134115899e178c08a47358e6a1ae43c745c58f8a0aac2e247c58f8a171239ac2a905460aac65341cb83960b32335c7350cd6328219cc3390ed91dc62d380e90fe110863b88421082632fa40dcc771af210846b943df9cfe18bc1ef430982820634184472387b6203c39147f18dca17d4748409b87ae0f6401f809a8c672924526838f0c651eee5ae8c7b070e31ca20dc7711c7e106c6614797973602ec61347719992390c20a8e4c8e7b24441ed885a8e2b1b941ee4599993a0acc6f7457b8baa042c2bd44db89e2355203fc01d0dca01fa254ccaf053a36821e8c7f118410116145804480ab008402a423f841a401a034c2b301210116034823b0dd6290c106804510ce225a022c0690476290c10682cf0dd608fc25484a506620d041ba85af062a3bb477580450f760f441e144a980d208ec43c43fd86fe2e9a1bac77111ee2474137882e862b206c143c82107120e2c5fc42418e7a1e5a106c77909b502ae38a80ab015e0dd2034c2870c620a1c0478241050e06bc770820d059e146429380691dd204c42cc420d859e0a1c442823d156219a426b847b041a12a2143c8770a320b3c2aa82870c0618041a48315031e064c450830b0a5219bc74883b704810a1e28c8877110a155452188b3101e0b3c521801705d611e41fe812d114214a418a85530a8a0dbc14348b390ee21e64428878915b02e45b448a18562206a30fccab198a0e345b4461b8c3e0c2c30d8290913f22b46bd48858ef2290c26dc4db12221314818487790ee22143758a43112f203c44ac6ff0b11221643b887990ea290a43bc20b0aaa0c5428c486397aa0a7c5d2400782ca001a254c4a90f9906160c28862823f403408f453d97e6105c5f7436b8dfe0af41b54259a02a0fac12c853c86d729941fd4315862a) (q (ReplayFast.packedGroup 6 0xef406881c98a5230ea0dbc54f007a220a0bdc24f037a177a01ac1010069054607090548047006c011405f80be04b2083c7b91a690126179804881d322bc477400180020e42072c0150ddd00a60108028806f00dc19940cb903a118443240b5855209d2059c01b09350296276879481473a9c1a840158c72191c3208649016a028c3ab85bd05920a2400a82e10e0a3b8408080b30c460294065886f199e319460286b70631032e05286390c8e028c32085bd05920a2400a8244814b18e432386410c9202d405187570b7a0b24144801505c21c147708089014900562d082f90196005417d40a5807a21bc45c40a38592028c0c582c5058202d416340a381d202d432086470c7216840db80a304ce03942e585f5014a0aec0e440e58c8e099c13280b50b421dd432485c30812041c07285a10526005412983c881cb0cac17c803d05da10246b984110c15029605a832b081a113a051c0e9016a190410f85a10c8e18e40a880a3014a170c19381b70bea0a4c00a801305f607542518331074e00f40bd40a58146190410f85a103ba029407240a38b42028c072c1b1064e03920a8c6410f7d03a605a8ea50b4203a47aa40b58c72190416480b50c821924170821f0592191c31c85a1036e0bbc2fa855b062e1d5c300847506e60d8c408815103363b3474b431788f211ec519844b0d920cfc1b940b5851202d2170c64705c10bbe2e185bd08f50b8613382650c920f2a164c3271ff1099e2d083270526003417a826683fb07f40ef823484cf1684193828f04ce062c320863911520b14163c33111b1099e2d0832705260054324861d09ee09940db85f507560f1a132c32704c907560cd81d484cb3b842d082930662204a129c5a1036e0f2c1d584f70be9092e00b853481270924049855a8487144c0a78d6684373fe40bf42059a5a0a7463e40b588f217a40c5401f803e02d20dfc01f0d29062e320863902d905fe3c787c70fa9040e78c8102829f20dc1f389428273094c10d4115813607ea02dcdf70562392a00cc15f02720062015c54b0a51009e2b381150e6207fa00fc31d037e0c5c00f838d0641007e013803105ea007a013c317004e0e3418e4027858e007c1908f5f09ee00ac18b817f06ca0c740068387037e07cc10288e50496016c17783b9075a009c133405b882a053c257805b0932099439c83af0daa205c133417f803e12bc2078441085e0bbc1f7824a804f009c132405f8c7a18d41bc845b02d9009e25983991d1e1d1c38e86d50d4219840bf818b0cb213ac11b88170d8e1aac757401f804e090c163805f003e0b2412582e10642108c216802a85c3009c16383bb00bd0b2620b82c8803f017c01382c7003e0b261dd8320803f017c121801f04ce139c01382c7005a0d743858e8f072a0ed4132405f8486007c13382ef00be0b24190895f0e6e1c3c81f42c9804e0b1c177805f003e099c12183b10e66099202fc01f04ce090c31284e7004e0b1c20e8321062e0ec413285370af20cea013c01f0486099c02f82ef004e0acc0154027837e18941db8321004e092c21882c911da0812164c317070e0c7202fc243003e099c013824b037e10941ab832100be09941f8829f05c1017e27384b300be0b221abc3ad04ca12cc1cc871d0d42009c1258025046e0acc80183570055009e01383210766099424b83ad05dd0ece25983990e361a5c02f83ec804f009c3b943578292127202fc4e7046e25aa02dc05b096612bc4aa83b2803f0d5c02f833b0036007c18e405f80be0b1a1abc35704c90ece257895686af017c12182c706ae0ebc1904357862e0ecc1ab87130daa217c19d43b387660bba1dbc4af06ae1074386401f80b62564751801e8593256438b8afc847b07b4278405f848608f41db83bf077a0b24132832105de017c20e8e8f0e1640fa11ec33b00362b2411e84b3095e0edc1ed8931086e0efc74b47a9803607ac0dd417382720c940b94591808a091a23fc47f0b211d4e02182188ceb08743e082110ce91b5e36b87450de70a7436646d7853e1d4a011c0b90045123e15e814087230e4429d414d891e3f240a6899882f7238c47488e102f623aa1cec88b0a1e222217ac43b1e7109d61558744846b20a41f3891481cf039c78b4177834e3db2090c4e5024105462388150819b08b40668176844f07ac5b642138a6a3fa2108cfad0de6089a0f2cca3193e0e3c5b141b59d1a1b5c0f2417d8066273a075c04500c9027e10e82750fda131c26680a3013e084c0da801b014a06740c9819904220e740be80310dea0b2c2ca843d084e08d407582f90f5109d62588275071e0bd2477c89d01ee21b2476cfef09922b7a239c62f048d0db6278840f06d9115622a847291cb115481140db88fe036a2ddc5bb2019225637283d88cc710bc82e461f8c020c322f2c89d009a22ba2a4c61f0cc6187c1c7889489c71c8c294429189c63a9414842fb836a0bea196c327065911b62f2846c816300fc05844ff8a9213fa150c2a104011fee2fa87fa90eb21d41004007805e001a0e7c547039d03ee00780fa900f0b6c4034771836e1dc23e3c30f0f8d1d5e2df875680cf019c10b449d806610c47904421893a10820e4c03d0391237e46f85270fda3b1a46fc23d01a1140e4908942834715440d1446988d611a4281837691bb035c30848db877a011244acb6d0712) (ReplayFast.packedGroup 6 0x3de1978331035a061418e81a70e52179407b80f500a221b20d3c1010b92069c17541ad82021724175876f0a2a03dc0d3c36b0391061608085c9063a2e745fc8b6d0a46161a099c2271969036e39186fe818313dc467406b8066002c375405f842e04ca005c03300d6036c0d38033005e002c1008abd01a20304095805f048e09141e5832304aa06b416783351dd60aac011412b846a3cfc03a405f8182069c25d820101b600240c28373101e3dac40287791d723aa4095822100be08ec2e240c1834e0bdc06d80330182177c12d812d066a0aac18a425b805e00cc0d384bb07961d641674185834e12ec019818501a908862388100830b3a6411040db834e096c17e8185051200cc31780da830b0a240d38033005e01142c881850b020f2a0c2c02f0066069c17e828904fe0404207825b0b220c8c19888b503b6006c0c284f104ed0bf612d82e90513080412dc1a7005e03b414484bb157a096c123830f06460bf4461887b101222c447c810b1052007c48042fd85ee16c212dc009034e0a240198abd04b60b4c19a425b8e06230c7e7823b03261d7c0ff825b0b110a26019806b834e18bc0d38033005e193c0358033059d0a062de835284ff22cc25d42758ce203520d8c3fd1759069e0c381a7040106b634583a10be60a2417e880c834f00f479b81a6835720f4446894b112225320d3c18705c60ba445a80fe834b006c727894281ff006c07f4129846a041a08cc2170c0d030e00b8894810b11e43ce406f818609fc16f85af0cfa01bc00d8187106e06ac027857b034a24ac49d85e9023204a445d81a71246021424a41a7830e027471441298036030c41b804f04fe0b7c2d7867d00de061c18f80ef025222f432d88790a66036a061c27f05be16bc33e806f0036188c10f81ad1176069c07780c310f217dc80f88bd127e06c418e832b127609d44798835023228dc46941ad84fe0b7c037801b063a0cac192879d0b1611e40d6869084ff01bc13f41b790de06da037c1870d2600f40c382e90d161c0c7ec81910c460cdc0378281009e006c45d80ef12560b5452382a703a61e7435684710b4a1cb45d9893b17760dfc77742818676006c41b427f80362512042c2e30109027600d8945030e0b8c1688357003620dc00d892b0baa221c04e88190d6a09fc1408769125e3fd4329894686f30d5c1b1c18700360ba417180ff9286251441b892b01fe221a1abc03d087206f40c38393043e0cec18e8eb50cf6006c7df894486a308040c3433b9fb6061a195c127063b0a2c04fc09f063a3f6c17283218022239a18ec09f043e0c7447382e303f606f44a1821f128a1a047df431d843e076c37f86bf030e144c17582bd11421c6414f867108ed08565e58936813f034410a88df0362027a18cc29d16b908560d88215013e1f0210ac01b04290c5e00d838d103d033e407873107b9027e04f80ce8607006c7e08d4685f714a408342f387ae225407085a885df20ec287849281b313ac06c42e18fc60f642cf85a10fb10b260f282a9104d0b1e2d080150b990b160198832820f041c6b142b789ee198a083c2c5058e35ac21f843b081e041c3008845056d0b1e16286f1087a1b0a162c2c50f5e359c5cb86ed058a1e0c3a742c5858a31d47af86f0858b359c42a84f701da1ee414e8d35119e349215bcd4f18ea178c14e8d250b420054776851f09e2087415b8fdf09610b0637f84e310890ab63258950854f21bc08081d2854b0a9c15287448527052479042759bc20e3c6eb40cd848e061c06642678f5e40142bc82b31ca5099611c818684a7330c6ec82ad1c9908ce7ae8582844f0e1c1c28cc484370abc158874481430af40504217855619ca08fcfad023d07a632a81870a61008e5258c4d004a18ac72889c71ca62c342f680230796392c09881e88047394c7288a4b189a009431589c70d9e1d2442b8e3b075a392c72686d30d3e2fb410b8023029216943a242179ca613ac3158c4d17da1c540f5807683d3313472988171ad6006c3a28e1909e2103c20c8e4b1c8639445868a510bda11520eec187079d075e320834c83a72d8464b838f192905ce0d78172839317242c381b782021d120c3c01b11ce061c45581b11d9e006c4738187003632620cdc6a90eb21b120c6c6a50d62201a0c3c51102af006c4a140118dfe00ec0ed868b00220cfc0c3815702f2228414f8476830f05040c6875282af076c73f817902ad00460bc868b03b60d2473c819300221bfc0c3819f01ae075c7db875e830f086c13941578c021bd2008c68b0692063c0ed86ff02ae074c0e884cd0022004c10b861a82af076c37f868b069206c40c78179014e061c0db81d70026186c0ab819a836f061c37f868b069206c40bc85010337220c2948842830f076c2f041798d16076c0bc86ff036e066c01e81c91cfe00ec0ee8e7f007a0cfc0c387ab12f620c20c3c3df064e061c3bc81d308be0c0c11941878a5e061c18087528337066c0e4c2e51579066e0bc81db0dfe0f7c0e481e906621a2c0cd8323109107a60bc86ff03b639fc0e4856d0d1607761a4819307b907260ed86ff02f217840e941b78fd205e60db858d02f207220eac1ed044d05e637f81dd05ca07540ed81b1011205e20eec68b03b9075661d801b0a0506de00d81b703aa140c61d41d5836e1a2c0ea81dd9d6a14a40f441d5808a)))) (q (q (ReplayFast.packedGroup 6 0x11402b82e905c603fc139809f02fd054e265800e822b0c7402b806d0a520ba4030847b08f20b8c21383af07b615941b3406d80ae0ba4030847b022a13fc022843b038201b411d81f680db018408a88db09fe011402b82e908f60d841d784270a8a0b8c23c801700da11bc11f81fa822b015c17482e3063a03fc083409f90ee0192030c05705d2018203ec38d1841003e04f85510a9601f42a6868700ae0ba418e80610692085c23c847b03260bec2538397001d027e2a8854b00fa153418e801700ae0b8c174864b064e01841b1847908f60bec0d185f507ee11447ca85a880fb15541d7854b00ae0b8c18e836300f9015e0a981c3008a04544018181013e054c0e1804500ae236c08a84ff03820ebc3708845020e20a40ba84208387061c02b81068303015c0a985ad013e03ec083818709fe236c02281c1100620a438a81758f220acc456415380ae153c0a2c187020d047600882ea81b71d94420405782a6036c04f817500ea1bfc37080570a8e1504590822f0dfe0bac0e781cd0289015e04f817500ea1bfc37080db08c6151c00b868d01f6047402b82c305ca10d426a41759e7e036e04f8529046a036c0a9c153075e061c3754153813e18bc2a783af026f14a406d8234813f087c44b809e82530b5c0e1412782021ca40e9411d84c61a2417540cf8e7e0e3c3e2403f83a200fc06740fb80f203ec1748115822a18bc0ee4115810a01e407d82e9063a0ebc16084f500f20c7400b80fb05d20b9404281150a8a176434583bd046a04746608f5f0c0904763458ab114ae2f940c08800822b061c008812882230b942a7801105d20c7412b40fb80c202162a7851100f20c743468f27010a1afc12a408590ea0bc2030c079063a01842aa8363010a0ebc08a406180c2021603c862f04ed018608881af00f20ef41dc86db00c22ac43e6832f0cd201ac0ba80fb026e135c810406180f2018400d8084822301e4088862f07720ebc46d831d023a0b0411a80531bee391c62281531c89047608e8111024e0bc413fc91103f5049e03c862f075e0f6c43a81a4823b01e4088862f075e0c7408ac11d05c601f617d83db00fa045208ec31d04fd021617d84f50a420212088c07900c2006c18e82fb023a1484088411d80f2018400d84f5079d018618e814f00c2041a088c079063a006c1e78085875e0f6c1eb807d90ea09fa03cc0790aaa230203cc20105ba021403e854f0a8a154c3bf8017022201e408e834280f3021403e877f002e15142a9854f022204741a2866903260644042807d0efe005c2a285530a9e04441ee81270dfe098403c8915122e0a243be858505b21e72093c80f1cfe3dac2f58ea4823b047414b4085898a133426881110402049c16e854f010a0a5e01d8289922a1fdc48b40858a9e1dfc26884cf098a04741a183450322064c333846d010a1d7428382cd05a5047608e823b00761de414487c2824f01f416e854f05ba049c29484d1099a1314088811d0f9e17ba144c2df0f3901f61678201075e0ef427a83b901a2005c16e854f0a8a12ec2b08529022201f42f7811d8076245a03ec59f1ebe1c2408e807c8503005c08841b7842a06da088c68b022109fe160825484ef085c1e7425b8cca0d1210bc217030d06c60d88381071a369a12bc18704ab04ac0834251830e21ca118c71f173906d626384d30a4a1f8a0d2cfad0ec5008e011810682cb39440838ced013a345a0abc57902ad057e2758720824f3c8c093400f801e1362091c107048a061a07bc6d7055603da088c5d90c11027628e884d036a1d1a043c1ed0f49001e0b48231001e19b40b4816502d608c47a9800f005e0e6c18e81691e9214a400382e902d23d24083808f00c302740d24007800e08c40b4800f00c200bc0b2816b1ea616543728f470a51001e0b4800f005e05940b582311ea601842ca8615000e021c2c182570ea23d2408384a502460dd2030c16502be05a4007802f00e60944088400782ca057c0b4802f000e01cc3a8800f0221001e118844702d2021c0078061000e0352118c23104a305a43a84231810e00bc7ae81691dc217243c04087811e08c40438080846305a4301847a815f14f45e7406780ce0de405782fa845716bc037888a842f0c7417180fe83c71a0c14041c9856239b20d6c2a50d71069e01087a8805300b40144185801a0fe209fc22b119504860f1812082370e7c39140f78e8a1b3414b86d68197032c1f3883a81e3005c294839f080a0234262835f07820f0c2a980f10cde2b342418ff31ed103c61cf8e7d008206641fa408d873e04fc1be85f50fe20f541b0861907820f0c04688be80a703c402981851235014e48b80f10a1e014a078c31d01ee046c0c3832f01e22fc443d818181de060208dc31d023503c6078851501de085a08dcb991aea06b410b850f023503de0e48bf1034e03da10bc50f10fd069e287891681ef0c7418782d112361ed443e882b04a21ab435786b30d6a2fc45cc86fd0c261a9c3b4850b0a1a006c0c380f706460cbc3c58f3b0cb63fd42e888d6830b014c287891481ef0c3c77083310a2a173c289405380a62e740c38331065e03dc0d3840f173a006c0c282170fba089e0cf806b11b9085e30f84f117a1014e02981c990f60c743fa41ad846221f20d3c2eb0dfe0af40c2cbad10420a7434e8b6c80a7014c028831d1015) (q (ReplayFast.packedGroup 6 0x17243de83771106002417a80268057080409b4019803200ac1d780bf001e08d439181de80330104294801709ea0ee404680190151010600c83bd075e005c27a83b9145e001429480450a8a01e4020866f0ada012c24180cb017a01c2054c00f0402036a038c00f016a049a020c00f0a8a14a41ed80171d220f5c0cc8193033a01c42b0804b008212242d180cb08d611ec150810480f316841f987e300e31ff403840458a5200141dc8019077a0ebc27a8521114e27ac0a78f7900f2032c163822480330ef40228019077228bc3e6401987720ef400c4045877a0ebc00b84f50a420ee40548529008a3a42054c3b909ea14841de83af015100661d78529002e13d400780451d220f642b6852106c200143b887cd06c210f407c801903f901e61d7801709ea087429086f907720ef403c810f06c214a43f881351d21043e1d784f5043a0ee403c83bd0a4202a62948e91145e05c203cc4f5075e087437c83b9000a01e4007810f01520804082410f843a0ee427a88a70a420ebc087814d1ef2081a087c3b9001e07bc100823480f3005c01980e10fe214a2002c00f000a043c07b81150592047c03c86471e46121208fc00f021e001408f83e2821f3d7c27a81c1000a0d6c023800f1b16043c791811f840200ec11a410f801e2302002c35b001e043c08f800507c5047e0078e6482230454164410f821e197c00b84f51ebe174c79b410f801e045416480f7021e044208ac2a3055e074a088c00f01ee191c76d85c9110600f41008251071e1c62087c00f00f310ec03c40db846a032c06d410d8c9a050432a410584a607bc11a40ff89de057a068c5091989022604480d081fb099c31d4089863a02241a8401f821603bc189801e81e30c54211854881d7067c07b40dd85ce072a067c2bf0f9503261718562810f021c7e840b18026044c234405b864a0c12023c005004200cc7af8047087a08ca023cf5f00b5008e22989148033011c39e8377074606ca002c021108a00147af80231c9600640644023806610f400c8f5f004605a408281188047006421e8f5f00661b7c01181070b1a080448a80258556377200cc033001e197c067843d0b0204040e0907902d2131406e872f12fa19d400c80d101d6009405840eb9dc2003c12281230d260852067cf5f1c96003c72484e717ca197c72381070b1a114c0d3815705e21b3c42d820d0dd2092411c8a5704f90276083858d03f615e448a400580420014067843d013a3d7c5178e53020e008c0fc826502c9027604e80cf9ebe392a04ec43d0202001c00cc00f0ce2008a002c021108a027400280cf0b020062012c3d304220ca408f4019887a0404003800f00320a7c6da40198cbe006414f8dac8033006414f8db0803316ac00c84130b2e009440b82370da21c0414f87431b66143c0f340cf8cee001632f800f006603843c184fd1c8e33a471e8e4909c213ec06f812f01fa3b0c2438e45029231143128005004a38dc09f8d1105f216ea04ec021013a1e0c064c2ab0f3902762d58118807301ac308402181923b6c52180c9020e00e401084b5001e373c106823b054637aa010c0391c2a008461f82490dce041a010c0c9007238540838a430a2e12d404e81db1c2e137c1248bcd004209ea04ec107122a07d45e64039807237ac04e82a31b9d027601c8deb013a0abc655409d8192033c01c82471bd6001c0358299139e367201cc0cf1486032401c83cb078a09141e6900d0bae0c046ce829d052a1f5c6558dcf02aa111201cc0cf1c2e290c01c809d0f1a36743eb82cf053a19c4655409d819208e46848e15020e027467340cf801e00e61008e151486033c083801b101e2f3467386ff00722454010812104de20a2067c28b0193041c0c380c9017e385a064c533020e38542c68156817f003c10040ad800e3af2054c0f10195027e007824680e7049412e406d81ea043a033c06b03290196306818a80c3214444e80650252019c080889d13362334077806103a61eb416a890912e23a6c4ad829b0aba05ec466889d01de1b8c3588997021a0322033c0650202214444e812913362334077806103a61eb416a890912e2204474d81bd12b60a6c02783e702b5018607782e900c22422032c1af02c218c40dc893480c305e4026c04d16b9015e174876a808b02b40b880a9017d003e0328061001e015c2a3827f008a070407d4045801e011403083b9077a019c2318a7304e203ea030c067001e018402b40678222003a032cf3f001d0116007854b001e015c02282e900c31a3423f86ea808b003c02b806105d21a3423f804480c3187c07d404589ea01140e0817d0e0d0116067810680331e9c626400f863a015c17482e300c211ec0368065087a04c43388045001e053c37c808101e239dc03386c5019606bc00c816e80cf015c171806500c219c400782e908f610f402286f91cee0c74040806d029e03fc0338741062e10a2032c06500e6191c007407380c201cc40180ea80e7019418e806d0a52015c174806108f611e403980450476109c1d7877910ea0d9a039c065063a015c036852905d20b8c00b80ff00ce1de443a81b50aae07ec17f83fa80cf0cfc18e806d0a52018402b82e90a4e084437b845d00ce01ca032c31d00ae01b429482e900c211ec23c82e3002e045402280ff013e08441b7815300ca09ca04fc31d022a) (ReplayFast.packedGroup 6 0x192435686b30d761a9c126824f018a080c0de814b012e02340df810b12d9024e2db85bd0496024c097877712c2248c1aa88f1016f063434d408d85ca1f243bd40758b6e16f4055812f020a3b8403a81150626023203ac0511dc2018407a85bf020216dc2de80ab0496024c09786370c8a192404b852b0fa20e94046831b016e16fc770835505d20a9c7848161032201d205bc009040602dc2af86ff023d02de37186b101b60b6c0e9817705ca030204bc6370c9216dc07383071e0a0a14172818f0ec1014605e8ee110e216dc2de80ab025e226c2db85bd0156092c45185b70b7a02ac049888f0c9216dc2de80ab03520c6c125812f0c1e0c4c04b863704de221c44c835510f601440b380c711261a8c17286bb1e123b8c0c78f5a80a30c6c443835500a221ea055c6490c6e055404cc6830689024677085bf020100162db85bd000901862df802700c1005e27b843b0b99001600280168117007c327405d80ba088a03ac5db01b901ce0ed816e80e31e4c134406b877621a432a406983f6051a02fc021062a194420b862880bb003c15684bc807f11240be844c803f003c100801f030e041c05186ea803f03ec00f84f3001e017417b812d08ca172420780050b8e3ba418684bb043a01a40c0837d00d6017c01f406b8dfe07e403884da807f003c100803e80d3003c02f82010045017e07d801f001e017417b812d0f0e0c34521820d0476044200fc01f001e12ec0078119044e071a00fc0690476017c00281250ef202fc00f4069801e12ec39a806b0941017e0078069096e1f9402f83231f2901a6007805d01f6119400784bb044e12da02ec005017e002402e8147020d0176007803a8073119c01c4035a00a065463d4023804e007e00f826b021e09b407c401f804e0522004c027001205e40a4400980120b9434581871d7218c400f802301aa39fc1d48f8500ba17ec034807302da0d34130825d09020764310819d0472100405b803507c101ce004801f030e009c0bc89150c62003c2b780e902024012034c01f004602ac06a405d8c0a1e643f585dd0205007e0c3863100121804011805d003e11c40558068803f00240c38eb9004e008c0bc805d00521804079800f02860b44124801b00c203a43a285b30376086c36781e50dd20cc413c888111fe241400f88b680bb180411382210156017414f80748047002417280730012003c01381870c6205e448a80230c0216947d69005024a03f2011c02702f20024007802280e7002400780271cfe1bfc48a8453030e18c401386ff122a002400785a50156401423880e8801302440758187001216e42e08093080e1a2c0ac811a8013002404880eb004e061c25d82f70d1605e41a580e90202062448a819300e613740ac84ac80e71a2c1a284070ae23f0c039823b20090026521809101d60bc42fe81090116086400482f48117024407582f10bf217f404584070ad6026409a84f70f7a17ca08dc4dd0c12097c1078130821303ac0c383a902120a0427b80d4821303ac04881870752054c2fe811b148615d41a581910d810246332866f01220424130411b887611c40558a4281233bdc075809108761e8452140918236067c0758187122212ec2ce803b0b9a13dc08080e90121046e0cf80eb0b3a061c3bc820f0416046c310419f85ee061a0ccc28d051e004c82840eb8cfe1e7c0c384bb1d721a2c079834b07d6064c13080eb0f6d02b607080ac832b1f4c08340658532321200bc0170425010600b806480570104015418b80820d8a094c0410251018602080608197010406541858082393a0c0c04105f504ae020812a82f7005c1794175802e0b820b8c041035505be02082c082d301044a0414f8082053a040c0410101059600b818482c3010425f415f802e1c9a0adc0410485054e00b81e2829b0104215407f802e01fa0a4c0410b11051e0208234828b0104409413f802e1fea09bc0411ee504d600b81468267005c3844099802e0262098c0170bb104be00b85f4824f01047584125808214a2091c0411ee10486020853e803b005c00e411f8082208a08ac0411095043e020883e820b010442740f98082218206dc041105103060208846817b0104405408d80822072044c86500830c74100804080e320e44894041807640b4020821f0f1100b60168625083a01c203cc0790a32122c4348089179101e605e8bc1011a146403c8246817b009c00c8bc1011a146403c8bc702ae2e4a054c027122901e646f8078811b14645e0808d178e028e5478078811b2e0c5e082290a3a028c04680a8816b0a740f240a9803213942bb85390e9a1b541998f5f03c9028e5e48089091502363c98b9281130acc14f81e50f062e8a042c4f70876172a03ac1b11b42366c1c38ba480b30aac6c1401980ea009c6fc80591c0a006428c4059810a14cc0138bc51a8e0c0c255894300b2091c28d83b11be902162058bc480f3001400c40758112351a038c0a30e75012e27b80e4808b10ec06040418112041a013c58d000b00145218027000a0ebc31f821f001e080401d8074804f153c00782010289003651f804702662da2002c0bf004e010479f800f12220dcc0ff86df001200341a380048083021479f821f001e010421e891103be01d40e340279e7e021400780270876010648881fe804f021405f84f31e7e152c007903b0312))) (q (ReplayFast.packedGroup 6 0x12d46ab80118afe0272006c825195d00060068107001a21141d883bb077a006c008843b087a109c32184e504ce009c4fb884507620ef41598cbb198e32fc312870108fa0002013ce3b1ca600dc3a2401180620d9400683bd06b613dc0238011006a0acc814401186b6003402383b10776031420d833914990036063800d07620eec01883bd05ea01ac04183db0046004443a807e801b0ef41d8808910d200740398083004e003409581fb01420694173809a814307ec0508632811301a4055407f85961084312838280d3006c001404d9dc23a6403f8100802302241f380688007041c37580a310d6031c001804d0022200c3e2404d820e1bac051800304620132001c6eb10d6031c08380a3008a0e3c61480bb019613ac008803b000631ea065c107071e21ac37580a3018e004463d82b31006360a063c869003900ae0558106804f009c01540c5804e266a061c02702ad03060138942817f009c0b840b7804e0bba039c02700e502ce013839c8157009c0a74095804e056a049c0270a25020e013812480d3009c4da405980b204043388447059d0166003805900d2111c3388083014a0f3a041c007011501a60348ee10b921a4c00440699ebe19c41e74059801e19c46284053804e07ec37f8052805b35d400e8059001e004439f401d803a0164034802d0e7d01a600e8059012600b43e2401d804e016400781070156025402f814f010602ac1d8803100d2038c4bb84310186007426483711e1901a6013805907620eec05980ab000e041c0348405019635ca034c0270e7a01cc03440b380b20eec0078684815702ac01883b107760d94226805f0ee20fea04cc2b3013102ae01383bb1036041c1af899b01561cfa02cc0b300b234e2059c0270076080448a81070157028c04ec5770089020611682470102027413988bb063e040403f8946813b0244250800b0359020677e82470102027411680a5804e250c1bc81848103009c7708247010205341bc8efc81030ac413980810fc9027613987e5008a189c040c02d1af101fe01380b30156007c253807f0d060b940c5810d07f501fe05980ab0102129c04e809107f6017c03f80a5089901fe1af8361094e007c4e98479016e044c08b807e816f11e400f8f1304e20dbc343815e816702ac1a884b68157020421e88c1004e020421e84a7003e274c1118687101a02aa040c01f094e02cc224858f01020f2a059c09d016e038c76180b2816f027477080b70166051407b85a71ea902de013818b00a902ce00f84a7079502ae0c58706814b0c9c3b6409d803e2292048c0270315015631680910e7d000e11b881711aa01dc369800301de1a6402a408f8bae021e15e819880bf009c0c0402f8092075a012c01f001b029410e80ed010e003404780250ce208040268ddd00460834105840d052a36ca012c08f014a39440178025009900be023835b014a30ec01780070eaa017c278408f808e0d6c076800d014a30ec1c68beb0ae6027402687ef0ce2017c0284087814a021c1c783890afe01343388007015a16944314087814a023c27c857d009a19c4052808f09f215f402680ad010e12340b585810335021e0478287043a02ac0438e5d10ba2162055c08f050e02942be804d015a0a7c433408f811e1692052c027020e1bac1d8802b005b003c0228671002200bc00380950b4a04044e7802d081e13c4214402d800e1d6405686710852197404b8169014a0a7c0168cf2814b19c428240978392124403ec2990d990046022807d012e16ac15582b100222d2c3a58c1d183e1e0c2c08c21184e107401684f1181e07840a88c0a8023025c14f85ab00221e0c69580930e81004604b829f05620aac3cd80a503b61bfc03888a1057a054417582450021029603e809711a2011440b86cf0e921b443a186d30e220ac42d584eb03060a0c2c0889f0c4a127c052875b1aae10a4260850f032e07c42da4097812e02665d080931b05025e7af86ea80fb011411b807d086641cc1e8407d8b5601147e280b3046e1d2c3c1807c808b01145cf4095800e00bc10e812702420ad2022c045012a35647af8d85006635dc21e829f1eba34b204ac38d1b0101166c082b9008a35da049c38f020d01160498c7d056608140228d84812734ec1548c7c81230e24083408d84ea14b203ac38d003101b6003806181ae048a028c01b04790136100803b015101060208099000a003c32a86dd13863b8424682e70c2e066a020c005003e22940028ee100120404139400580a201340028ef70ff22302002c2e9001217ec0268051003e0cb40ac8ff9012200140c0804108b1014602880050b7a16dc0978095030101463ff86010131013602686490b7e3b8408081e500c23b84036404d80c2014407a8ee10b7e04040558075012a024c0268311011a0b540e9860118ed02362db85bd0156092c0978ee10c92231c46280970fa20232026cee111760d54458809500c203d4026409380ea16dc2de80ab049604bc18d83130126140c1f28355012e1e243e886fe812b00241aa803c812702ac028807506360c4c04985b70b7a092c04a894306aa002448a80bf100d025603a80ab00a20c6c1898093012a018407a85b70b7a092c097864904de02dc05f80c1018a02343e88097125e0d5448040c591f20d5449540c185aa05da05fc095067a3b8409480ab0ab2) (q (ReplayFast.packedGroup 6 0x76c007800500060164015800b028601a400484030bce1f9c27880b90972103c1498076802700246d0829f1c45003600280010012006c254838b01a1001e0048718800b0004002800300b2002440a40058002003c03480090e32006c00384eb000a069c36783b10e92034409d86d8800b00040048a490e3207ec0028902800f002435e4005801e180430f802f00090006004800d000200d4009803f000e0164080809700ca150a000c00f001200c40168001048d003600b800d00060b3a006c01701a6076c00f801500d200a44e386cf0e921b4c388800d001e00240138eeb0046030c0b1838d0039008e0078331047240dc011840f053a0144012401f83b6005c01480d309ca003c004801f079e035443a824906d209ea00fc00d001e3bac1e54017997207ec007801f002e0164019865f006e00fc0038ec302d20ec4080835f007a05947b5817a806f0cfc01980df00860164007802b0122022c191824500ce035c09c402b80121c1a00bc01f0682034c004802b00e613dc1ac8017076200dc048832f06621f3c09980b70ecd005e27b80d303f6003c01b809100921a3c00b403780120d3a009c00900c20e340094035801e0024239802d0063000c01a402d801205fc01880c3005900d602c878080630a6405a402d8012365c1578c8e800300240008458802b00540048046805700242b440278006002432b838d10e50096004865702c6164c6314023805213940048025071a008a012c0090cae058c2c98d0080472d7c5d5841f06b9007e001800f03b6000440180691692271c3678749001201bc22b83fb0e8a15e414f8bff01b216bc29d401d8012057200dc0090be1005e1a685c6802b002402b8b6a8027002403c82af05322d7a008c009056201f2004c01500420054008801300360074004802b002d006e0c380231d72005e043804e8027003c00a8011003613dc16280390022006c00a804b0026005c2ef8052803700540348011003e0d0400d8003008a01740c380930059006e00a8017030e00ea00bc045002b004410081fb1972005c00d8025015a0052012c341067e1ec401b8258802f004c00b401b8402003c034801b013e020425580c080370044100800f197207ec0ed806906820cfc12c82ed05f20c8c192817d169200943658e8d003500260088021001200d4027400980021684039804b0522002427b8031106601542ff83b100be05040138174807303342208040803f007c03480110072091c04080331eba01c422181e8808b018c027403b8f8a1cfc0f9804c806b004415e8ff90002003c7a0878d05e1005600880010cd5004e24782bd0b4213dc00280150096214c2e685ff02aa004c2b7878480370244022809918ba08245fe4017803e13dc17482e300821bbc7fc84410659001600b800501090046008803b0036016401a81db0dfe01c476982af03aa1eea01ac04d0076006c02c800f006a004474d8ff91e82024403a401b8022006c03882b10a09006e00d804c8073086c13980710032166c2bc80a8803700ec007803500223a6c0fd81c50036000c01c8f9500da029c04086110016350a01ac0350076004403f80e100b22214035805a80ff00d4011801100eb0a0c15787b280d720b4026405d82b201aa02dc6fb009901067d180410f7900d601d801103f61e3404682408037086c2cc807500f10046008801b1f2a0be402d803480a704740264035844e004200dc011000632e400d82bd0946013200dccb900410046006801b006a014c01a801100b9015615e804e806b003400d80110b4207ec24784e910a60af41f482f900aa039417f8779016200d202ac1fb10a6004c15e84e90b4217fc0aa82910f0a0dec06a401b802208041ff804c8023003401d860101ca006c00888c9009d00de1918036802316840fd83e90646004201ac33f006a0d0400a87cf0b421dd40fd82e3091e0684184401b801a00ec300801b00a703944648052803716840348015206e103c00f81db03f60fa42eb84f1003500ee100802180760132006c055001a07ac0f687dc801b01a400680f109e10036392800d071e0082039c2b7000a15d2037c2b30de50196207805080c7003c047406180c20abc3f0406180ca0792027c6ff009b21ec0268061009e036a030c01f0ae602a2026c12b020d009607f81ba8007000c012818704020ba41718059007e013403480bf00de08ac05e80b318ad009600f8025048e022c2c085a50795001e00384ba80bb00241e74057853a2ea2023c38d0fbd00fe0368061024e3bf201ec35b0106011a015c011030e01a40154037802200dc03488e6806f00ec01e80010022061c02a8011007a061c3008036807b004403f803d00220b940348320807b0b74008c20100ae0c940a2800f024e0ba4171803d0ac6024438c8011020d00f6192832700d201cc0938341007a02441fd403d828a3b14261803d00ba00fc000879680bb0eec02a405780c6015c044800702e6017403480a51eb209ca044cefd00c702540448123026e018c12d830a811302540448734812b05141718ebd012209cc2b1817e81130514100809105c6158c75e817e80bb3b8402e807f830e00da02ec32700ba1a1c0a2865301920d12039c5c9036d01ae73887eb0f4500de0348094806b06740674027889604fc15d401b804201a400d80c0802301a400880c08037) (ReplayFast.packedGroup 3 0x200840028009000e016400181eb03da2082001c00700b200240018706800f001400381eb03da006a003c009000e22840f98318800b0134000c20100020014004872b00320164008400580d2076c002800d00060164005800f0012218c278840f027a02ba007c00d00b2000c004800f071619e2007c00d00b2001400080128017003c002800d00b2000c004800b105e00541c580090cf1005600487da801700340ed800500060164015800b00120054431807b0fe6103c7f880ae802b076c0348005001a000c02c801506da00242014015801a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23542 : (runProg 6 (evenMask 217) (s23542,get4 s23542 0) p23542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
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
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h44 h48 h68 h76 h82 h88 h90 h96 h100 h102 h104 h112 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s23542 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4734 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),Z6064,(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2122,Z6890,Z2122,Z2122⟩,⟨Z3113,(R Z7726 u44 44),Z3113,Z3113⟩⟩,⟨⟨(R u102 Z282 102),(R Z4936 u76 76),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u26 Z1236 26),(R (R Z6391 u88 88) u116 116),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2328,Z7095,Z2328,Z2328⟩,(R u63 Z3269 63)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5254 u48 48) u112 112),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1482,Z6616,Z1482,Z1482⟩,⟨(R u113 Z2633 113),Z7413,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3593⟩,⟨⟨(R u15 Z731 15),(R (R Z5694 u48 48) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1822 36),(R (R Z6779 u68 68) u88 88),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2879,(R (R Z7564 u88 88) u116 116),Z2879,Z2879⟩,Z3886⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4768,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1079,Z6124,Z1079,Z1079⟩,⟨Z2155,(R Z6949 u88 88),Z2155,Z2155⟩,⟨Z3175,(R Z7766 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z5047 u48 48) u76 76) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1298 26),Z6448,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u102 Z2382 102),(R Z7123 u44 44),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3380⟩,⟨⟨(R Z587 u44 44),Z5314,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1520,(R Z6656 u44 44),Z1520,Z1520⟩,⟨(R u113 Z2727 113),(R Z7490 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3682⟩,⟨⟨(R u79 Z755 79),Z5850,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1900 102),(R (R Z6805 u68 68) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2947 113),(R Z7594 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4810,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1123 u82 82) u88 88),Z6163,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2179,(R Z6996 u44 44),Z2179,Z2179⟩,⟨Z3216,(R (R Z7820 u104 104) u116 116),Z3216,Z3216⟩⟩,⟨⟨Z374,Z5099,Z374,Z374⟩,⟨Z1371,Z6532,Z1371,Z1371⟩,⟨(R u49 Z2518 49),(R (R Z7153 u44 44) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3458⟩,⟨⟨(R u79 Z658 79),Z5409,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u96 Z1645 96),(R Z6704 u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u102 Z2782 102),(R (R Z7515 u88 88) u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3769⟩,⟨⟨(R Z940 u17 17),(R Z5960 u68 68),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z6832 u68 68) u104 104),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z3005,Z7629,Z3005,Z3005⟩,(R (R Z4300 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4898 u48 48) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1180 u88 88) u95 95),Z6336,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2229,Z7071,Z2229,Z2229⟩,(R u63 Z3244 63)⟩,⟨⟨(R u65 Z440 65),Z5200,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1414,Z6568,Z1414,Z1414⟩,⟨(R u49 Z2543 49),(R Z7340 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3536⟩,⟨⟨Z703,(R (R Z5503 u48 48) u112 112),Z703,Z703⟩,⟨(R u102 Z1756 102),(R Z6736 u68 68),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u127 Z2834 127),(R (R Z7536 u88 88) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3858⟩,⟨⟨(R u18 Z973 18),(R (R Z6011 u44 44) u68 68),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u36 Z2036 36),(R Z6855 u68 68),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z3056 127),(R (R Z7679 u44 44) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4634 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4744 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1048 u17 17),(R Z6076 u104 104),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2133,Z6900,Z2133,Z2133⟩,⟨(R Z3122 u116 116),(R Z7734 u104 104),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4949 u76 76),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1277,(R Z6400 u88 88),Z1277,Z1277⟩,⟨Z2345,(R Z7100 u104 104),Z2345,Z2345⟩,(R u127 Z3295 127)⟩,⟨⟨Z512,(R (R Z5294 u48 48) u112 112),Z512,Z512⟩,⟨(R Z1496 u95 95),(R Z6631 u104 104),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2645 u116 116),(R Z7446 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3620⟩,⟨⟨(R u15 Z737 15),(R (R Z5704 u48 48) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z1830 36),(R (R Z6786 u68 68) u104 104),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7571 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,(R (R Z4036 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z4780 u48 48) u112 112),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z1083 18),Z6135,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2165,(R (R Z6956 u88 88) u116 116),Z2165,Z2165⟩,⟨Z3196,(R (R Z7779 u104 104) u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z341 79),(R Z5054 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 (R u18 Z1302 18) 26),Z6459,(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨(R u102 Z2392 102),Z7128,(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3397⟩,⟨⟨(R Z591 u44 44),Z5326,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1534,(R Z6664 u116 116),Z1534,Z1534⟩,⟨(R u113 Z2738 113),(R Z7497 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3701⟩,⟨⟨(R u15 Z760 15),(R (R Z5858 u48 48) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1911,(R (R Z6813 u44 44) u68 68),Z1911,Z1911⟩,⟨Z2961,Z7604,Z2961,Z2961⟩,Z4178⟩⟩,⟨⟨⟨Z146,Z4836,Z146,Z146⟩,⟨Z1129,Z6248,Z1129,Z1129⟩,⟨Z2183,(R (R Z7019 u104 104) u116 116),Z2183,Z2183⟩,⟨Z3222,(R (R Z7825 u44 44) u104 104),Z3222,Z3222⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z5135,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R Z1389 u95 95),Z6540,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2527 113),(R Z7157 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3465⟩,⟨⟨Z671,Z5415,Z671,Z671⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),(R Z6713 u68 68),(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨Z2792,(R Z7520 u88 88),Z2792,Z2792⟩,Z3813⟩,⟨⟨Z951,(R Z5984 u68 68),Z951,Z951⟩,⟨(R u102 Z1975 102),(R Z6838 u68 68),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z3014 u90 90),(R Z7636 u104 104),(R Z3014 u90 90),(R Z3014 u90 90)⟩,(R (R Z4354 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4902,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1186,Z6348,Z1186,Z1186⟩,⟨Z2237,Z7081,Z2237,Z2237⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z452 65),Z5205,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1438 96),(R Z6584 u44 44),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u49 Z2547 49),(R (R Z7378 u44 44) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3547⟩,⟨⟨Z714,Z5507,Z714,Z714⟩,⟨(R u36 Z1770 36),(R (R Z6741 u68 68) u104 104),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u127 Z2846 127),(R (R Z7550 u88 88) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3863⟩,⟨⟨(R u18 Z981 18),(R (R Z6019 u68 68) u116 116),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z2084,(R (R (R Z6866 u68 68) u104 104) u116 116),Z2084,Z2084⟩,⟨(R u127 Z3063 127),Z7688,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4678 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4750 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1063,Z6088,Z1063,Z1063⟩,⟨Z2141,Z6934,Z2141,Z2141⟩,⟨(R u127 Z3151 127),Z7740,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z294,(R Z4964 u76 76),Z294,Z294⟩,⟨(R Z1285 u90 90),Z6416,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2355,Z7106,Z2355,Z2355⟩,Z3320⟩,⟨⟨(R u79 Z550 79),(R (R Z5299 u48 48) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1505 26),(R Z6640 u104 104),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2665,(R (R Z7469 u44 44) u104 104),Z2665,Z2665⟩,Z3639⟩,⟨⟨(R u79 Z743 79),(R (R Z5832 u48 48) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u36 Z1843 36) u44 44),(R (R Z6794 u68 68) u88 88),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z7583 u44 44),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,(R Z4060 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4784,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u18 Z1089 18),(R Z6143 u104 104),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z2171,(R Z6966 u44 44),Z2171,Z2171⟩,⟨Z3201,(R Z7791 u116 116),Z3201,Z3201⟩⟩,⟨⟨Z349,(R (R Z5069 u48 48) u112 112),Z349,Z349⟩,⟨(R u26 (R u18 Z1306 18) 26),(R Z6484 u116 116),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7135,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3434⟩,⟨⟨(R u15 Z634 15),Z5392,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u96 Z1541 96),(R (R Z6680 u44 44) u116 116),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2750,(R Z7501 u88 88),Z2750,Z2750⟩,Z3722⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z5865 u48 48) u112 112),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u102 Z1957 102),(R Z6817 u68 68),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u26 Z2981 26),(R Z7614 u104 104),(R u26 Z2981 26),(R u26 Z2981 26)⟩,(R (R Z4240 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4885 u48 48) u112 112),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1155,(R Z6276 u44 44),Z1155,Z1155⟩,⟨Z2187,(R Z7029 u44 44),Z2187,Z2187⟩,⟨Z3226,(R (R Z7831 u104 104) u116 116),Z3226,Z3226⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R (R Z5179 u48 48) u112 112),(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1394,Z6548,Z1394,Z1394⟩,⟨(R u113 Z2533 113),(R Z7166 u44 44),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3493⟩,⟨⟨Z690,Z5441,Z690,Z690⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6724 u68 68) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u102 Z2796 102),(R Z7525 u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3827⟩,⟨⟨Z964,(R Z5995 u68 68),Z964,Z964⟩,⟨Z2015,(R (R Z6845 u68 68) u116 116),Z2015,Z2015⟩,⟨(R u63 Z3019 63),(R Z7649 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R (R Z4456 u48 48) u112 112)⟩⟩,⟨⟨⟨Z261,(R (R (R Z4917 u48 48) u76 76) u112 112),Z261,Z261⟩,⟨Z1194,(R Z6364 u88 88),Z1194,Z1194⟩,⟨Z2271,(R Z7085 u88 88),Z2271,Z2271⟩,(R u127 Z3255 127)⟩,⟨⟨Z472,(R (R Z5218 u48 48) u112 112),Z472,Z472⟩,⟨Z1468,Z6596,Z1468,Z1468⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z7396 u116 116),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3569⟩,⟨⟨Z719,(R (R Z5634 u48 48) u112 112),Z719,Z719⟩,⟨Z1809,(R Z6747 u68 68),Z1809,Z1809⟩,⟨(R u127 Z2852 127),(R Z7556 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3874⟩,⟨⟨(R u18 Z985 18),(R Z6027 u68 68),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2108,(R (R (R Z6875 u44 44) u68 68) u116 116),Z2108,Z2108⟩,⟨Z3093,(R Z7698 u104 104),Z3093,Z3093⟩,Z4698⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1074,Z6112,Z1074,Z1074⟩,⟨Z2145,Z6944,Z2145,Z2145⟩,⟨(R u127 Z3162 127),(R Z7753 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z4998 u48 48) u76 76) u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 (R u18 Z1293 18) 26),Z6436,(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨(R (R Z2370 u38 38) u48 48),Z7116,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,Z3357⟩,⟨⟨(R u79 Z557 79),(R (R Z5309 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1510,(R Z6648 u104 104),Z1510,Z1510⟩,⟨Z2700,(R Z7481 u44 44),Z2700,Z2700⟩,Z3665⟩,⟨⟨(R u79 Z748 79),(R (R Z5843 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1894 u38 38),(R (R (R Z6801 u44 44) u68 68) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2932 49),Z7587,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4126⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4796,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1110,(R Z6152 u44 44),Z1110,Z1110⟩,⟨Z2175,(R Z6989 u116 116),Z2175,Z2175⟩,⟨Z3210,(R (R Z7800 u104 104) u116 116),Z3210,Z3210⟩⟩,⟨⟨Z365,Z5081,Z365,Z365⟩,⟨Z1364,Z6519,Z1364,Z1364⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7144,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3451⟩,⟨⟨(R u79 Z647 79),Z5402,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6692 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2776 u38 38),(R (R Z7509 u88 88) u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3749⟩,⟨⟨(R u26 (R u18 Z875 18) 26),Z5872,(R u26 (R u18 Z875 18) 26),(R u26 (R u18 Z875 18) 26)⟩,⟨(R u102 Z1967 102),(R Z6825 u68 68),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2994,(R Z7623 u44 44),Z2994,Z2994⟩,Z4266⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4890 u48 48) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1174,Z6311,Z1174,Z1174⟩,⟨Z2219,Z7036,Z2219,Z2219⟩,⟨(R u63 Z3235 63),(R (R Z7846 u44 44) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5189 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1404,(R Z6559 u116 116),Z1404,Z1404⟩,⟨(R u113 Z2538 113),(R Z7309 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3500⟩,⟨⟨Z695,(R (R Z5484 u48 48) u112 112),Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6729 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2806,(R Z7529 u88 88),Z2806,Z2806⟩,Z3832⟩,⟨⟨Z969,(R (R Z6003 u68 68) u104 104),Z969,Z969⟩,⟨(R Z2025 u104 104),(R (R Z6851 u44 44) u68 68),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3045 127),(R Z7669 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4500 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z4924 u76 76),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1203 u32 32),(R (R Z6376 u88 88) u104 104),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z7091 u88 88),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨Z492,(R (R Z5243 u48 48) u112 112),Z492,Z492⟩,⟨Z1478,Z6608,Z1478,Z1478⟩,⟨(R u49 Z2597 49),(R (R Z7406 u44 44) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3578⟩,⟨⟨Z723,(R (R Z5648 u48 48) u112 112),Z723,Z723⟩,⟨(R Z1815 u100 100),(R (R Z6772 u68 68) u104 104),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2872,(R (R Z7560 u44 44) u88 88),Z2872,Z2872⟩,Z3880⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z6043,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2113,(R (R Z6882 u68 68) u116 116),Z2113,Z2113⟩,⟨Z3100,(R (R Z7715 u104 104) u116 116),Z3100,Z3100⟩,(R (R Z4720 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4735 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1023,Z6068,Z1023,Z1023⟩,⟨Z2125,(R Z6894 u104 104),Z2125,Z2125⟩,⟨Z3116,Z7729,Z3116,Z3116⟩⟩,⟨⟨(R u102 Z283 102),(R Z4937 u76 76),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u26 Z1238 26),(R (R Z6392 u88 88) u116 116),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2342,Z7096,Z2342,Z2342⟩,(R u127 Z3291 127)⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5255,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1483,(R Z6619 u116 116),Z1483,Z1483⟩,⟨(R u113 Z2634 113),(R Z7416 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3595⟩,⟨⟨(R u15 Z732 15),(R (R Z5698 u48 48) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1824 36),(R Z6782 u68 68),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2880,(R (R Z7565 u88 88) u116 116),Z2880,Z2880⟩,Z3978⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4769,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1080,Z6127,Z1080,Z1080⟩,⟨Z2156,(R (R Z6952 u88 88) u104 104),Z2156,Z2156⟩,⟨Z3177,(R Z7767 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z5051 u48 48) u76 76) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 (R u18 Z1299 18) 26),Z6452,(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨(R u102 Z2383 102),(R Z7125 u116 116),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3392⟩,⟨⟨(R Z588 u44 44),(R (R Z5323 u48 48) u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u96 Z1528 96),Z6659,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u113 Z2731 113),(R Z7491 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3683⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z5851,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u102 Z1901 102),(R Z6807 u68 68),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2953 113),Z7595,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4174 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4811,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1124 u82 82) u88 88),Z6164,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2180,Z6999,Z2180,Z2180⟩,⟨Z3218,(R Z7822 u104 104),Z3218,Z3218⟩⟩,⟨⟨Z375,Z5100,Z375,Z375⟩,⟨Z1375,Z6535,Z1375,Z1375⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z7154 u104 104),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3460⟩,⟨⟨(R u79 Z659 79),(R (R Z5412 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R Z6707 u116 116),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u102 Z2787 102),(R (R Z7517 u44 44) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3771⟩,⟨⟨Z948,(R Z5968 u68 68),Z948,Z948⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z6834 u44 44) u68 68),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z3008,(R Z7630 u116 116),Z3008,Z3008⟩,Z4302⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4899 u48 48) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1181 u95 95),(R Z6339 u116 116),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2230,Z7072,Z2230,Z2230⟩,(R u63 Z3247 63)⟩,⟨⟨(R u65 Z441 65),Z5202,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1425 96),Z6572,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u49 Z2544 49),(R Z7350 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3539⟩,⟨⟨Z705,(R (R Z5504 u48 48) u112 112),Z705,Z705⟩,⟨(R u102 Z1757 102),(R Z6737 u68 68),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u127 Z2837 127),(R (R (R Z7547 u44 44) u88 88) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3859⟩,⟨⟨(R u18 Z974 18),(R (R Z6012 u44 44) u68 68),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u36 Z2037 36),(R (R Z6863 u68 68) u104 104),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z3057 127),(R Z7680 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4636 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4747 u48 48) u76 76) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1051,Z6079,Z1051,Z1051⟩,⟨Z2134,(R Z6918 u88 88),Z2134,Z2134⟩,⟨(R u63 Z3127 63),(R Z7736 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4950 u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1280,Z6408,Z1280,Z1280⟩,⟨Z2347,(R Z7102 u44 44),Z2347,Z2347⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R u15 Z518 15),Z5295,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1497 u95 95),(R (R Z6635 u44 44) u104 104),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u36 Z2655 36),(R Z7450 u116 116),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3632⟩,⟨⟨(R u15 Z739 15),(R (R Z5819 u48 48) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u36 Z1831 36),(R (R Z6790 u68 68) u116 116),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2907 u88 88) u116 116),Z7577,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4781,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1086,Z6136,Z1086,Z1086⟩,⟨Z2166,(R Z6957 u88 88),Z2166,Z2166⟩,⟨Z3197,(R Z7780 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z343 79),Z5057,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 (R u18 Z1303 18) 26),Z6460,(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨(R Z2397 u112 112),(R Z7130 u104 104),(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3399⟩,⟨⟨Z618,(R (R Z5348 u48 48) u112 112),Z618,Z618⟩,⟨Z1535,Z6667,Z1535,Z1535⟩,⟨(R u113 Z2739 113),(R (R Z7498 u88 88) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3703⟩,⟨⟨(R u15 Z763 15),(R (R Z5859 u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1923,(R Z6814 u68 68),Z1923,Z1923⟩,⟨Z2965,(R Z7609 u116 116),Z2965,Z2965⟩,Z4190⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z4845 u48 48) u112 112),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z1130,Z6252,Z1130,Z1130⟩,⟨Z2184,(R Z7020 u104 104),Z2184,Z2184⟩,⟨Z3223,(R (R Z7826 u44 44) u104 104),Z3223,Z3223⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z5168 u48 48) u112 112),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R Z1390 u95 95),(R Z6543 u104 104),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2529 113),(R Z7163 u44 44),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3488⟩,⟨⟨Z679,Z5416,Z679,Z679⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R (R Z6717 u68 68) u88 88),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u102 Z2793 102),(R Z7521 u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3814⟩,⟨⟨Z952,(R Z5988 u68 68),Z952,Z952⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z6839 u68 68),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R Z3015 u90 90),Z7642,(R Z3015 u90 90),(R Z3015 u90 90)⟩,(R (R Z4356 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4903,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1188,(R Z6352 u88 88),Z1188,Z1188⟩,⟨Z2238,(R Z7082 u88 88),Z2238,Z2238⟩,(R u127 Z3251 127)⟩,⟨⟨Z455,Z5206,Z455,Z455⟩,⟨(R (R Z1444 u76 76) u90 90),Z6588,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z7380 u104 104) u116 116),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3563⟩,⟨⟨Z715,Z5508,Z715,Z715⟩,⟨Z1782,(R (R Z6743 u44 44) u68 68),Z1782,Z1782⟩,⟨(R u127 Z2847 127),(R (R Z7551 u88 88) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3866⟩,⟨⟨(R u18 Z982 18),(R (R Z6020 u68 68) u116 116),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨Z2095,(R (R Z6867 u68 68) u104 104),Z2095,Z2095⟩,⟨Z3068,(R Z7690 u104 104),Z3068,Z3068⟩,(R (R Z4680 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4751,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1070,(R Z6091 u116 116),Z1070,Z1070⟩,⟨Z2142,Z6935,Z2142,Z2142⟩,⟨(R u127 Z3152 127),(R (R Z7749 u44 44) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z300,(R (R (R Z4987 u48 48) u76 76) u112 112),Z300,Z300⟩,⟨(R Z1286 u90 90),(R Z6423 u104 104),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2358,Z7107,Z2358,Z2358⟩,Z3321⟩,⟨⟨(R u79 Z551 79),(R (R Z5303 u48 48) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1506 26),(R (R Z6643 u104 104) u116 116),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u36 Z2666 36),(R (R Z7471 u104 104) u116 116),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3641⟩,⟨⟨(R u79 Z744 79),(R (R Z5833 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1871,(R (R Z6795 u68 68) u88 88),Z1871,Z1871⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z7584,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,(R (R (R Z4106 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4786,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u18 Z1093 18),(R Z6144 u104 104),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2172,Z6969,Z2172,Z2172⟩,⟨Z3203,(R Z7794 u116 116),Z3203,Z3203⟩⟩,⟨⟨Z353,Z5070,Z353,Z353⟩,⟨(R u26 (R u18 Z1308 18) 26),Z6495,(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7136,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3436⟩,⟨⟨Z643,(R (R Z5393 u48 48) u112 112),Z643,Z643⟩,⟨(R u96 Z1542 96),(R Z6684 u44 44),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2753,(R Z7502 u88 88),Z2753,Z2753⟩,Z3742⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5869 u48 48) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1958 102),(R Z6819 u68 68),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u26 Z2984 26),(R (R Z7615 u104 104) u116 116),(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z4242⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4886,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1167,Z6280,Z1167,Z1167⟩,⟨(R Z2214 u44 44),(R Z7030 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3227,(R Z7832 u104 104),Z3227,Z3227⟩⟩,⟨⟨Z406,(R (R Z5183 u48 48) u112 112),Z406,Z406⟩,⟨(R u26 Z1396 26),(R Z6551 u44 44),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u113 Z2534 113),(R Z7170 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3495⟩,⟨⟨Z691,(R (R Z5450 u48 48) u112 112),Z691,Z691⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6726 u44 44) u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u102 Z2798 102),(R (R Z7526 u44 44) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3828⟩,⟨⟨Z965,(R Z5996 u68 68),Z965,Z965⟩,⟨Z2016,(R Z6846 u68 68),Z2016,Z2016⟩,⟨(R u63 Z3024 63),(R Z7653 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4458⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4918 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1195,(R Z6368 u88 88),Z1195,Z1195⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z7086 u88 88),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u26 Z473 26),Z5219,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1469,Z6600,Z1469,Z1469⟩,⟨(R u113 Z2572 113),(R Z7398 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3572⟩,⟨⟨Z720,(R (R Z5639 u48 48) u112 112),Z720,Z720⟩,⟨(R Z1812 u100 100),(R (R Z6765 u68 68) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2855,(R (R Z7557 u44 44) u88 88),Z2855,Z2855⟩,Z3875⟩,⟨⟨(R u18 Z986 18),(R Z6028 u68 68),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2109,(R (R Z6877 u44 44) u68 68),Z2109,Z2109⟩,⟨(R Z3094 u44 44),(R Z7702 u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R (R Z4710 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4761,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1075,(R Z6116 u88 88),Z1075,Z1075⟩,⟨Z2146,(R Z6946 u88 88),Z2146,Z2146⟩,⟨(R u127 Z3163 127),(R Z7754 u44 44),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z5032 u48 48) u76 76) u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u26 Z1295 26),(R Z6439 u116 116),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u102 Z2379 102),Z7117,(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3372⟩,⟨⟨(R Z562 u76 76),Z5310,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u26 Z1517 26),(R Z6651 u104 104),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2706 49),(R Z7486 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3666⟩,⟨⟨(R u79 Z750 79),(R (R Z5847 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1896 u38 38),(R (R Z6802 u68 68) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2940 113),Z7588,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4797,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1111,Z6156,Z1111,Z1111⟩,⟨Z2176,Z6990,Z2176,Z2176⟩,⟨Z3212,(R Z7802 u104 104),Z3212,Z3212⟩⟩,⟨⟨Z366,(R (R Z5084 u48 48) u112 112),Z366,Z366⟩,⟨Z1366,(R Z6523 u116 116),Z1366,Z1366⟩,⟨(R u49 Z2509 49),(R Z7145 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3452⟩,⟨⟨(R u79 Z648 79),(R (R Z5404 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6695,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2777 u38 38),(R Z7510 u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3756⟩,⟨⟨(R u18 (R Z887 u17 17) 18),(R Z5955 u68 68),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨(R u102 Z1968 102),(R (R Z6826 u68 68) u116 116),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2997,(R (R Z7624 u44 44) u116 116),Z2997,Z2997⟩,Z4290⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4891,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1176 u88 88) u95 95),Z6312,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2223,Z7057,Z2223,Z2223⟩,⟨(R u63 Z3237 63),(R (R Z7847 u44 44) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z426 1),Z5190,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1408 26),(R Z6560 u116 116),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2540 113),(R (R Z7313 u88 88) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3517⟩,⟨⟨Z696,(R (R Z5490 u48 48) u112 112),Z696,Z696⟩,⟨Z1712,(R Z6730 u68 68),Z1712,Z1712⟩,⟨(R u63 Z2814 63),(R Z7530 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3847⟩,⟨⟨Z970,(R (R Z6004 u68 68) u104 104),Z970,Z970⟩,⟨(R Z2027 u104 104),(R Z6852 u68 68),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3049 127),(R (R Z7670 u104 104) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4502⟩⟩,⟨⟨⟨(R Z273 u38 38),(R (R (R Z4933 u48 48) u76 76) u112 112),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1204 u32 32),(R Z6380 u88 88),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R Z7092 u88 88) u116 116),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,Z3264⟩,⟨⟨Z503,Z5244,Z503,Z503⟩,⟨Z1479,(R Z6611 u44 44),Z1479,Z1479⟩,⟨(R u49 Z2598 49),(R (R Z7408 u88 88) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3579⟩,⟨⟨(R u15 Z726 15),(R (R Z5649 u48 48) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1817,(R (R Z6774 u44 44) u68 68),Z1817,Z1817⟩,⟨Z2874,(R (R Z7561 u88 88) u116 116),Z2874,Z2874⟩,Z3881⟩,⟨⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R Z6048 u88 88),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2115,(R Z6883 u68 68),Z2115,Z2115⟩,⟨Z3101,(R Z7716 u104 104),Z3101,Z3101⟩,Z4722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4738 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1025,Z6071,Z1025,Z1025⟩,⟨Z2130,(R Z6896 u44 44),Z2130,Z2130⟩,⟨(R Z3118 u116 116),(R Z7730 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4945 u76 76),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1273,(R Z6395 u88 88),Z1273,Z1273⟩,⟨Z2343,Z7097,Z2343,Z2343⟩,(R u127 Z3292 127)⟩,⟨⟨(R Z510 u90 90),Z5257,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1494 u95 95),(R Z6620 u116 116),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2635 113),Z7440,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3596⟩,⟨⟨(R u15 Z734 15),(R (R Z5702 u48 48) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1825 36),(R Z6783 u68 68),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2881,(R Z7566 u88 88),Z2881,Z2881⟩,Z4002⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4771,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z1081 18),Z6128,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2163,(R (R Z6954 u44 44) u88 88),Z2163,Z2163⟩,⟨Z3194,Z7768,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1300 26),Z6455,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2384,Z7126,Z2384,Z2384⟩,Z3394⟩,⟨⟨(R Z589 u44 44),Z5324,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u96 Z1529 96),Z6660,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2732 113),(R (R Z7494 u88 88) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3686⟩,⟨⟨Z758,(R (R Z5853 u48 48) u112 112),Z758,Z758⟩,⟨(R u102 Z1905 102),(R Z6808 u68 68),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2956 113),Z7596,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4175 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4812,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1125 u82 82) u88 88),Z6168,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2181,(R (R Z7017 u44 44) u104 104),Z2181,Z2181⟩,⟨Z3220,(R (R Z7823 u44 44) u104 104),Z3220,Z3220⟩⟩,⟨⟨Z377,(R (R Z5123 u48 48) u112 112),Z377,Z377⟩,⟨Z1382,Z6536,Z1382,Z1382⟩,⟨(R u113 Z2525 113),(R (R Z7155 u104 104) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3462⟩,⟨⟨(R u79 Z660 79),(R (R Z5413 u48 48) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R Z6708 u116 116),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u102 Z2789 102),(R Z7518 u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3794⟩,⟨⟨Z949,(R Z5972 u68 68),Z949,Z949⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z6836 u68 68) u116 116),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z3012,(R Z7631 u116 116),Z3012,Z3012⟩,Z4306⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4900 u48 48) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1183,(R Z6340 u116 116),Z1183,Z1183⟩,⟨Z2235,(R Z7077 u44 44),Z2235,Z2235⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z446 65),Z5203,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 Z1427 96),(R Z6575 u104 104),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z7351,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3545⟩,⟨⟨Z708,(R (R Z5505 u48 48) u112 112),Z708,Z708⟩,⟨(R Z1762 u100 100),(R Z6738 u68 68),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u127 Z2840 127),(R (R Z7548 u88 88) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3860⟩,⟨⟨Z977,(R Z6015 u68 68),Z977,Z977⟩,⟨Z2040,(R (R (R Z6864 u44 44) u68 68) u104 104),Z2040,Z2040⟩,⟨(R u127 Z3061 127),(R Z7682 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4658 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4748 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1052,(R Z6083 u44 44),Z1052,Z1052⟩,⟨Z2135,Z6930,Z2135,Z2135⟩,⟨(R u63 Z3128 63),(R Z7738 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4951 u76 76),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1282 u90 90),Z6411,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2348,(R Z7104 u116 116),Z2348,Z2348⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨(R u15 Z519 15),Z5296,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1499 u95 95),(R (R Z6636 u44 44) u104 104),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u36 Z2661 36),(R Z7458 u116 116),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3635⟩,⟨⟨(R u15 Z741 15),(R (R Z5824 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1834 36),(R Z6791 u68 68),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z7578,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,Z4042⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4782,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z1087 18),Z6139,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z2169,(R Z6958 u88 88),Z2169,Z2169⟩,⟨Z3199,(R Z7781 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z344 79),Z5058,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1304 26),(R Z6476 u44 44),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2401,(R Z7132 u44 44),Z2401,Z2401⟩,Z3432⟩,⟨⟨(R u15 Z621 15),Z5351,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1536,(R Z6676 u44 44),Z1536,Z1536⟩,⟨(R u113 Z2744 113),(R Z7499 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3716⟩,⟨⟨(R u79 Z786 79),(R (R Z5863 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1955 102),(R (R Z6815 u68 68) u116 116),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2977,(R Z7612 u104 104),Z2977,Z2977⟩,Z4202⟩⟩,⟨⟨⟨Z158,Z4848,Z158,Z158⟩,⟨Z1153,Z6256,Z1153,Z1153⟩,⟨Z2185,(R Z7021 u104 104),Z2185,Z2185⟩,⟨Z3224,(R Z7829 u104 104),Z3224,Z3224⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z5174 u48 48) u112 112),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1392 u95 95),(R Z6544 u104 104),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2530 113),(R (R Z7164 u44 44) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3489⟩,⟨⟨Z688,Z5417,Z688,Z688⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6718 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2794,(R Z7522 u88 88),Z2794,Z2794⟩,Z3817⟩,⟨⟨Z960,(R Z5991 u68 68),Z960,Z960⟩,⟨Z2001,(R (R Z6841 u68 68) u104 104),Z2001,Z2001⟩,⟨(R Z3016 u90 90),Z7643,(R Z3016 u90 90),(R Z3016 u90 90)⟩,Z4450⟩⟩,⟨⟨⟨Z244,(R Z4904 u76 76),Z244,Z244⟩,⟨Z1189,(R Z6359 u88 88),Z1189,Z1189⟩,⟨Z2240,(R Z7083 u88 88),Z2240,Z2240⟩,(R u127 Z3253 127)⟩,⟨⟨Z459,Z5207,Z459,Z459⟩,⟨Z1447,(R Z6591 u116 116),Z1447,Z1447⟩,⟨(R u49 Z2549 49),(R Z7382 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3564⟩,⟨⟨Z716,(R (R Z5594 u48 48) u112 112),Z716,Z716⟩,⟨Z1783,(R (R Z6745 u68 68) u116 116),Z1783,Z1783⟩,⟨(R u127 Z2849 127),(R (R Z7552 u44 44) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3868⟩,⟨⟨(R u18 Z983 18),(R Z6023 u68 68),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z2104,(R (R Z6868 u68 68) u104 104),Z2104,Z2104⟩,⟨Z3071,(R Z7694 u116 116),Z3071,Z3071⟩,(R (R Z4694 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4752,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1071,(R Z6092 u116 116),Z1071,Z1071⟩,⟨Z2143,(R Z6939 u104 104),Z2143,Z2143⟩,⟨(R u127 Z3153 127),(R (R Z7751 u104 104) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4988 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 (R u18 Z1290 18) 26),(R Z6431 u44 44),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2367,(R Z7111 u104 104),Z2367,Z2367⟩,Z3323⟩,⟨⟨(R u79 Z555 79),(R (R Z5307 u48 48) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1507 26),(R (R Z6644 u104 104) u116 116),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u36 Z2667 36),(R Z7472 u104 104),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3658⟩,⟨⟨(R u79 Z746 79),(R (R Z5834 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1892 u38 38),(R (R Z6796 u68 68) u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2912,(R Z7585 u116 116),Z2912,Z2912⟩,(R (R (R Z4108 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4791,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u18 Z1094 18),Z6147,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2173,(R Z6985 u104 104),Z2173,Z2173⟩,⟨Z3208,(R Z7795 u116 116),Z3208,Z3208⟩⟩,⟨⟨Z356,Z5071,Z356,Z356⟩,⟨(R u26 Z1311 26),Z6500,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7138 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3437⟩,⟨⟨(R u79 Z645 79),(R (R Z5399 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1546,(R Z6688 u44 44),Z1546,Z1546⟩,⟨Z2768,(R (R Z7505 u88 88) u104 104),Z2768,Z2768⟩,Z3745⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5870 u48 48) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1959 102),(R (R Z6822 u68 68) u104 104),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2986,(R Z7616 u104 104),Z2986,Z2986⟩,Z4243⟩⟩,⟨⟨⟨Z162,Z4887,Z162,Z162⟩,⟨Z1168,Z6292,Z1168,Z1168⟩,⟨Z2217,(R Z7034 u116 116),Z2217,Z2217⟩,⟨Z3228,(R Z7836 u44 44),Z3228,Z3228⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z5187 u48 48) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u26 Z1397 26),(R Z6552 u44 44),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2536 113),(R Z7171 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3496⟩,⟨⟨Z692,Z5452,Z692,Z692⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6727 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u102 Z2799 102),(R Z7527 u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3830⟩,⟨⟨Z966,(R Z5999 u68 68),Z966,Z966⟩,⟨Z2022,(R Z6847 u68 68),Z2022,Z2022⟩,⟨(R u63 Z3025 63),(R Z7657 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4466⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4921 u76 76),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1198,(R Z6372 u88 88),Z1198,Z1198⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R Z7088 u88 88) u104 104),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u26 Z475 26),Z5220,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1470,(R Z6603 u104 104),Z1470,Z1470⟩,⟨(R u113 Z2573 113),(R Z7400 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3574⟩,⟨⟨Z721,(R (R Z5643 u48 48) u112 112),Z721,Z721⟩,⟨(R Z1813 u100 100),(R Z6767 u68 68),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2859,(R (R (R Z7558 u44 44) u88 88) u116 116),Z2859,Z2859⟩,Z3878⟩,⟨⟨Z989,Z6031,Z989,Z989⟩,⟨Z2110,(R (R Z6878 u68 68) u116 116),Z2110,Z2110⟩,⟨(R Z3096 u44 44),(R Z7709 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R (R Z4714 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4764 u48 48) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,Z6120,Z1076,Z1076⟩,⟨Z2153,(R Z6947 u88 88),Z2153,Z2153⟩,⟨(R u127 Z3164 127),(R (R Z7760 u44 44) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5038 u48 48) u76 76) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R Z6440 u116 116),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2380,Z7118,Z2380,Z2380⟩,Z3375⟩,⟨⟨Z579,Z5311,Z579,Z579⟩,⟨(R u26 Z1518 26),(R Z6652 u104 104),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2707 49),Z7488,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3670⟩,⟨⟨(R u79 Z751 79),(R (R Z5848 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1897,(R (R (R Z6803 u68 68) u88 88) u116 116),Z1897,Z1897⟩,⟨(R u113 Z2943 113),(R Z7590 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4132⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4798,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1112,(R Z6159 u116 116),Z1112,Z1112⟩,⟨Z2177,Z6991,Z2177,Z2177⟩,⟨Z3214,(R (R Z7818 u44 44) u104 104),Z3214,Z3214⟩⟩,⟨⟨Z369,Z5085,Z369,Z369⟩,⟨Z1369,(R Z6524 u116 116),Z1369,Z1369⟩,⟨(R u49 Z2510 49),(R Z7149 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3454⟩,⟨⟨(R u79 Z656 79),Z5405,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6696,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2778 u38 38),(R Z7511 u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3763⟩,⟨⟨Z917,(R Z5956 u68 68),Z917,Z917⟩,⟨(R u102 Z1969 102),(R Z6829 u68 68),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z3002,(R Z7625 u44 44),Z3002,Z3002⟩,(R (R Z4298 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4894 u48 48) u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z6323 u104 104),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2224,(R Z7068 u88 88),Z2224,Z2224⟩,⟨(R u63 Z3239 63),(R Z7849 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z434 65),Z5191,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1409 26),Z6563,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2541,(R (R Z7317 u88 88) u116 116),Z2541,Z2541⟩,Z3519⟩,⟨⟨Z697,(R (R Z5495 u48 48) u112 112),Z697,Z697⟩,⟨(R Z1737 u38 38),(R (R Z6734 u68 68) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u63 Z2815 63),(R (R Z7532 u88 88) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3848⟩,⟨⟨(R u18 Z971 18),(R Z6007 u68 68),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R Z2028 u104 104),(R (R Z6853 u68 68) u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3050 127),(R Z7671 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4506⟩⟩,⟨⟨⟨Z275,(R Z4934 u76 76),Z275,Z275⟩,⟨Z1205,(R (R Z6384 u44 44) u88 88),Z1205,Z1205⟩,⟨Z2300,(R Z7093 u88 88),Z2300,Z2300⟩,(R u63 Z3265 63)⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5245,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1480,(R Z6612 u44 44),Z1480,Z1480⟩,⟨(R u49 Z2610 49),(R Z7409 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3589⟩,⟨⟨(R u15 Z727 15),Z5650,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1819 36),(R (R Z6776 u68 68) u116 116),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2875,(R Z7562 u88 88),Z2875,Z2875⟩,Z3882⟩,⟨⟨(R (R (R Z1020 u68 68) u82 82) u116 116),Z6059,(R (R (R Z1020 u68 68) u82 82) u116 116),(R (R (R Z1020 u68 68) u82 82) u116 116)⟩,⟨Z2116,(R Z6887 u88 88),Z2116,Z2116⟩,⟨Z3109,(R Z7717 u104 104),Z3109,Z3109⟩,Z4726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z4739 u76 76),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z1046 u17 17),(R Z6075 u104 104),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2131,Z6899,Z2131,Z2131⟩,⟨(R Z3119 u116 116),Z7732,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u102 Z288 102),(R (R (R Z4948 u48 48) u76 76) u112 112),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1274,(R Z6396 u88 88),Z1274,Z1274⟩,⟨Z2344,Z7098,Z2344,Z2344⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5288 u48 48) u112 112),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1495 u95 95),Z6628,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2636 113),Z7444,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3613⟩,⟨⟨(R u15 Z735 15),(R (R Z5703 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1828 36),(R Z6784 u68 68),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2884,Z7567,Z2884,Z2884⟩,(R (R Z4034 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4776,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u18 Z1082 18),Z6132,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2164,(R Z6955 u88 88),Z2164,Z2164⟩,⟨Z3195,(R (R Z7777 u44 44) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1301 26),Z6456,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u102 Z2391 102),Z7127,(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3395⟩,⟨⟨(R Z590 u44 44),Z5325,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u96 Z1530 96),(R Z6663 u116 116),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2733 113),(R (R Z7496 u44 44) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3697⟩,⟨⟨(R u15 Z759 15),(R (R Z5857 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1906 102),(R Z6809 u68 68),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2958 113),(R Z7602 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4176 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4834 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1128 u82 82) u88 88),Z6244,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2182,(R Z7018 u104 104),Z2182,Z2182⟩,⟨Z3221,(R (R (R Z7824 u44 44) u104 104) u116 116),Z3221,Z3221⟩⟩,⟨⟨Z378,(R (R Z5134 u48 48) u112 112),Z378,Z378⟩,⟨(R Z1388 u95 95),Z6539,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2526 113),(R Z7156 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3463⟩,⟨⟨Z669,(R (R Z5414 u48 48) u112 112),Z669,Z669⟩,⟨(R u96 (R Z1655 u95 95) 96),Z6712,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u102 Z2791 102),(R (R Z7519 u88 88) u116 116),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3810⟩,⟨⟨Z950,(R Z5980 u68 68),Z950,Z950⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6837 u68 68),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R Z3013 u90 90),Z7632,(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z4310⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4901,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1185,Z6344,Z1185,Z1185⟩,⟨Z2236,Z7080,Z2236,Z2236⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z5204 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1429,(R Z6583 u44 44),Z1429,Z1429⟩,⟨(R u49 Z2546 49),(R Z7355 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3546⟩,⟨⟨Z709,Z5506,Z709,Z709⟩,⟨Z1765,(R Z6739 u68 68),Z1765,Z1765⟩,⟨(R u127 Z2841 127),(R (R (R Z7549 u88 88) u104 104) u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3861⟩,⟨⟨Z980,(R Z6016 u68 68),Z980,Z980⟩,⟨(R u36 Z2049 36),(R (R Z6865 u68 68) u104 104),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z3062 127),(R Z7685 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4660 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4749 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1053,Z6087,Z1053,Z1053⟩,⟨Z2136,(R Z6932 u88 88),Z2136,Z2136⟩,⟨(R u63 Z3140 63),Z7739,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u102 Z293 102),(R (R (R Z4962 u48 48) u76 76) u112 112),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1283 u90 90),Z6412,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2354,Z7105,Z2354,Z2354⟩,Z3317⟩,⟨⟨(R u15 Z531 15),Z5297,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1500,(R Z6639 u104 104),Z1500,Z1500⟩,⟨(R u36 Z2664 36),Z7459,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3637⟩,⟨⟨(R u79 Z742 79),(R (R Z5828 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1837 36),(R (R Z6793 u68 68) u88 88),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7581 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,(R Z4058 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4783,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u18 Z1088 18),Z6140,(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨Z2170,(R Z6964 u104 104),Z2170,Z2170⟩,⟨Z3200,(R (R Z7788 u44 44) u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z346 79),Z5066,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 (R u18 Z1305 18) 26),(R Z6483 u116 116),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7134 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3433⟩,⟨⟨(R u15 Z622 15),(R (R Z5359 u48 48) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u96 Z1540 96),(R (R Z6679 u44 44) u116 116),(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R u113 Z2745 113),(R Z7500 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3719⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R (R Z5864 u48 48) u112 112),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u102 Z1956 102),(R Z6816 u68 68),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u26 Z2978 26),(R (R Z7613 u44 44) u104 104),(R u26 Z2978 26),(R u26 Z2978 26)⟩,(R (R Z4238 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4879 u48 48) u112 112),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1154,Z6264,Z1154,Z1154⟩,⟨Z2186,(R (R Z7028 u44 44) u116 116),Z2186,Z2186⟩,⟨Z3225,(R (R Z7830 u104 104) u116 116),Z3225,Z3225⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z5175,(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨(R Z1393 u95 95),Z6547,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2531 113),(R Z7165 u44 44),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3491⟩,⟨⟨Z689,(R (R Z5439 u48 48) u112 112),Z689,Z689⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6720 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u102 Z2795 102),(R (R Z7524 u88 88) u104 104),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3823⟩,⟨⟨Z961,(R Z5992 u68 68),Z961,Z961⟩,⟨Z2002,(R (R Z6843 u44 44) u68 68),Z2002,Z2002⟩,⟨(R Z3017 u90 90),(R Z7645 u104 104),(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R (R Z4454 u48 48) u112 112)⟩⟩,⟨⟨⟨Z247,(R Z4905 u76 76),Z247,Z247⟩,⟨Z1192,(R Z6360 u88 88),Z1192,Z1192⟩,⟨Z2241,(R Z7084 u88 88),Z2241,Z2241⟩,(R u127 Z3254 127)⟩,⟨⟨(R u26 Z471 26),Z5209,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1467,(R Z6592 u116 116),Z1467,Z1467⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z7389 u44 44) u116 116),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3566⟩,⟨⟨Z718,(R (R Z5628 u48 48) u112 112),Z718,Z718⟩,⟨Z1808,(R Z6746 u68 68),Z1808,Z1808⟩,⟨(R u127 Z2850 127),(R Z7553 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3873⟩,⟨⟨(R u18 Z984 18),(R Z6024 u68 68),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2105,(R (R Z6869 u44 44) u68 68),Z2105,Z2105⟩,⟨Z3086,Z7696,Z3086,Z3086⟩,(R (R Z4696 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4753,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1072,Z6100,Z1072,Z1072⟩,⟨Z2144,Z6942,Z2144,Z2144⟩,⟨(R u127 Z3154 127),(R Z7752 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4989 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1291 26),(R Z6432 u44 44),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z7115 u116 116),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,Z3324⟩,⟨⟨(R u79 Z556 79),(R (R Z5308 u48 48) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1508,(R Z6647 u104 104),Z1508,Z1508⟩,⟨Z2669,(R Z7473 u104 104),Z2669,Z2669⟩,Z3661⟩,⟨⟨(R u79 Z747 79),(R (R Z5839 u48 48) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1893 u38 38),(R (R (R Z6799 u68 68) u88 88) u104 104),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2920 49),Z7586,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4110 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z4795 u48 48) u112 112),Z88,Z88⟩,⟨(R u18 Z1095 18),Z6148,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2174,Z6988,Z2174,Z2174⟩,⟨Z3209,(R (R Z7798 u44 44) u104 104),Z3209,Z3209⟩⟩,⟨⟨Z359,Z5072,Z359,Z359⟩,⟨Z1362,(R Z6516 u44 44),Z1362,Z1362⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7142 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3445⟩,⟨⟨(R u79 Z646 79),Z5401,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1551 u90 90),(R Z6691 u116 116),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R Z2774 u38 38),(R (R Z7507 u44 44) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3746⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5871 u48 48) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1960 102),(R (R Z6824 u44 44) u68 68),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2992,(R Z7617 u104 104),Z2992,Z2992⟩,Z4262⟩⟩,⟨⟨⟨Z194,Z4888,Z194,Z194⟩,⟨Z1171,(R Z6296 u88 88),Z1171,Z1171⟩,⟨Z2218,(R Z7035 u116 116),Z2218,Z2218⟩,⟨Z3229,(R Z7845 u44 44),Z3229,Z3229⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5188 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1398 26),Z6556,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2537 113),Z7172,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3498⟩,⟨⟨Z694,Z5453,Z694,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6728 u68 68) u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2801,(R (R Z7528 u88 88) u116 116),Z2801,Z2801⟩,Z3831⟩,⟨⟨Z967,(R Z6000 u68 68),Z967,Z967⟩,⟨(R Z2024 u104 104),(R (R Z6849 u68 68) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3037 63),(R (R Z7668 u44 44) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4498 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z271 u38 38),(R Z4922 u76 76),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1201,(R (R Z6375 u88 88) u104 104),Z1201,Z1201⟩,⟨(R (R Z2291 u76 76) u112 112),(R (R Z7090 u44 44) u88 88),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u26 Z478 26),Z5221,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1471,Z6607,Z1471,Z1471⟩,⟨(R u113 Z2575 113),(R (R Z7404 u88 88) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3575⟩,⟨⟨Z722,(R (R Z5647 u48 48) u112 112),Z722,Z722⟩,⟨(R Z1814 u100 100),(R Z6768 u68 68),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2871,(R (R Z7559 u44 44) u88 88),Z2871,Z2871⟩,Z3879⟩,⟨⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z6040,(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2112,(R (R Z6881 u68 68) u116 116),Z2112,Z2112⟩,⟨(R Z3097 u44 44),(R (R Z7713 u44 44) u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R (R Z4718 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4767,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u18 Z1077 18),Z6123,(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z2154,(R Z6948 u88 88),Z2154,Z2154⟩,⟨(R u127 Z3166 127),(R Z7762 u44 44),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 (R u18 Z1297 18) 26),Z6447,(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2381,(R Z7121 u104 104),Z2381,Z2381⟩,Z3378⟩,⟨⟨Z586,Z5312,Z586,Z586⟩,⟨(R u26 Z1519 26),(R Z6655 u44 44),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2719 49),(R Z7489 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3680⟩,⟨⟨(R u79 Z753 79),(R (R Z5849 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1899 102),(R (R Z6804 u68 68) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2946 113),(R Z7592 u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4809 u48 48) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1122,(R Z6160 u116 116),Z1122,Z1122⟩,⟨Z2178,(R Z6994 u104 104),Z2178,Z2178⟩,⟨Z3215,(R Z7819 u104 104),Z3215,Z3215⟩⟩,⟨⟨Z372,(R (R Z5098 u48 48) u112 112),Z372,Z372⟩,⟨Z1370,Z6527,Z1370,Z1370⟩,⟨(R u49 Z2514 49),(R Z7152 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3456⟩,⟨⟨(R u79 Z657 79),(R (R Z5408 u48 48) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u96 Z1644 96),(R Z6703 u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2779 u38 38),(R Z7512 u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3765⟩,⟨⟨Z922,(R Z5959 u68 68),Z922,Z922⟩,⟨(R u102 Z1970 102),(R Z6830 u68 68),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z3003,(R Z7626 u44 44),Z3003,Z3003⟩,(R (R Z4299 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4895,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z6331 u44 44),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2225,Z7070,Z2225,Z2225⟩,⟨(R u63 Z3242 63),(R Z7852 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z437 65),Z5193,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1410 26),Z6564,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2542 49),Z7321,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3525⟩,⟨⟨Z702,(R (R Z5499 u48 48) u112 112),Z702,Z702⟩,⟨(R u102 Z1755 102),(R Z6735 u68 68),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u63 Z2826 63),(R (R Z7534 u44 44) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3854⟩,⟨⟨(R u18 Z972 18),(R Z6008 u68 68),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2029,(R Z6854 u68 68),Z2029,Z2029⟩,⟨(R u127 Z3051 127),(R Z7672 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4510⟩⟩,⟨⟨⟨(R u102 Z277 102),(R Z4935 u76 76),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1235,(R Z6388 u88 88),Z1235,Z1235⟩,⟨Z2326,(R Z7094 u88 88),Z2326,Z2326⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z507 u76 76),Z5246,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1481,Z6615,Z1481,Z1481⟩,⟨(R u113 Z2632 113),Z7412,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3591⟩,⟨⟨(R u15 Z730 15),(R (R Z5683 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1821 36),(R Z6778 u68 68),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2878,(R Z7563 u88 88),Z2878,Z2878⟩,Z3883⟩,⟨⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z6063,(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2121,Z6888,Z2121,Z2121⟩,⟨Z3110,(R (R Z7724 u44 44) u116 116),Z3110,Z3110⟩,(R Z4733 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23542 ok23542)
