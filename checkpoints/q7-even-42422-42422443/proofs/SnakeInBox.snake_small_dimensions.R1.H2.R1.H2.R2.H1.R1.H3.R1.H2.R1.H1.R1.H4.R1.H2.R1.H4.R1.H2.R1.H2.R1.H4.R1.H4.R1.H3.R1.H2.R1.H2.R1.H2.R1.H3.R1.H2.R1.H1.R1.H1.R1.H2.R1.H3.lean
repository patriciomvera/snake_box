import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s22308 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 116562057658446) (lf 155659) (lf 155659)) (node (lf 16443138213) (lf 860290894061338662) (lf 16443138213) (lf 16443138213)) (node (lf 140752589668568) (lf 1098968476816900132) (lf 140752589668568) (lf 140752589668568)) (lf 3326211)) (node (node (lf 10035389090458612383756) (lf 1080959579355742254) (lf 10035389090458612383756) (lf 10035389090458612383756)) (node (lf 16980091037) (lf 1098986074036666436) (lf 16980091037) (lf 16980091037)) (node (lf 1117020816129425576) (lf 882803388063301680) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3440975)) (node (node (lf 846764701413228692) (lf 9298023799943902789678) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13624713357) (lf 972858892767887372) (lf 13624713357) (lf 13624713357)) (node (lf 68727597867123) (lf 97862709542962) (lf 68727597867123) (lf 68727597867123)) (lf 1376291)) (node (node (lf 8486322024707295297670) (lf 8855446081551400173658) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 134704470204565) (lf 801722100888240148) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727732084845) (lf 1098986069003305028) (lf 68727732084845) (lf 68727732084845)) (lf 1080977171206242382))) (node (node (node (lf 11074183301) (lf 136354475212896) (lf 11074183301) (lf 11074183301)) (node (lf 12282388647) (lf 105014769713194) (lf 12282388647) (lf 12282388647)) (node (lf 1892547) (lf 9002893903664964468772) (lf 1892547) (lf 1892547)) (lf 3522845)) (node (node (lf 151738241949714) (lf 1117024660258488432) (lf 151738241949714) (lf 151738241949714)) (node (lf 11806492703664705503264) (lf 115455096930384) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1639371844329750628) (lf 107758314094640) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3318163)) (node (node (lf 1269911) (lf 8265105217603160948794) (lf 1269911) (lf 1269911)) (node (lf 1071978770998050958) (lf 801717704855011340) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104664461525) (lf 882808887232200764) (lf 139104664461525) (lf 139104664461525)) (lf 94568940011548)) (node (node (lf 6862972516324592599178) (lf 76972189941772) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 136903762043093) (lf 801722102901522452) (lf 136903762043093) (lf 136903762043093)) (node (lf 1056863) (lf 9003056051943247773766) (lf 1056863) (lf 1056863)) (lf 102265050841116))) (node (node (node (lf 10403029131) (lf 8043564128240474112028) (lf 10403029131) (lf 10403029131)) (node (lf 94905178124558541550600218) (lf 7248535600) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6778560549) (lf 1044953871812460580) (lf 6778560549) (lf 6778560549)) (lf 3408175)) (node (node (lf 12282159239) (lf 954868685662224448) (lf 12282159239) (lf 12282159239)) (node (lf 1630279) (lf 115461539463250) (lf 1630279) (lf 1630279)) (node (lf 16040911023) (lf 115454224498736) (lf 16040911023) (lf 16040911023)) (lf 3309933)) (node (node (lf 15100813469) (lf 9150666030031676768320) (lf 15100813469) (lf 15100813469)) (node (lf 102158438020455122562727954) (lf 1044912086343876620) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577650871) (lf 1098981670956695612) (lf 16577650871) (lf 16577650871)) (lf 136350717116483)) (node (node (lf 25841409253391) (lf 118760074805268) (lf 25841409253391) (lf 25841409253391)) (node (lf 1126021967331868826) (lf 891794095449096212) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2023615) (lf 115455969345616) (lf 2023615) (lf 2023615)) (lf 16107503728))) (node (node (node (lf 11611119757) (lf 8855419025868775440412) (lf 11611119757) (lf 11611119757)) (node (lf 1423205656265465884) (lf 1044957721713770556) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 16577781959) (lf 93464662769706) (lf 16577781959) (lf 16577781959)) (lf 3506497)) (node (node (lf 8043618171440365453450) (lf 1080987067414872160) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 663621) (lf 127556167467100) (lf 663621) (lf 663621)) (node (lf 1990771) (lf 134148203970608) (lf 1990771) (lf 1990771)) (lf 3449251)) (node (node (lf 160535408844834) (lf 9150593980134220103758) (lf 160535408844834) (lf 160535408844834)) (node (lf 51132995624981) (lf 7231862348601457147924) (lf 51132995624981) (lf 51132995624981)) (node (lf 17249018073) (lf 9002902928456405270596) (lf 17249018073) (lf 17249018073)) (lf 927843788759089210)) (node (node (lf 63225878470707) (lf 882795693293994020) (lf 63225878470707) (lf 63225878470707)) (node (lf 12839492372788973043740) (lf 1044916484659019796) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17249050865) (lf 127557845188700) (lf 17249050865) (lf 17249050865)) (lf 105565330604086)))) (node (node (node (node (lf 1204357) (lf 131955220676686) (lf 1204357) (lf 1204357)) (node (lf 1351829) (lf 945860936248999974) (lf 1351829) (lf 1351829)) (node (lf 876645) (lf 846766895268331556) (lf 876645) (lf 876645)) (lf 3326221)) (node (node (lf 5570207763) (lf 1135009371954053178) (lf 5570207763) (lf 5570207763)) (node (lf 516155) (lf 108858027147334) (lf 516155) (lf 516155)) (node (lf 7449976939) (lf 1098976173398310960) (lf 7449976939) (lf 7449976939)) (lf 3162451)) (node (node (lf 270363) (lf 9298113871936450363438) (lf 270363) (lf 270363)) (node (lf 1654924) (lf 738667310071709708) (lf 1654924) (lf 1654924)) (node (lf 13724936103172250681428) (lf 8560235103986494619698) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 1597612)) (node (node (lf 15637749925) (lf 9298239996915272777818) (lf 15637749925) (lf 15637749925)) (node (lf 1098997070629994644) (lf 909808493555744788) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 68726792364093) (lf 972888583474593862) (lf 68726792364093) (lf 68726792364093)) (lf 1008922877850550356))) (node (node (node (lf 11208351879) (lf 138555109113976) (lf 11208351879) (lf 11208351879)) (node (lf 1499305) (lf 108864469516336) (lf 1499305) (lf 1499305)) (node (lf 1990819) (lf 9002902910864219226148) (lf 1990819) (lf 1990819)) (lf 3195173)) (node (node (lf 117108525670547) (lf 864786797510000686) (lf 117108525670547) (lf 117108525670547)) (node (lf 614467) (lf 12818546768) (lf 614467) (lf 614467)) (node (lf 1957999) (lf 108857020432432) (lf 1957999) (lf 1957999)) (lf 3473761)) (node (node (lf 1237135) (lf 8043708263219759530048) (lf 1237135) (lf 1237135)) (node (lf 7583965263) (lf 846753701128798220) (lf 7583965263) (lf 7583965263)) (node (lf 2023543) (lf 891816085681651772) (lf 2023543) (lf 2023543)) (lf 927831143905607708)) (node (node (lf 8633913991695749628042) (lf 1098955282677751820) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1117015867454570708) (lf 7231970434992514236436) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 974943) (lf 111056849076298) (lf 974943) (lf 974943)) (lf 123155772080156))) (node (node (node (lf 11476885643) (lf 8264979100320919928860) (lf 11476885643) (lf 11476885643)) (node (lf 7010609527555859234970) (lf 105015306485810) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443547845) (lf 1044925280752042020) (lf 16443547845) (lf 16443547845)) (lf 3359031)) (node (node (lf 3959660571) (lf 1135012670757371968) (lf 3959660571) (lf 3959660571)) (node (lf 118211393151111) (lf 1098993770618060882) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129722695761) (lf 7248412720) (lf 62129722695761) (lf 62129722695761)) (lf 3457393)) (node (node (lf 303139) (lf 8265096221399022469198) (lf 303139) (lf 303139)) (node (lf 118211795902611) (lf 945832894810177548) (lf 118211795902611) (lf 118211795902611)) (node (lf 1693423836756623476) (lf 1044953873423073340) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 113261241720910)) (node (node (lf 96218744414351) (lf 1044940126843371540) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725987057755) (lf 945837291111841812) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105473) (lf 14496399440) (lf 2105473) (lf 2105473)) (lf 12886310976))) (node (node (node (lf 647183) (lf 9298239962830412316700) (lf 647183) (lf 647183)) (node (lf 12685107357) (lf 107764957970500) (lf 12685107357) (lf 12685107357)) (node (lf 66528037642343) (lf 9002893906963499352106) (lf 66528037642343) (lf 66528037642343)) (lf 3260741)) (node (node (lf 51129237020685) (lf 1135039059036438640) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663051) (lf 134153237332060) (lf 1663051) (lf 1663051)) (node (lf 7986896947) (lf 846774591849726002) (lf 7986896947) (lf 7986896947)) (lf 3219847)) (node (node (lf 1368103) (lf 9298276019115222040654) (lf 1368103) (lf 1368103)) (node (lf 64327672045637) (lf 738671708923527188) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615675) (lf 107758314192964) (lf 8389615675) (lf 8389615675)) (lf 1080966176089964602)) (node (node (lf 12550856883) (lf 945860936114782244) (lf 12550856883) (lf 12550856883)) (node (lf 778331) (lf 765702101975515172) (lf 778331) (lf 778331)) (node (lf 17249018081) (lf 1099005866923688040) (lf 17249018081) (lf 17249018081)) (lf 119859250413626)))) (node (node (node (node (lf 1335431) (lf 131955623329876) (lf 1335431) (lf 1335431)) (node (lf 16443220117) (lf 105014501408806) (lf 16443220117) (lf 16443220117)) (node (lf 106994141370981130044981282) (lf 846766897147379748) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227925)) (node (node (lf 12013707411) (lf 1135012670488936512) (lf 12013707411) (lf 12013707411)) (node (lf 1564859) (lf 1044943978019749958) (lf 1564859) (lf 1564859)) (node (lf 16040943819) (lf 103360267518000) (lf 16040943819) (lf 16040943819)) (lf 3424599)) (node (node (lf 778267) (lf 9150666020136072118318) (lf 778267) (lf 778267)) (node (lf 44535523139655) (lf 891789696731316236) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104933028083) (lf 1044932977064902706) (lf 139104933028083) (lf 139104933028083)) (lf 13087801408)) (node (node (lf 10994520702000933650442) (lf 12818571356) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 135804250415315) (lf 81370034864148) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067245757) (lf 108858899562566) (lf 139105067245757) (lf 139105067245757)) (lf 1080983768276009050))) (node (node (node (lf 13356032135) (lf 954855490448949276) (lf 13356032135) (lf 13356032135)) (node (lf 2040001) (lf 6375997488) (lf 2040001) (lf 2040001)) (node (lf 7852597349) (lf 118758262308900) (lf 7852597349) (lf 7852597349)) (lf 3326245)) (node (node (lf 14295474325) (lf 1116988376643207214) (lf 14295474325) (lf 14295474325)) (node (lf 1663171) (lf 127550328922192) (lf 1663171) (lf 1663171)) (node (lf 7449731119) (lf 1044943972181000240) (lf 7449731119) (lf 7449731119)) (lf 3162467)) (node (node (lf 1318945) (lf 8855392024062220468288) (lf 1318945) (lf 1318945)) (node (lf 7583965263) (lf 846753703007846412) (lf 7583965263) (lf 7583965263)) (node (lf 7986798647) (lf 909830484191166524) (lf 7986798647) (lf 7986798647)) (lf 1134996726765027356)) (node (node (lf 846771849111306380) (lf 105013292957716) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1794139) (lf 972880883537641492) (lf 1794139) (lf 1794139)) (node (lf 2105583) (lf 118760812544074) (lf 2105583) (lf 2105583)) (lf 1409192))) (node (node (node (lf 1946263563) (lf 8855301932278463594524) (lf 1946263563) (lf 1946263563)) (node (lf 9224227823600260169882) (lf 105015306584114) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7986798631) (lf 972886382303821862) (lf 7986798631) (lf 7986798631)) (lf 3522875)) (node (node (lf 10537361547) (lf 981901278542774356) (lf 10537361547) (lf 10537361547)) (node (lf 1035945575395639430) (lf 14497079388) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 111225898279995991998988336) (lf 115455969345584) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3228021)) (node (node (lf 1351843) (lf 8043744299713359953998) (lf 1351843) (lf 1351843)) (node (lf 133605092909203) (lf 1098997065730392076) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130793) (lf 103361341521980) (lf 16712130793) (lf 16712130793)) (lf 138550008840227)) (node (node (lf 1071961176664227982) (lf 1098983322371915796) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725718605853) (lf 81371108868116) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067521) (lf 134148203970640) (lf 8658067521) (lf 8658067521)) (lf 16644407416))) (node (node (node (lf 11745222791) (lf 116559776645204) (lf 11745222791) (lf 11745222791)) (node (lf 12953559213) (lf 118760409915460) (lf 12953559213) (lf 12953559213)) (node (lf 136905372803303) (lf 9002920928561263624234) (lf 136905372803303) (lf 136905372803303)) (lf 3342663)) (node (node (lf 85837127663781805736280076) (lf 9150404811357684154414) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12175328519691862294538) (lf 1099005860212703327) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846332147) (lf 882803389674061874) (lf 16846332147) (lf 16846332147)) (lf 3506557)) (node (node (lf 100617059377319) (lf 9298167936022699835476) (lf 100617059377319) (lf 100617059377319)) (node (lf 119311307530437) (lf 765693303735009300) (lf 119311307530437) (lf 119311307530437)) (node (lf 16980598971) (lf 972892981386952772) (lf 16980598971) (lf 16980598971)) (lf 981890282822516800)) (node (node (lf 8929061901273685835922) (lf 1044940127917113380) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827035) (lf 891802890870849572) (lf 1827035) (lf 1827035)) (node (lf 17248821441) (lf 134148204101724) (lf 17248821441) (lf 17248821441)) (lf 113262583201856)))) (node (node (node (node (lf 7158066364012550996100) (lf 123159932829786) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239992635415) (lf 891817740988891178) (lf 30239992635415) (lf 30239992635415)) (node (lf 1876163) (lf 972885282657959972) (lf 1876163) (lf 1876163)) (lf 3391773)) (node (node (lf 14161436819) (lf 1135023665605214292) (lf 14161436819) (lf 14161436819)) (node (lf 11806208975238779502624) (lf 111057050402890) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15772246187) (lf 891820483057057840) (lf 15772246187) (lf 15772246187)) (lf 3244381)) (node (node (lf 1319063) (lf 8265123229802647207990) (lf 1319063) (lf 1319063)) (node (lf 113813078204559) (lf 76971988353036) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662549) (lf 1098976173398786098) (lf 16443662549) (lf 16443662549)) (lf 15033983072)) (node (node (lf 102816082665643) (lf 105012756086796) (lf 102816082665643) (lf 102816082665643)) (node (lf 9076798002144061571222) (lf 6936777493816350752788) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153060609606975676) (lf 1098997069622706246) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 1135030262339436640))) (node (node (node (lf 5033271307) (lf 1116987276057837596) (lf 5033271307) (lf 5033271307)) (node (lf 33539064487979) (lf 12818546736) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693637) (lf 1098968476817162276) (lf 7315693637) (lf 7315693637)) (lf 3162411)) (node (node (lf 3691175955) (lf 864793394579767354) (lf 3691175955) (lf 3691175955)) (node (lf 15369674949) (lf 134148203995216) (lf 15369674949) (lf 15369674949)) (node (lf 16175194287) (lf 118760812396592) (lf 16175194287) (lf 16175194287)) (lf 3211625)) (node (node (lf 532513) (lf 9150548936441364922432) (lf 532513) (lf 532513)) (node (lf 50033618231379) (lf 891789699281633292) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130775) (lf 118759872921660) (lf 16712130775) (lf 16712130775)) (lf 95668786454574)) (node (node (lf 846771849111306380) (lf 891794096455729172) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 120410684874907) (lf 882786896194338836) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056431) (lf 1044946171472969802) (lf 2056431) (lf 2056431)) (lf 12886278208))) (node (node (node (lf 11610988683) (lf 9298113862040845713436) (lf 11610988683) (lf 11610988683)) (node (lf 68723570860061) (lf 1004418178241675324) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257863) (lf 1098969576328790054) (lf 15638257863) (lf 15638257863)) (lf 3375425)) (node (node (lf 14698111123) (lf 1135023665873649748) (lf 14698111123) (lf 14698111123)) (node (lf 7047094343) (lf 14497079404) (lf 7047094343) (lf 7047094343)) (node (lf 16175186152) (lf 14496399408) (lf 16175186152) (lf 16175186152)) (lf 3252619)) (node (node (lf 1351717) (lf 8855419053356566134862) (lf 1351717) (lf 1351717)) (node (lf 8929206034056095482002) (lf 1044912086612508684) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114409) (lf 891820483728162884) (lf 16712114409) (lf 16712114409)) (lf 981884785264377910)) (node (node (lf 7583703087) (lf 105014366699556) (lf 7583703087) (lf 7583703087)) (node (lf 68725718556701) (lf 1044953870738718740) (lf 68725718556701) (lf 68725718556701)) (node (lf 8657969249) (lf 118761349414994) (lf 8657969249) (lf 8657969249)) (lf 123156980039726))) (node (node (node (lf 401421) (lf 864786797241565230) (lf 401421) (lf 401421)) (node (lf 139101174472877) (lf 1044942878508122180) (lf 139101174472877) (lf 139101174472877)) (node (lf 136905372803241) (lf 1098971775352045610) (lf 136905372803241) (lf 136905372803241)) (lf 3244363)) (node (node (lf 88521223348365) (lf 7822284274044454305838) (lf 88521223348365) (lf 88521223348365)) (node (lf 13893197963) (lf 6936642381429482881036) (lf 13893197963) (lf 13893197963)) (node (lf 16846315731) (lf 9002902918560800620594) (lf 16846315731) (lf 16846315731)) (lf 3441023)) (node (node (lf 6715398561535624495238) (lf 9298140915524447191126) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 117112149942421) (lf 7453250299084138692628) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846250171) (lf 118760410021956) (lf 16846250171) (lf 16846250171)) (lf 1135012670153392192)) (node (node (lf 2007219) (lf 1098983323445657636) (lf 2007219) (lf 2007219)) (node (lf 12986944728738600452128) (lf 118758262046756) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3227907) (lf 123158187999296))))) (node (node (node (node (node (lf 1161964990027153418) (lf 117661569302606) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 1548453) (lf 882810541465698342) (lf 1548453) (lf 1548453)) (node (lf 123709958062240) (lf 801730898994544676) (lf 123709958062240) (lf 123709958062240)) (lf 3350935)) (node (node (lf 1204243) (lf 1135002774884286510) (lf 1204243) (lf 1204243)) (node (lf 139100905906333) (lf 1098986069003329604) (lf 139100905906333) (lf 139100905906333)) (node (lf 1117024664621465768) (lf 97861903990832) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3457359)) (node (node (lf 846764701413228684) (lf 8265069182209072152622) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1654980) (lf 666609716838957068) (lf 1654980) (lf 1654980)) (node (lf 68727597867093) (lf 1044932977064804402) (lf 68727597867093) (lf 68727597867093)) (lf 1376419)) (node (node (lf 11342766245) (lf 9150593986731289870426) (lf 11342766245) (lf 11342766245)) (node (lf 1098997070630109380) (lf 846758097833033748) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 68727329366109) (lf 1044942872938086468) (lf 68727329366109) (lf 68727329366109)) (lf 1117005968225271886))) (node (node (node (lf 13221666949) (lf 138553498501216) (lf 13221666949) (lf 13221666949)) (node (lf 12282290327) (lf 105015306240048) (lf 12282290327) (lf 12282290327)) (node (lf 1892515) (lf 891802891542118436) (lf 1892515) (lf 1892515)) (lf 3359007)) (node (node (lf 1243039678521843730) (lf 1135039058768003184) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 1153027620231151776) (lf 122609640030288) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1639378441600868458) (lf 1044942872669356080) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3375457)) (node (node (lf 1269903) (lf 8265123232001670463546) (lf 1269903) (lf 1269903)) (node (lf 1071978770998018190) (lf 7748434228663000907788) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980549861) (lf 8560172059089269456956) (lf 16980549861) (lf 16980549861)) (lf 819744752848519196)) (node (node (lf 8633913991695816810658) (lf 118760074739724) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 136904298930391) (lf 801722103706828820) (lf 136904298930391) (lf 136904298930391)) (node (lf 1007735) (lf 1098987168515063878) (lf 1007735) (lf 1007735)) (lf 105563585773596))) (node (node (node (lf 11476770955) (lf 8855220867485170778140) (lf 11476770955) (lf 11476770955)) (node (lf 138001394393259) (lf 134153237332016) (lf 138001394393259) (lf 138001394393259)) (node (lf 16443580645) (lf 118758262538276) (lf 16443580645) (lf 16443580645)) (lf 3506479)) (node (node (lf 14429642887) (lf 1008911881190768704) (lf 14429642887) (lf 14429642887)) (node (lf 5839118407) (lf 115455097012306) (lf 5839118407) (lf 5839118407)) (node (lf 16040714415) (lf 14496170032) (lf 16040714415) (lf 16040714415)) (lf 3342701)) (node (node (lf 15101075617) (lf 9298239982621621616704) (lf 15101075617) (lf 15101075617)) (node (lf 102158438020456222074355730) (lf 76973062357004) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2039929) (lf 945859282015502396) (lf 2039929) (lf 2039929)) (lf 138549740724348)) (node (node (lf 61026049810471) (lf 122610043224084) (lf 61026049810471) (lf 61026049810471)) (node (lf 1126021967331803290) (lf 891794097328144404) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1958111) (lf 1098993765584617552) (lf 1958111) (lf 1958111)) (lf 16644374648))) (node (node (node (lf 774704907278172292) (lf 9298140883638609985564) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12953559227) (lf 105015977803836) (lf 12953559227) (lf 12953559227)) (node (lf 16577781927) (lf 846770194608521258) (lf 16577781927) (lf 16577781927)) (lf 3522881)) (node (node (lf 1286173) (lf 1117015864433901664) (lf 1286173) (lf 1286173)) (node (lf 860229) (lf 127550328922204) (lf 860229) (lf 860229)) (node (lf 7986913395) (lf 127550597431344) (lf 7986913395) (lf 7986913395)) (lf 3506553)) (node (node (lf 11611218085) (lf 9298167932724164952142) (lf 11611218085) (lf 11611218085)) (node (lf 64327135158341) (lf 738671708118220820) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712016089) (lf 972888583340376132) (lf 16712016089) (lf 16712016089)) (lf 954865386523361338)) (node (node (lf 11289668611578869858322) (lf 891817740586237988) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 12839492374438441811996) (lf 9003056024455457079316) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17249050849) (lf 14496399452) (lf 17249050849) (lf 17249050849)) (lf 119858981978166)))) (node (node (node (node (lf 1335429) (lf 136353267253326) (lf 1335429) (lf 1335429)) (node (lf 2007205) (lf 118760074952742) (lf 2007205) (lf 2007205)) (node (lf 942181) (lf 972880884611383332) (lf 942181) (lf 942181)) (lf 3457297)) (node (node (lf 5570453523) (lf 954868685393788992) (lf 5570453523) (lf 5570453523)) (node (lf 516151) (lf 118760544133190) (lf 516151) (lf 516151)) (node (lf 7315742795) (lf 882808885621522480) (lf 7315742795) (lf 7315742795)) (lf 3227987)) (node (node (lf 270351) (lf 8855401021365870575662) (lf 270351) (lf 270351)) (node (lf 13557596300) (lf 7748371178268217606156) (lf 13557596300) (lf 13557596300)) (node (lf 13724918087124272316500) (lf 1044953872751984690) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 11678277678)) (node (node (lf 127554691580068) (lf 9298240000213807661152) (lf 127554691580068) (lf 127554691580068)) (node (lf 1761367) (lf 81369229557780) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419772) (lf 9002920943954426413126) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 1008923975214694486))) (node (node (node (lf 13355835527) (lf 783718704608559132) (lf 13355835527) (lf 13355835527)) (node (lf 2039991) (lf 111063492804656) (lf 2039991) (lf 2039991)) (node (lf 8929278100447367282850) (lf 909817290051633188) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227941)) (node (node (lf 14295408787) (lf 954858790057574446) (lf 14295408787) (lf 14295408787)) (node (lf 680003) (lf 6376095824) (lf 680003) (lf 680003)) (node (lf 7584211023) (lf 945864778902454320) (lf 7584211023) (lf 7584211023)) (lf 3490145)) (node (node (lf 1564823) (lf 8265069192104676802624) (lf 1564823) (lf 1564823)) (node (lf 663631) (lf 7748479264659274694668) (lf 663631) (lf 663631)) (node (lf 8121147479) (lf 972886383780216892) (lf 8121147479) (lf 8121147479)) (lf 981874339434151964)) (node (node (lf 95119232770189) (lf 860277698713649172) (lf 95119232770189) (lf 95119232770189)) (node (lf 136354006221012) (lf 7305757411287486660628) (lf 136354006221012) (lf 136354006221012)) (node (lf 115457138689183988937637950) (lf 1044946171204337738) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 131951865233436))) (node (node (node (lf 13624369291) (lf 8855274910680699322396) (lf 13624369291) (lf 13624369291)) (node (lf 9224227824150620029098) (lf 118760075051058) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15369543845) (lf 1098968476817391652) (lf 15369543845) (lf 15369543845)) (lf 3359035)) (node (node (lf 6107144219) (lf 1008919577772163150) (lf 6107144219) (lf 6107144219)) (node (lf 1035945575865442498) (lf 1098993765584724050) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 62129722695729) (lf 134148203872304) (lf 62129722695729) (lf 62129722695729)) (lf 3482023)) (node (node (lf 319523) (lf 8855392031758801862734) (lf 319523) (lf 319523)) (node (lf 133605361361107) (lf 9002956940865608237068) (lf 133605361361107) (lf 133605361361107)) (node (lf 1693423836756623464) (lf 118759873151036) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 119858311487578)) (node (node (lf 855780147877691534) (lf 1044916484390510612) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332555816989) (lf 118757188567060) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067577) (lf 134154915053648) (lf 8658067577) (lf 8658067577)) (lf 14228488276))) (node (node (node (lf 5301985295) (lf 95669055717422) (lf 5301985295) (lf 5301985295)) (node (lf 16980091067) (lf 107758515519556) (lf 16980091067) (lf 16980091067)) (node (lf 8121032807) (lf 972886382572257322) (lf 8121032807) (lf 8121032807)) (lf 3293509)) (node (node (lf 51131384569877) (lf 7084369475098456277038) (lf 51131384569877) (lf 51131384569877)) (node (lf 12175328519692063694914) (lf 134148203995228) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255332403) (lf 8560136024794692288562) (lf 8255332403) (lf 8255332403)) (lf 3375485)) (node (node (lf 1324087980348203042) (lf 8265105231896812109908) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 51132995510293) (lf 8560027921910960783380) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599027) (lf 1044942872669454404) (lf 16980599027) (lf 16980599027)) (lf 1135009371618508858)) (node (node (lf 12550824083) (lf 118760074936356) (lf 12550824083) (lf 12550824083)) (node (lf 778327) (lf 801730896981262372) (lf 778327) (lf 778327)) (node (lf 17249018049) (lf 134154915053676) (lf 17249018049) (lf 17249018049)) (lf 131953878499386)))) (node (node (node (node (lf 1204363) (lf 136353669906516) (lf 1204363) (lf 1204363)) (node (lf 16443023509) (lf 1098983323579875366) (lf 16443023509) (lf 16443023509)) (node (lf 1892581) (lf 7305793448880598712356) (lf 1892581) (lf 1892581)) (lf 3277077)) (node (node (lf 14161191059) (lf 1008919577503727694) (lf 14161191059) (lf 14161191059)) (node (lf 1564855) (lf 1044943972181205062) (lf 1564855) (lf 1564855)) (node (lf 16040943787) (lf 1044938474622779440) (lf 16040943787) (lf 16040943787)) (lf 3359067)) (node (node (lf 778263) (lf 9298239972726016966702) (lf 778263) (lf 778263)) (node (lf 100949364644900102929465358) (lf 76971183046668) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712114419) (lf 1098976173398655026) (lf 16712114419) (lf 16712114419)) (lf 13825761358)) (node (node (lf 10994736881380318601250) (lf 860268902083624972) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 135804250415303) (lf 1044916484390125588) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224719037) (lf 1098987168514834502) (lf 141304224719037) (lf 141304224719037)) (lf 1135026963804553306))) (node (node (node (lf 891803995751956615) (lf 1008898685977493532) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 2039977) (lf 14965932080) (lf 2039977) (lf 2039977)) (node (lf 7047258181) (lf 90166128148516) (lf 7047258181) (lf 7047258181)) (lf 3162407)) (node (node (lf 14295408773) (lf 1135002775152721966) (lf 14295408773) (lf 14295408773)) (node (lf 1728707) (lf 12818677840) (lf 1728707) (lf 1728707)) (node (lf 16175194347) (lf 108858899480624) (lf 16175194347) (lf 16175194347)) (lf 3228003)) (node (node (lf 270365) (lf 9298113881832055013440) (lf 270365) (lf 270365)) (node (lf 794705) (lf 9002857861673805905932) (lf 794705) (lf 794705)) (node (lf 7986667575) (lf 972888582803505212) (lf 7986667575) (lf 7986667575)) (lf 11544101027)) (node (node (lf 103365704237220) (lf 860285395295158292) (lf 103365704237220) (lf 103365704237220)) (node (lf 51133398278219) (lf 846758099980615700) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105567) (lf 1044953874362597450) (lf 2105567) (lf 2105567)) (lf 11678318638))) (node (node (node (lf 147336437276682) (lf 8043708243428550230044) (lf 147336437276682) (lf 147336437276682)) (node (lf 1548349) (lf 1044957721042681906) (lf 1548349) (lf 1548349)) (node (lf 6912794663) (lf 118758396526630) (lf 6912794663) (lf 6912794663)) (lf 3244349)) (node (node (lf 12550643867) (lf 1008922876307046484) (lf 12550643867) (lf 12550643867)) (node (lf 5436399685) (lf 14496292956) (lf 5436399685) (lf 5436399685)) (node (lf 111225898279995991730552880) (lf 1098993765584617520) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3277173)) (node (node (lf 1368227) (lf 8265105228598277226574) (lf 1368227) (lf 1368227)) (node (lf 8043744303020015894674) (lf 1044912086343974924) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303956283625) (lf 1098981670956793916) (lf 141303956283625) (lf 141303956283625)) (lf 138550008840259)) (node (node (lf 8781505959233624260750) (lf 1098959680724262932) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725987057749) (lf 1098959680724140052) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658034801) (lf 127550597431376) (lf 8658034801) (lf 8658034801)) (lf 16912842876))) (node (node (node (lf 13892706439) (lf 119858311528538) (lf 13892706439) (lf 13892706439)) (node (lf 12953559197) (lf 122610043617348) (lf 12953559197) (lf 12953559197)) (node (lf 132506789404841) (lf 118758664962090) (lf 132506789404841) (lf 132506789404841)) (lf 3375433)) (node (node (lf 85837127663780156267462668) (lf 9297978763947629002798) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 99740291233317385788735498) (lf 1099005867393450088) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662547) (lf 8560172053591711318066) (lf 16443662547) (lf 16443662547)) (lf 3539325)) (node (node (lf 96218610196615) (lf 8265123247394833252438) (lf 96218610196615) (lf 96218610196615)) (node (lf 134704738771155) (lf 6567806583544469602324) (lf 134704738771155) (lf 134704738771155)) (node (lf 16846315739) (lf 945863680062013508) (lf 16846315739) (lf 16846315739)) (lf 1008911880586788928)) (node (node (lf 1548467) (lf 1044925280483532836) (lf 1548467) (lf 1548467)) (node (lf 1827031) (lf 909817289648767012) (lf 1827031) (lf 1827031)) (node (lf 3162371) (lf 1099005860212736104) (lf 3162371) (lf 3162371)) (lf 116561118134336)))) (node (node (node (node (lf 10000375941) (lf 136354072559706) (lf 10000375941) (lf 10000375941)) (node (lf 65424633258023) (lf 105014769614890) (lf 65424633258023) (lf 65424633258023)) (node (lf 1876131) (lf 882795693092667428) (lf 1876131) (lf 1876131)) (lf 3440925)) (node (node (lf 7748434236364146507923) (lf 1008923975550238806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11806492703664705601584) (lf 118760813355082) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1126030764498567338) (lf 107757508788272) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3277149)) (node (node (lf 1319055) (lf 8265006138411358617658) (lf 1319055) (lf 1319055)) (node (lf 131405532684431) (lf 1044912086343614476) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104933028069) (lf 7305793462074738245692) (lf 139104933028069) (lf 139104933028069)) (lf 16644333688)) (node (node (lf 96218878664843) (lf 860285394758287372) (lf 96218878664843) (lf 96218878664843)) (node (lf 9076798002144061472918) (lf 7231925398996240449556) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140754468946108) (lf 1044943972181180486) (lf 140754468946108) (lf 140754468946108)) (lf 1135039058432458864))) (node (node (node (lf 2885902347) (lf 6862972507520915324956) (lf 2885902347) (lf 2885902347)) (node (lf 32439015923739) (lf 6376095792) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315693605) (lf 945846087875969060) (lf 7315693605) (lf 7315693605)) (lf 3244331)) (node (node (lf 5838921751) (lf 1116994973712973882) (lf 5838921751) (lf 5838921751)) (node (lf 14295801989) (lf 134155384815696) (lf 14295801989) (lf 14295801989)) (node (lf 16040943823) (lf 111056849027120) (lf 16040943823) (lf 16040943823)) (lf 3178861)) (node (node (lf 794657) (lf 8265123235300205346880) (lf 794657) (lf 794657)) (node (lf 102158438020456222141603906) (lf 945832893065330700) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880279) (lf 103360267681852) (lf 16577880279) (lf 16577880279)) (lf 102265857007674)) (node (node (lf 103365704188044) (lf 81370236452884) (lf 103365704188044) (lf 103365704188044)) (node (lf 138003407855771) (lf 972885281584218132) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056415) (lf 118761349333072) (lf 2056415) (lf 2056415)) (lf 13825802318))) (node (node (node (lf 95118293049477) (lf 8043744272225569259548) (lf 95118293049477) (lf 95118293049477)) (node (lf 68723839311901) (lf 118760075132988) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638257831) (lf 882798990016774186) (lf 15638257831) (lf 15638257831)) (lf 3408193)) (node (node (lf 12550627467) (lf 1008923975818674262) (lf 12550627467) (lf 12550627467)) (node (lf 663623) (lf 134154915668084) (lf 663623) (lf 663623)) (node (lf 17181843694) (lf 134154915053616) (lf 17181843694) (lf 17181843694)) (lf 3375481)) (node (node (lf 19596091426) (lf 9150566958536455831630) (lf 19596091426) (lf 19596091426)) (node (lf 1744981) (lf 9003056020057410568204) (lf 1744981) (lf 1744981)) (node (lf 16712114393) (lf 972886384317087812) (lf 16712114393) (lf 16712114393)) (lf 1008906383028650038)) (node (node (lf 7583834161) (lf 860285396368900132) (lf 7583834161) (lf 7583834161)) (node (lf 12839492374438441861204) (lf 118757188796436) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8657969217) (lf 1098997070428012626) (lf 8657969217) (lf 8657969217)) (lf 131953073193006))) (node (node (node (lf 663565) (lf 927837192024866862) (lf 663565) (lf 663565)) (node (lf 139101174472861) (lf 1044942872669577284) (lf 139101174472861) (lf 139101174472861)) (node (lf 1117024664621465828) (lf 1044928579018391594) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3293515)) (node (node (lf 103914386137229) (lf 7896071250339426730030) (lf 103914386137229) (lf 103914386137229)) (node (lf 15772377291) (lf 7231790286609372577804) (lf 15772377291) (lf 15772377291)) (node (lf 16309182643) (lf 9002920932959310135346) (lf 16309182643) (lf 16309182643)) (lf 3506559)) (node (node (lf 8486322024707362447522) (lf 8855446079352376918102) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 134704738771141) (lf 765693305882492948) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846119099) (lf 1098997069488488516) (lf 16846119099) (lf 16846119099)) (lf 981897979403911246)) (node (node (lf 12685041813) (lf 860280998456541222) (lf 12685041813) (lf 12685041813)) (node (lf 12987084341976450695200) (lf 90166127886372) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3285391) (lf 131954281152576))))) (node (node (node (node (node (lf 1106053) (lf 119860592590926) (lf 1106053) (lf 1106053)) (node (lf 1548437) (lf 909832139229970470) (lf 1548437) (lf 1548437)) (node (lf 140752589668512) (lf 9002812838871671652388) (lf 140752589668512) (lf 140752589668512)) (lf 3244301)) (node (node (lf 1543675923) (lf 1008906383364194358) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 909835989198389318) (lf 1564735) (lf 1564735)) (node (lf 1117024664621449384) (lf 118759201587248) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3490127)) (node (node (lf 846763051944411276) (lf 9150512897748741242926) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13557596300) (lf 8559955859918876213260) (lf 13557596300) (lf 13557596300)) (node (lf 112434676557187077582389332) (lf 97863783284786) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 1376323)) (node (node (lf 128104447402149) (lf 9298167939321234718810) (lf 128104447402149) (lf 128104447402149)) (node (lf 1098997070630109332) (lf 882786895388868628) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 68727329366077) (lf 9003056050843736145988) (lf 68727329366077) (lf 68727329366077)) (lf 1135020366734786638))) (node (node (node (lf 13221798021) (lf 136355548954736) (lf 13221798021) (lf 13221798021)) (node (lf 9076653868811560468630) (lf 105015977410608) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990891) (lf 972886382169604132) (lf 1990891) (lf 1990891)) (lf 3490079)) (node (node (lf 151738242007061) (lf 1135043456814514296) (lf 151738242007061) (lf 151738242007061)) (node (lf 565315) (lf 14496292944) (lf 565315) (lf 565315)) (node (lf 1639378441399517284) (lf 107759387836464) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3408225)) (node (node (lf 1564827) (lf 9298167921729048674362) (lf 1564827) (lf 1564827)) (node (lf 8781650092016033906830) (lf 972875385442549772) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980549845) (lf 882808888305942588) (lf 16980549845) (lf 16980549845)) (lf 837759151358033948)) (node (node (lf 8633859947400709554314) (lf 118756651819020) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 136904298930389) (lf 8560090972305744085012) (lf 136904298930389) (lf 136904298930389)) (node (lf 1007711) (lf 945866977925791818) (lf 1007711) (lf 1007711)) (lf 113260167282716))) (node (node (node (lf 13624254603) (lf 6863008536317934354460) (lf 13624254603) (lf 13624254603)) (node (lf 138001260109995) (lf 134148203995184) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638241477) (lf 1044925280483508260) (lf 15638241477) (lf 15638241477)) (lf 3211569)) (node (node (lf 14429905047) (lf 1080969475228827712) (lf 14429905047) (lf 14429905047)) (node (lf 12027736550504854511682) (lf 1044950569250971730) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8855513644349823500462) (lf 6174670896) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3285391)) (node (node (lf 123158188531868) (lf 9298276011418640646208) (lf 123158188531868) (lf 123158188531868)) (node (lf 120410953392339) (lf 1098955282677628940) (lf 120410953392339) (lf 120410953392339)) (node (lf 13872528070710259515496) (lf 945859283089244220) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 102266125443130)) (node (node (lf 91277957943850287122169870) (lf 105013293318164) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9224371956382669815962) (lf 909808493958610964) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958079) (lf 14496268368) (lf 1958079) (lf 1958079)) (lf 16912810108))) (node (node (node (lf 1171471) (lf 8855446047466539712540) (lf 1171471) (lf 1171471)) (node (lf 106115557187757) (lf 891820484734795844) (lf 106115557187757) (lf 106115557187757)) (node (lf 15503777959) (lf 882798990822244394) (lf 15503777959) (lf 15503777959)) (lf 3547567)) (node (node (lf 33537319477269) (lf 1135030262943416416) (lf 33537319477269) (lf 33537319477269)) (node (lf 860241) (lf 127558314950748) (lf 860241) (lf 860241)) (node (lf 7852679251) (lf 1099005860212703280) (lf 7852679251) (lf 7852679251)) (lf 3539321)) (node (node (lf 15369347237) (lf 9150666037728258162766) (lf 15369347237) (lf 15369347237)) (node (lf 46734814781461) (lf 7748371182666264117268) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056315) (lf 945863679390908484) (lf 2056315) (lf 2056315)) (lf 981886984287633466)) (node (node (lf 11289920813158002606098) (lf 105014366961700) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1826911) (lf 747687701318516772) (lf 1826911) (lf 1826911)) (node (lf 17249050817) (lf 134154915053660) (lf 17249050817) (lf 17249050817)) (lf 131953610063926)))) (node (node (node (node (lf 1138823) (lf 138552290541646) (lf 1138823) (lf 1138823)) (node (lf 2007189) (lf 105014501277734) (lf 2007189) (lf 2007189)) (node (lf 942183) (lf 846766896073637924) (lf 942183) (lf 942183)) (lf 3490065)) (node (node (lf 10134659219) (lf 1080969474960392256) (lf 10134659219) (lf 10134659219)) (node (lf 516143) (lf 122610043633734) (lf 516143) (lf 516143)) (node (lf 7315742763) (lf 103359462211632) (lf 7315742763) (lf 7315742763)) (lf 3277139)) (node (node (lf 778273) (lf 9150548926545760272430) (lf 778273) (lf 778273)) (node (lf 1605772) (lf 8560027917512914272268) (lf 1605772) (lf 1605772)) (node (lf 13724936101522781798484) (lf 118759202062386) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 13087653934)) (node (node (lf 1400875) (lf 9298276037806919712880) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248573974) (lf 945837291111579668) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852675792889672658288700) (lf 118760544010310) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 1008923977362178134))) (node (node (node (lf 11208417415) (lf 837761900137103388) (lf 11208417415) (lf 11208417415)) (node (lf 16711606441) (lf 111057050353712) (lf 16711606441) (lf 16711606441)) (node (lf 1876069) (lf 972888581192892452) (lf 1876069) (lf 1876069)) (lf 3260709)) (node (node (lf 10537312389) (lf 1008901985586118702) (lf 10537312389) (lf 10537312389)) (node (lf 1614019) (lf 14966030416) (lf 1614019) (lf 1614019)) (node (lf 7584210991) (lf 118760543928368) (lf 7584210991) (lf 7584210991)) (lf 3514795)) (node (node (lf 1564815) (lf 9150512907644345892928) (lf 1564815) (lf 1564815)) (node (lf 62128917192783) (lf 972880883000770572) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147447) (lf 891816086486958140) (lf 8121147447) (lf 8121147447)) (lf 1008895937198424092)) (node (node (lf 103915460059277) (lf 860278798225293332) (lf 103915460059277) (lf 103915460059277)) (node (lf 136354476007638) (lf 7453331363877431509012) (lf 136354476007638) (lf 136354476007638)) (node (lf 2105595) (lf 111057922818122) (lf 2105595) (lf 2105595)) (lf 136349911810076))) (node (node (node (lf 13624500363) (lf 9150422815860589019164) (lf 13624500363) (lf 13624500363)) (node (lf 9224227824150620029082) (lf 118759201955890) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892455) (lf 91264834207782) (lf 1892455) (lf 1892455)) (lf 3391803)) (node (node (lf 6107389979) (lf 1080977171810222158) (lf 6107389979) (lf 6107389979)) (node (lf 963883583311200390) (lf 1099000918718709842) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129722499121) (lf 115454895603760) (lf 62129722499121) (lf 62129722499121)) (lf 3539313)) (node (node (lf 352291) (lf 9150539936938691559502) (lf 352291) (lf 352291)) (node (lf 133604958691475) (lf 118756651794444) (lf 133604958691475) (lf 133604958691475)) (node (lf 1693423836756607080) (lf 1098997068951617596) (lf 1693423836756607080) (lf 1693423836756607080)) (lf 123156846370912)) (node (node (lf 1071961176664260774) (lf 1044957719029415956) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725718605909) (lf 81370035126292) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067569) (lf 127550328897616) (lf 8658067569) (lf 8658067569)) (lf 15033794656))) (node (node (node (lf 11745222795) (lf 102266125484090) (lf 11745222795) (lf 11745222795)) (node (lf 103916399599773) (lf 945863686705791044) (lf 103916399599773) (lf 103916399599773)) (node (lf 8121098345) (lf 891806190882308138) (lf 8121098345) (lf 8121098345)) (lf 3342661)) (node (node (lf 51131384569869) (lf 7822239238048180518958) (lf 51131384569869) (lf 51131384569869)) (node (lf 12175256455500754599946) (lf 127556167499880) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7718199347) (lf 882803388868755506) (lf 7718199347) (lf 7718199347)) (lf 3391869)) (node (node (lf 1324114368627269666) (lf 8265123246295321624660) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 64327672045589) (lf 6567788569145960087572) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599019) (lf 107759387934788) (lf 16980599019) (lf 16980599019)) (lf 927847087293972544)) (node (node (lf 16308986035) (lf 122610043355172) (lf 16308986035) (lf 16308986035)) (node (lf 778319) (lf 846766893926055972) (lf 778319) (lf 778319)) (node (lf 17248952545) (lf 127550597431388) (lf 17248952545) (lf 17248952545)) (lf 136351925076026)))) (node (node (node (node (lf 1335435) (lf 138552693194836) (lf 1335435) (lf 1335435)) (node (lf 1098981675118133396) (lf 105014769352746) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1925349) (lf 882795692287361060) (lf 1925349) (lf 1925349)) (lf 3293461)) (node (node (lf 14161207443) (lf 1008922876038611028) (lf 14161207443) (lf 14161207443)) (node (lf 1564847) (lf 108864469827654) (lf 1564847) (lf 1564847)) (node (lf 16846250187) (lf 103361341259824) (lf 16846250187) (lf 16846250187)) (lf 3490139)) (node (node (lf 86441664369572614215221262) (lf 8855301946572114755638) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 100949364644900102929432590) (lf 945832893065068556) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104664576213) (lf 1044932977333436466) (lf 139104664576213) (lf 139104664576213)) (lf 14631067738)) (node (node (lf 10994736874783047434250) (lf 860277698176778252) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9076798002144061571270) (lf 81371108605972) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140754468946164) (lf 1044953874094161990) (lf 140754468946164) (lf 140754468946164)) (lf 1080987066810892384))) (node (node (node (lf 1138699) (lf 1134999475544096796) (lf 1138699) (lf 1138699)) (node (lf 136352328237224) (lf 115461539381296) (lf 136352328237224) (lf 136352328237224)) (node (lf 7047258149) (lf 1044925280483409956) (lf 7047258149) (lf 7047258149)) (lf 3227943)) (node (node (lf 954848892909928580) (lf 927841590339813430) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1613893) (lf 7248535632) (lf 1613893) (lf 1613893)) (node (lf 16175194343) (lf 1098987168514752560) (lf 16175194343) (lf 16175194343)) (lf 3260771)) (node (node (lf 4362346525) (lf 8043744292016778559552) (lf 4362346525) (lf 4362346525)) (node (lf 925777) (lf 882782498147827724) (lf 925777) (lf 925777)) (node (lf 16712130803) (lf 909830484996472892) (lf 16712130803) (lf 16712130803)) (lf 95668786282531)) (node (node (lf 95119165653132) (lf 860290892853379092) (lf 95119165653132) (lf 95119165653132)) (node (lf 104576584825608357357895706) (lf 8560136008302017871892) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105535) (lf 1098997069891141706) (lf 2105535) (lf 2105535)) (lf 12215189558))) (node (node (node (lf 95118293049483) (lf 8043735265026314502172) (lf 95118293049483) (lf 95118293049483)) (node (lf 35738222026781) (lf 882810542942093372) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040927463) (lf 91265639776294) (lf 16040927463) (lf 16040927463)) (lf 3277117)) (node (node (lf 14698127515) (lf 1080980470345105492) (lf 14698127515) (lf 14698127515)) (node (lf 7047012421) (lf 127557845901416) (lf 7047012421) (lf 7047012421)) (node (lf 140753663541480) (lf 14496268336) (lf 140753663541480) (lf 140753663541480)) (lf 3309941)) (node (node (lf 1400995) (lf 8855401038958056620110) (lf 1400995) (lf 1400995)) (node (lf 8929188018558074372242) (lf 76973062455308) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17249018101) (lf 1044938474891575356) (lf 17249018101) (lf 17249018101)) (lf 864791194952532022)) (node (node (lf 4362477615) (lf 860278799299035172) (lf 4362477615) (lf 4362477615)) (node (lf 53332555767837) (lf 972892978165727252) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034785) (lf 1099005860212703312) (lf 8658034785) (lf 8658034785)) (lf 105564793733166))) (node (node (node (lf 13892968591) (lf 131952939434096) (lf 13892968591) (lf 13892968591)) (node (lf 16980123837) (lf 107764958068804) (lf 16980123837) (lf 16980123837)) (node (lf 136905372803301) (lf 93464663031850) (lf 136905372803301) (lf 136905372803301)) (lf 3457353)) (node (node (lf 85837127663781805736230924) (lf 7822257252446690033710) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14698537163) (lf 134148204101727) (lf 14698537163) (lf 14698537163)) (node (lf 16443662515) (lf 882803390747803698) (lf 16443662515) (lf 16443662515)) (lf 3359103)) (node (node (lf 127005338443943) (lf 8855419057754612645974) (lf 127005338443943) (lf 127005338443943)) (node (lf 119311307530389) (lf 6936741465019331723284) (lf 119311307530389) (lf 119311307530389)) (node (lf 16846315707) (lf 945863681135755332) (lf 16846315707) (lf 16846315707)) (lf 1080969474624847936)) (node (node (lf 1466533) (lf 1044957720103157796) (lf 1466533) (lf 1466533)) (node (lf 1827023) (lf 90165322580004) (lf 1827023) (lf 1827023)) (lf 3187075) (lf 117660629778496)))) (node (node (node (node (lf 11074117765) (lf 138553095848026) (lf 11074117765) (lf 11074117765)) (node (lf 65424633159703) (lf 118760074985514) (lf 65424633159703) (lf 65424633159703)) (node (lf 1925351) (lf 8560172045895129923620) (lf 1925351) (lf 1925351)) (lf 3473693)) (node (node (lf 1220629) (lf 1080987067146436704) (lf 1220629) (lf 1220629)) (node (lf 11806492703664705601568) (lf 118760812568650) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13429788193594314408036) (lf 945863679390810160) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3293533)) (node (node (lf 1564833) (lf 8855301948771138011194) (lf 1564833) (lf 1564833)) (node (lf 1071978770998051014) (lf 76973062094860) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980582645) (lf 882808886426894396) (lf 16980582645) (lf 16980582645)) (lf 16644595832)) (node (node (lf 129204361732267) (lf 860290892316508172) (lf 129204361732267) (lf 129204361732267)) (node (lf 9076798001593970114710) (lf 7305712375291212873748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105000128700) (lf 108858899660870) (lf 139105000128700) (lf 139105000128700)) (lf 11275567132))) (node (node (node (lf 5033517067) (lf 7084333436405832597532) (lf 5033517067) (lf 5033517067)) (node (lf 67623924949035) (lf 127556167467056) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852564549) (lf 9002956954059747770404) (lf 7852564549) (lf 7852564549)) (lf 3309867)) (node (node (lf 12282159251) (lf 1135009372222488634) (lf 12282159251) (lf 12282159251)) (node (lf 15369543813) (lf 118761350226002) (lf 15369543813) (lf 15369543813)) (node (lf 16040943791) (lf 1044946171204288560) (lf 16040943791) (lf 16040943791)) (lf 3244397)) (node (node (lf 6510092321) (lf 8855446067257749012544) (lf 6510092321) (lf 6510092321)) (node (lf 102157552558725185994768402) (lf 118756651696140) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781975) (lf 1044938474622943292) (lf 16577781975) (lf 16577781975)) (lf 105564391891008)) (node (node (lf 1433647) (lf 945860935041040404) (lf 1433647) (lf 1433647)) (node (lf 1126021967331868874) (lf 8560172037099036901396) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2056383) (lf 115454895603792) (lf 2056383) (lf 2056383)) (lf 14228455508))) (node (node (node (lf 10537246853) (lf 8265105201110486532124) (lf 10537246853) (lf 10537246853)) (node (lf 1423205656265465914) (lf 105015977672764) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16040911047) (lf 93463857463338) (lf 16040911047) (lf 16040911047)) (lf 3440961)) (node (node (lf 14698111115) (lf 1008926174841929818) (lf 14698111115) (lf 14698111115)) (node (lf 860231) (lf 134154915053663) (lf 860231) (lf 860231)) (node (lf 140753663541480) (lf 127550328897584) (lf 140753663541480) (lf 140753663541480)) (lf 3408249)) (node (node (lf 160535408844834) (lf 9298140911126400680014) (lf 160535408844834) (lf 160535408844834)) (node (lf 51132995625029) (lf 1098955282677858316) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303956185305) (lf 8560181070686570725444) (lf 141303956185305) (lf 141303956185305)) (lf 1080963977066709046)) (node (node (lf 1369155863667154990) (lf 860290893927120932) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 12839366271999406669852) (lf 1044916484390486036) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8657838145) (lf 115455969427538) (lf 8657838145) (lf 8657838145)) (lf 136351119769646))) (node (node (node (lf 5436219405) (lf 954858789789138990) (lf 5436219405) (lf 5436219405)) (node (lf 12684992669) (lf 107764958199876) (lf 12684992669) (lf 12684992669)) (node (lf 9150666052579048063144) (lf 1044928579286925354) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342667)) (node (node (lf 6936696433977169445004) (lf 8265006131814288850990) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 129207314800843) (lf 666609716033650700) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224480056519836713138) (lf 945853783786258482) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539327)) (node (node (lf 8486285992611741450374) (lf 9150593984532266614870) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 119311307415701) (lf 765693306687799316) (lf 119311307415701) (lf 119311307415701)) (node (lf 9298289549712696230074) (lf 1044942872669552708) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1008919577168183374)) (node (node (lf 16443220147) (lf 105014500917286) (lf 16443220147) (lf 16443220147)) (node (lf 106390194929471084095471648) (lf 1044925280483147812) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3293443) (lf 136352327729216))))) (node (node (node (node (node (lf 1138821) (lf 123159127523406) (lf 1138821) (lf 1138821)) (node (lf 2007229) (lf 91265841102886) (lf 2007229) (lf 2007229)) (node (lf 1153045214564909216) (lf 7231970443788607258660) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3293453)) (node (node (lf 3422724115) (lf 864793394311331898) (lf 3422724115) (lf 3422724115)) (node (lf 532543) (lf 108864469598278) (lf 532543) (lf 532543)) (node (lf 1925227) (lf 97862709297200) (lf 1925227) (lf 1925227)) (lf 3539279)) (node (node (lf 846764701413179532) (lf 8855392014166615818286) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 13557596300) (lf 666609717912698892) (lf 13557596300) (lf 13557596300)) (node (lf 13724936103172250681444) (lf 1098976173398556722) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 1409187)) (node (node (lf 15637749927) (lf 9150666044325327929434) (lf 15637749927) (lf 15637749927)) (node (lf 1098995421161226388) (lf 891794094777827348) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329235005) (lf 1098986069003436100) (lf 68727329235005) (lf 68727329235005)) (lf 1008922875703066708))) (node (node (node (lf 882795696851353733) (lf 138554572243056) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1581239) (lf 107764957872176) (lf 1581239) (lf 1581239)) (node (lf 1925283) (lf 8560181053094384680996) (lf 1925283) (lf 1925283)) (lf 3178789)) (node (node (lf 10537312403) (lf 837765199745728558) (lf 10537312403) (lf 10537312403)) (node (lf 581699) (lf 14967046224) (lf 581699) (lf 581699)) (node (lf 1639378441600868452) (lf 1098986069003108400) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3440993)) (node (node (lf 1826971) (lf 9298239979323086733370) (lf 1826971) (lf 1826971)) (node (lf 6510223439) (lf 9002812825677532119052) (lf 6510223439) (lf 6510223439)) (node (lf 9298276040563618513108) (lf 9002893916859104002108) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 864780749122306076)) (node (node (lf 8633913990596238000266) (lf 105012756447244) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 123159866687700) (lf 9002812830075578630164) (lf 123159866687700) (lf 123159866687700)) (node (lf 974959) (lf 118760812445770) (lf 974959) (lf 974959)) (lf 119857237147676))) (node (node (node (lf 13624270987) (lf 7084387479601361141788) (lf 13624270987) (lf 13624270987)) (node (lf 138001260044443) (lf 882810542271004722) (lf 138001260044443) (lf 138001260044443)) (node (lf 15638241445) (lf 1098968476817260580) (lf 15638241445) (lf 15638241445)) (lf 3162419)) (node (node (lf 1269787) (lf 1116998272247857216) (lf 1269787) (lf 1269787)) (node (lf 127008023109831) (lf 1044957723190165586) (lf 127008023109831) (lf 127008023109831)) (node (lf 1974385) (lf 127550328799280) (lf 1974385) (lf 1974385)) (lf 3375473)) (node (node (lf 1335331) (lf 8043735292514105196622) (lf 1335331) (lf 1335331)) (node (lf 133605092925651) (lf 945832893736435724) (lf 133605092925651) (lf 133605092925651)) (node (lf 13872528070710259515496) (lf 118759873019964) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 105564660326464)) (node (node (lf 91277957943850287122137102) (lf 81370236551188) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53332555817045) (lf 909808494763917332) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445859000902036996286) (lf 127557845188688) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 11678351406))) (node (node (node (lf 385039) (lf 9298167905236374257692) (lf 385039) (lf 385039)) (node (lf 12685107373) (lf 909834889686761540) (lf 12685107373) (lf 12685107373)) (node (lf 1908841) (lf 882798991627550762) (lf 1908841) (lf 1908841)) (lf 3227973)) (node (node (lf 33537050976269) (lf 1117024660526923888) (lf 33537050976269) (lf 33537050976269)) (node (lf 1477237857751449668) (lf 12818677852) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 7852679219) (lf 134148204101680) (lf 7852679219) (lf 7852679219)) (lf 3187075)) (node (node (lf 8412490009117514285188) (lf 9298239990318203011150) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 64327135158293) (lf 972867689397911572) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615707) (lf 118760409792580) (lf 8389615707) (lf 8389615707)) (lf 1008908582051905594)) (node (node (lf 11289920815357025861650) (lf 90166329475108) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 794719) (lf 747687703466000420) (lf 794719) (lf 794719)) (node (lf 17249018097) (lf 127557845221480) (lf 17249018097) (lf 17249018097)) (lf 105565599039546)))) (node (node (node (node (lf 1204359) (lf 119860995244116) (lf 1204359) (lf 1204359)) (node (lf 16443220133) (lf 1044940128051331110) (lf 16443220133) (lf 16443220133)) (node (lf 942187) (lf 8560136017098110894116) (lf 942187) (lf 942187)) (lf 3522833)) (node (node (lf 10403094675) (lf 1116998271979421760) (lf 10403094675) (lf 10403094675)) (node (lf 1581247) (lf 108864469696582) (lf 1581247) (lf 1581247)) (node (lf 7181262891) (lf 118759872757808) (lf 7181262891) (lf 7181262891)) (lf 3342675)) (node (node (lf 221199) (lf 8855446057362144362542) (lf 221199) (lf 221199)) (node (lf 1695823) (lf 846753699786522636) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250566740) (lf 1098997068280528946) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 12886237248)) (node (node (lf 58827831894059) (lf 107764958093380) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311441748167) (lf 118757188304916) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672121417788) (lf 1044943972181082182) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1008926174237950042))) (node (node (node (lf 13355901063) (lf 864783497901375516) (lf 13355901063) (lf 13355901063)) (node (lf 1581225) (lf 12818448432) (lf 1581225) (lf 1581225)) (node (lf 7315726437) (lf 945846087204864036) (lf 7315726437) (lf 7315726437)) (lf 3309861)) (node (node (lf 117108525670533) (lf 1080959579624177710) (lf 117108525670533) (lf 117108525670533)) (node (lf 1630403) (lf 127556167467088) (lf 1630403) (lf 1630403)) (node (lf 7449927727) (lf 108857825738800) (lf 7449927727) (lf 7449927727)) (lf 3539297)) (node (node (lf 8191210140627507527822) (lf 9298086860234290741312) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6510223439) (lf 8560136003903971360780) (lf 6510223439) (lf 6510223439)) (node (lf 7986896951) (lf 891816087560699964) (lf 7986896951) (lf 7986896951)) (lf 1080953531236483100)) (node (node (lf 103915460010125) (lf 860280997248581652) (lf 103915460010125) (lf 103915460010125)) (node (lf 136354476007636) (lf 846758099175309332) (lf 136354476007636) (lf 136354476007636)) (node (lf 2105591) (lf 1098989367538090058) (lf 2105591) (lf 2105591)) (lf 138548935098396))) (node (node (node (lf 1155085) (lf 8265006121918684200988) (lf 1155085) (lf 1155085)) (node (lf 9224227824150619963546) (lf 122610043469874) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047274535) (lf 882796791798988838) (lf 7047274535) (lf 7047274535)) (lf 3506491)) (node (node (lf 10537361555) (lf 1117005968829251662) (lf 10537361555) (lf 10537361555)) (node (lf 1035941177349128326) (lf 14496268351) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454063665) (lf 1044950569250865200) (lf 62129454063665) (lf 62129454063665)) (lf 3178869)) (node (node (lf 417827) (lf 9298113889528636407886) (lf 417827) (lf 417827)) (node (lf 133605361377491) (lf 118756651925516) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775456473) (lf 1044938474623041596) (lf 136905775456473) (lf 136905775456473)) (lf 131952939393136)) (node (node (lf 1071961176664260750) (lf 105013293449236) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133398294557) (lf 1044916484390387732) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067553) (lf 7248511056) (lf 8658067553) (lf 8658067553)) (lf 16107536496))) (node (node (node (lf 13892706443) (lf 105564660367424) (lf 13892706443) (lf 13892706443)) (node (lf 139100906021037) (lf 945863680263340100) (lf 139100906021037) (lf 139100906021037)) (node (lf 13282196226605860044900) (lf 909820588586516522) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3162439)) (node (node (lf 85837127663781805736280084) (lf 8855256906177794457646) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12175328513094792527882) (lf 127550597431391) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577896691) (lf 7748515314347014651954) (lf 16577896691) (lf 16577896691)) (lf 3416479)) (node (node (lf 1324114369164140578) (lf 9298140914424935563348) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 64327135043605) (lf 6936723450620822208532) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599003) (lf 1098986069003206724) (lf 16980599003) (lf 16980599003)) (lf 963875884313002048)) (node (node (lf 133603213598867) (lf 105014367060004) (lf 133603213598867) (lf 133603213598867)) (node (lf 1843423) (lf 882795691481890852) (lf 1843423) (lf 1843423)) (node (lf 17248952513) (lf 1099005860212703324) (lf 17248952513) (lf 17248952513)) (lf 138550948364346)))) (node (node (node (node (lf 1335443) (lf 119861129461846) (lf 1335443) (lf 1335443)) (node (lf 1499191) (lf 882810541734133802) (lf 1499191) (lf 1499191)) (node (lf 1990885) (lf 7748515306650433257508) (lf 1990885) (lf 1990885)) (lf 3326229)) (node (node (lf 14161240211) (lf 1080980470076670036) (lf 14161240211) (lf 14161240211)) (node (lf 1581121) (lf 111063492853834) (lf 1581121) (lf 1581121)) (node (lf 16846250155) (lf 1098981670956531760) (lf 16846250155) (lf 16846250155)) (lf 3178845)) (node (node (lf 1319067) (lf 9150449851752004452406) (lf 1319067) (lf 1319067)) (node (lf 131405532717255) (lf 118756651433996) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980549875) (lf 9003056040948131495986) (lf 16980549875) (lf 16980549875)) (lf 15033720928)) (node (node (lf 10994736881380117200906) (lf 860278797688422412) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8191327264458147414166) (lf 1098959680723877908) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153060609606975676) (lf 118760544239686) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 1117015863829921888))) (node (node (node (lf 2885787659) (lf 981879287236476956) (lf 2885787659) (lf 2885787659)) (node (lf 1531963) (lf 14497079344) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 90167201890340) (lf 7852630117) (lf 7852630117)) (lf 3326247)) (node (node (lf 1237015) (lf 1008906383632629814) (lf 1237015) (lf 1237015)) (node (lf 1459221260487139394) (lf 14966161488) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16175194319) (lf 111056043720752) (lf 16175194319) (lf 16175194319)) (lf 3342691)) (node (node (lf 6509830173) (lf 8855401031261475225664) (lf 6509830173) (lf 6509830173)) (node (lf 7584096337) (lf 891789697402585100) (lf 7584096337) (lf 7584096337)) (node (lf 16712130791) (lf 8560199080687033729084) (lf 16712130791) (lf 16712130791)) (lf 95668787241006)) (node (node (lf 103365704237196) (lf 882810540257738772) (lf 103365704237196) (lf 103365704237196)) (node (lf 138003407855819) (lf 7453367392674450538516) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056439) (lf 1044946171204436042) (lf 2056439) (lf 2056439)) (lf 12483625018))) (node (node (node (lf 10537246859) (lf 8265096193911231774748) (lf 10537246859) (lf 10537246859)) (node (lf 68723839311931) (lf 105015977574460) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577798375) (lf 91266713518118) (lf 16577798375) (lf 16577798375)) (lf 3350935)) (node (node (lf 12550627475) (lf 1117009267364134996) (lf 12550627475) (lf 12550627475)) (node (lf 581701) (lf 127557845188703) (lf 581701) (lf 581701)) (node (lf 140753663541480) (lf 127557845188656) (lf 140753663541480) (lf 140753663541480)) (lf 3342709)) (node (node (lf 1466531) (lf 8265123242996786741326) (lf 1466531) (lf 1466531)) (node (lf 8929206032956583854226) (lf 1098955282677727244) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905641238745) (lf 9003056046445689634876) (lf 136905641238745) (lf 136905641238745)) (lf 927841589735833654)) (node (node (lf 62126769446959) (lf 860280998322323492) (lf 62126769446959) (lf 62126769446959)) (node (lf 68725987057693) (lf 118757188665364) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034753) (lf 134148204101712) (lf 8658034753) (lf 8658034753)) (lf 117659421818926))) (node (node (node (lf 927837190347636870) (lf 837765199477293102) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 106115557073053) (lf 107758515617860) (lf 106115557073053) (lf 106115557073053)) (node (lf 132506789388457) (lf 93465736773674) (lf 132506789388457) (lf 132506789388457)) (lf 3162443)) (node (node (lf 86322065875085) (lf 8855274920576303972398) (lf 86322065875085) (lf 86322065875085)) (node (lf 15772278987) (lf 666609713886167052) (lf 15772278987) (lf 15772278987)) (node (lf 16577880275) (lf 9002893911361545863218) (lf 16577880275) (lf 16577880275)) (lf 3383707)) (node (node (lf 100617059360903) (lf 9150566962934502342742) (lf 100617059360903) (lf 100617059360903)) (node (lf 134704470319301) (lf 7231889370199221420052) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846250203) (lf 118760409890884) (lf 16846250203) (lf 16846250203)) (lf 1116998271643877440)) (node (node (lf 1466517) (lf 105014367191076) (lf 1466517) (lf 1466517)) (node (lf 1843297) (lf 945846087204601892) (lf 1843297) (lf 1843297)) (lf 3219847) (lf 119859653066816)))) (node (node (node (node (lf 13221601413) (lf 131956428636256) (lf 13221601413) (lf 13221601413)) (node (lf 11437512784544503578646) (lf 118758665084970) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1990887) (lf 882795694166409252) (lf 1990887) (lf 1990887)) (lf 3490077)) (node (node (lf 151734483853330) (lf 1135030262674980960) (lf 151734483853330) (lf 151734483853330)) (node (lf 96718788228421268288176160) (lf 1098989367538212938) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 13429788193594314408036) (lf 118760409694256) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342685)) (node (node (lf 1826977) (lf 8043744288718243676218) (lf 1826977) (lf 1826977)) (node (lf 999912930287337614) (lf 1098955282677366796) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712114405) (lf 972885284268572732) (lf 16712114405) (lf 16712114405)) (lf 16912769148)) (node (node (lf 102816082649227) (lf 882810539720867852) (lf 102816082649227) (lf 102816082649227)) (node (lf 123709622509781) (lf 7453286327881157722132) (lf 123709622509781) (lf 123709622509781)) (node (lf 140754468896956) (lf 1044943972449714246) (lf 140754468896956) (lf 140754468896956)) (lf 11544002588))) (node (node (node (lf 9597722763) (lf 7822203199355556839452) (lf 9597722763) (lf 9597722763)) (node (lf 94905178124558541550665754) (lf 12818677808) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564517) (lf 118758262407204) (lf 7852564517) (lf 7852564517)) (lf 3359023)) (node (node (lf 14429642899) (lf 927847087897952320) (lf 14429642899) (lf 14429642899)) (node (lf 1026937276495052932) (lf 118761349439570) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911055) (lf 1098989367538040880) (lf 16040911055) (lf 16040911055)) (lf 3260781)) (node (node (lf 12953329821) (lf 9298167925027583557696) (lf 12953329821) (lf 12953329821)) (node (lf 102158438002440724053245970) (lf 76971988615180) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781943) (lf 103361341423676) (lf 16577781943) (lf 16577781943)) (lf 123156577935456)) (node (node (lf 26941189349415) (lf 945837291984273428) (lf 26941189349415) (lf 26941189349415)) (node (lf 999919527894007962) (lf 882786898073387028) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2023663) (lf 1044950569250865232) (lf 2023663) (lf 2023663)) (lf 15033761888))) (node (node (node (lf 11610988677) (lf 8265123215508996046876) (lf 11610988677) (lf 11610988677)) (node (lf 1423205656064114716) (lf 1044940129527726140) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16040911015) (lf 118758664699946) (lf 16040911015) (lf 16040911015)) (lf 3473729)) (node (node (lf 14698373275) (lf 1135026964408533082) (lf 14698373275) (lf 14698373275)) (node (lf 7047094341) (lf 134155385634932) (lf 7047094341) (lf 7047094341)) (node (lf 17181843688) (lf 7248511024) (lf 17181843688) (lf 17181843688)) (lf 3424633)) (node (node (lf 160535408844834) (lf 8855446074954330406990) (lf 160535408844834) (lf 160535408844834)) (node (lf 64327672045651) (lf 738671705970737172) (lf 64327672045651) (lf 64327672045651)) (node (lf 17249018089) (lf 891820485607211076) (lf 17249018089) (lf 17249018089)) (lf 864793393975787578)) (node (node (lf 1466419) (lf 882810541331480612) (lf 1466419) (lf 1466419)) (node (lf 12839492374438441861148) (lf 81371108966420) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17249050873) (lf 1098993765584830546) (lf 17249050873) (lf 17249050873)) (lf 138550143057966))) (node (node (node (lf 663601) (lf 1008901985317683246) (lf 663601) (lf 663601)) (node (lf 16980091053) (lf 107759388057668) (lf 16980091053) (lf 16980091053)) (node (lf 1080992019110461608) (lf 9003056036550084984874) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3359055)) (node (node (lf 720662262378037388) (lf 9150449847353957941294) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8634058124478159274122) (lf 7748299120674179547148) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007157) (lf 118759201833010) (lf 2007157) (lf 2007157)) (lf 105564055560256)) (node (node (lf 8486322021408760414342) (lf 9298167937122211463254) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 134704738771093) (lf 8560054943508725055508) (lf 134704738771093) (lf 134704738771093)) (node (lf 2072701) (lf 107759388033092) (lf 2072701) (lf 2072701)) (lf 1008919579315667022)) (node (node (lf 12013838485) (lf 860285396503117862) (lf 12013838485) (lf 12013838485)) (node (lf 12987084341976450596896) (lf 90167201628196) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3318163) (lf 138551351017536))))))
set_option maxRecDepth 524288 in
private def p22308 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x79a19fc2871be90a76143829c85370a1c14d4299850e0a6215bc2a5056d0aae155833e858b0a9c162433b85560cea1a1c2ab06850cf6155833c876b0fa41da431387da0c4a331c6650cc5194633286508c1f199430741158d5a045230fc6ad0c3d1a1635686848caf1ab434a460d8d5a1832001c657000518c632b86308c13195c304469d8d421a72303c6a10c0d1b2636586c88d071b2c34146758d9619d2348c6e10d211b4e37786ec8c9b1bbc32646b38dee1aca349c6f70d2519fe37b867e8c971bdc32546498dee1922362c6c50da51a6e362869a8cab1b1432a46998db21a6233cc6d90cf1194e36c86528c0b1b6430246458dd21912312c6e70c4917ce37385f28d131b9c34445ab8dfa16aa35bc6fb0b551ad637c85aa8d671bd42d544118d6a1042358c6b30821189635884108c031adc20841158c4a0452001c601000517e62fc80028be717cc001423f851208fa120c28904810e361f5838c862b0fb418a42ed85520bb2178c2a905e10bae15482ea86830aac1a04e9387ce0fea1fcc3e707f13a1e09e8e869d030a44740467b87e219ea73ac1551ce92da61488b689ce70acc7394e5d8276397271cc5dd1c7118d624786349c370a9470d4e9188760572708c2951c213a3e2228e04811f0a4404741cd852a07320e9c29503a50c961fa8324834305540d041a582aa06920d1c15503450ef61f883bc85ff0ac417f431f87ea0c7a18ec3f506390c8e1fa8322844b0a4c112425185220942125c29104950926148824882ff054c0bf417b82a605ea0c0c1530301069e0aa81a686b30acc1ac435385660d4a0bcc15302f10b4615782d0873b0fcc1ce439b87e60e6a1ccc3f3073107c60ab81f0835305540d442cf855e0b3a165c2af05950b3615782cc86af0acc1ab439587e60e521cbc3f3072d0f161f883c487830fc41e043bf87e20efa1e1c3f10785100e1f7840288030fbc200440587de1012733c1551ccd398609f8e608947054c2514e8d827e0a8a745c6150da93a26038806d00313a1e1f385dd07f53a165c88c9101ce2c621aac2b306a9059e20981669d07032407746218cca1882740c57104950ffe1f383fe9cff116c2404e7d896a12cc21548bb8d4e1b7e37086de88fb116c23e45fd889617f21aac4fb06a920e645d88389cf717842cb4e79994e2e5c1b28cd286ab02641aa4e778ffa09543f64e758562126421548bb918e095445d424d85220932739c09306ad118e231845f0b8d39c60cc824a83cb053c0f248ff83b223fa737c2b301260d525b4c57104992d967378b6506ba2da2737c36b06ca30ea736c2b306a939ae1578459059d39a60a9845b02f5071e03381c688a31144274821b082205bc30186b6849f0a441274e67893201340d341d1852a0742704c1cd1bfb130425e842a8cd7053401b81968c7f17342c6463d8552123c70486348c770a4427884f5049518d60a6803d032d188e21c82b68c2f1a8433546158d421852305c6570c2d17f601281668afb107420f857c8a5f11946fe40c78be2101205cc337027617641f384ad051a019c11b86a30d521bdc36586230c7e1bd430586c91cc6071c04084d109a606342278037091a10bc0cb863d0c761a8436c85fd0d6618d4001841102de02e429781150b56031c2b2824e9ccb17c40a182a29cc712b414681d900ce0712730c27b0bca0a8a72fc5d1053939761f385d9066e0ff272dc43702b91ae621b86b89cb310ec246814d006e05740ca8e579c1e189a203c5f1080d157e2a8855f0b8d395601e81948c8f1b9c323440787de050c2034e539ca610fc21d8d869ca7307c21b8c209ca339446b6843d1bad394621b84391add087e145821e9c9f111c0b34e39850e38e2726c4471c9706ac724c01d02cd391e1f98e010032033c0974e458dee18fa721c6a50c331bbc30c456b8ada15ac215416782a2059a0bec15302f937f60a98dfc9c8315bc2cd4e3f81960ed2190c3f500ea0c8271ec6610d571ab43554e3b84f2165a71cc13d0541041e14885790966171a082c105022e041a715c4111c56129271bc36f010e028a71ac4b909b5057e0a4862702bd38ce2b885c69c6317842ca4e2f8d7a18aa716c583094938ae35d86e70d6138a626584a09c4f160c1b6850c9c4b122c2504e23891a1282710c5850811387e33386bd8db21af270ec5850a1917ee2fd86d30a19386e21e836f056d38661b380890145058621f81609c2f028c70ac62d0c271b143094e13896e136a708c4b903a119ee2b783c08a9f010c03144df87de101a253c54f0aba171a251c45b030e088c016817e8813129c20484a289b313642d884de8cef122c252408f8af2092a046c08f011a04ba190c4c30641073e14a81ce8b3f0fd426183248b3b16742d6859e8c6f0fd419046038c0618da31cc67b0c7119be37386768beb17d43374e0f8dce18e2705c48d1c151ae62c284a48d1b17ec34645f78bee1ae2706c6790db21a2a705c6bb0949382617785ff8bfe18f2703c6770cf71b9c35d41cb852a072a2ffc5ff0cf538161be82be8c671b9c31942bf855a0afa701c6cb0c15380605f80c3003137fe06080bd00310a8e14782a29bfb00c40bf4dfb87e20bd419046eb8c961bdc375429f850e0a7a0aec14902b937e62da85ad01a60932649cdf9099a13246494df9992a133c6aa4df7830606ea6fac13d0539) (ReplayFast.packedGroup 6 0x7640ed87d49ec713cc7364f6188860dec15f4f5f8b061b2a7aec5890d953d6e1088293052a061c7344f598aae11ea0b3c293052a05e40028293052a059c0bd4f5790d607544374f5585220a4c04881f09ea7076c0ec88f89ea3139c2c3850c93ff0a44149829502f205ec00789fe9e9f010c0d44f4585220a54747c499009a06a2509cf290dc1284630a80a2941b123c17749ff883e07c24fdc08909ca0aaa4eac3ed00d604524d6c293052a265e2328031030108461088a108d9710ec0ae8e2f0ced08464fd899713aa10ec50689ff135a3a4431586bd094a1b2c2c4821094171104500c2b70cda18c40ae4211940208445094a0380723d2a4ffc9ff1406284c1b68a0c941300f424782f09407282c10389ff06b616f42da855b141a0dac1b08a0314121124279859b0a4d27fe506899713aa05247478a1302c23a3c50989ff0c5a1b143708a109d1f3d147a7862f0c2a3a3c0514f4f932e056c4ea4f4d8c2e0ada747c0eb1d1d3d2e317860700a53d2631686c50a0d3d1e27985269d1f081c50049ff89ce3a3c4ff4f458112021c50489ff1e870a441498f41813213ec0f84e8f85220a4c27084e503e202645044a0580463a3a4fdc48d140a27ea79fc6bd093d283e14882951e6d27f6012844b057d265e507899700f227f2507c9fd0406082c79f8f430312283c5098a010b7a17142da8f409e8700741058a130406280479f85bd0b8a16d47278a0f1e83135c5088597099616144744f3f8b7a0a442da816302ca3cfc72581af13f62844500820b03ea284c2cb89ff0b0a08e44444f3f841226b44cb811d024a080c1058a0101fa039c0b18a13140216f42da8a110b2e161441a4f3d885e38a279dc03700a528161488295090e122c0d4804d140919ae246866a9db3008c76c4f39888a0afa79bc04303413cd607480a29e67028470ace1502b939be1c78e6e9e630e3c797c45905a13cb6276808b05553b662248ed89e5705742858f298d8a18b2793c023057d3c96273850a85130a242b486b28c1b176c09c81db0c190d4620f82cf06a13b7e0aa815303990d461a8839c8b1f15a42c7452180323a2476f45158a2a14846fe419d839e07440ce817508553c8e2d7839a9e4314ac2a24f1f895a0cd40ec84d29e3b04841e24ec180d63b0278dc0df0af60f0278cc5e308093c5e0648569047d031e0a180c68a7f14fc1124f1584ee0a8a040c13b065e0202789c3d701e1180631886009e230f5c44c4095812a006230ec6c90c393c3e1e883cf12e13c3607580ed1601229623688a49e1703141ce4f0987921eba783c52b0a91025604b8095025d3c162f78e3492cb0cac19a89649e0720a41e4881a9e03130c03a83229dfb090477e829e9dff090477ec64d0cb538fe09e8e3e890b04e473185db1c8a196415044838906104c2424efb80e205dc0e84ef9868a0e62774c4c31dd13bde0e58ef582520892779c497034d1a0e34186a89de301a403389049ddf0d641c34eed9d120742775c2b305620efa774c07503a11a0617a8ee6871b0e343404ee78b5a16c4772c3c31dc7048c31b46218c4203c2770c01b00c53b7e0cd81ce9dbb048c1e14edb88ca00c41684eb184ca3ac237ec0750df935366a68bb106de347a74bc56f1d2d3b661c082be9c4f04f47134ed7853e03c476ac61f0cc1020603480809da7178c74e4ed18bda38d2767c5e11c693ac637981990546045c08d8eb09d9b111c2404ead81923ab2765c0cf01a20062756c2591d593b262d785b70b35182630486c29d8f178c2b8859a9d8b174412b860c9d8714ec2e34ec189620c4a75fc13f1d7b17bc1514ebb8cc21aac1ff4eb98be6057a75bc0c904aa03c275ac25b0ba20a7a077c1331d6609640774eb387ae173c1fe46f3833216b42d8824f02461bca05cc1d901713ac63798eaf8b72093a756c56904813aae2f684049d53112415f4ea78bda3a72366c5d1053e163c348c6d30cb50e36348838c8c4b035474b45318bb61b3225ec1cb03a212f40d344af80d60c52077c56901920a241eb85cf026e0f9c35186a50c9618643698241047e03bc078858f0b1a1ba401b848d09ce021c25086bb1c1e191c312819503ca14c425786b29d4b0cdc0ed8e269d4701a418a82dd09a53a860ea80670c1b0a7c306808083df15d406b81ef04a11bce0cc81ce8d9b397c36684d08c4318843794e9f88b605f274ec14108093a6e22c831c9d3303541e143b581960f442b383b49d2f0bd41e14e9588763a4471784a49d270bd4738c0df0af60f0a72fc1351cab176c14f460d8c1a198271fc5dd053d38b60748b929c4f177414f8e3d07f9382622184809beb1b24269433f8bba0cfa366c6630d991bf626181ce8df7111422c84808df31acc35146f7822a1ada37ac5cf07ae3a4a377c36317091bb625c81cc8ca3194435746e98b1a10dc2c740b9852202e2228c14b08a11b9e14a8e0887f717541fd46e1886e389a36cc43f1c391b2e21b8e2c8c7b00f431e41c7851a071a311c2951ce1031e1f780c6850f0a1c72f42a5854a188a356c48f1ca91a862f784da8d2b0fa471f4665887e05720f1c43502b9053e0a781e282b705240ad42a1850e0a820e2c28d0389064e0a68192832f05340cb4195829a0652179c2a905e50ff61f383fc82df052c0b7416d829605b20b5c14b02d50bbe15482ee832305340c841e7829e)) (q (ReplayFast.packedGroup 6 0x2736006806292130fbc1f983a68c0b076c302409f813e2b941f783f11212208c08f8127139a083408049cd840e027a348c6910b15027e04f89cd15e62b941f783f11212208c058820506a62984563858706be205204fcaf315ca0fbc1f889091046038c08f8127013a04040f9820314a627d4043843f1c2a027a4edce8b0a1924262dd85b30b36081c2ca48239212208c40c83d71039208e1e583d11045273e564866c8c0b176c25581390662273c15045f98c0a17e24e8c5c30b6613724e7cdf50cbd27261728aa6938b06fc0b6435387e60fc40498352936f216442ac3c910a926d62bd80df049d26ce12d82590fcd26be24589a7887229b24c9c26b16d124263d38f090f5123e62f08e3291eb11fc24084b70abd22ae2b18480907f116c0bf46d98b0e2162329c283037513ae2bf840889d30ebc27485e70b8d13a61d78539074d0bbe01c848b05dd05fe110817e893f0aac285838b0a860eaa142c5230b2d07060ae825f0ca618aa0c8c08b03ce06440ae414f88820ada01dc183029e070401d4211853a07864ca854883830d6c505414f80760d6c0c18179136e053c0e08179148e070e0438f32838310fc0e1414f829e057421d8a7c829f295452389b7010e0d6c3178615014603ac53a403b807607040a789b68323191c313414f8306053c0e1836d14e9053e4cf821102f2291c0b3899f050a064450b808704a6052c1488295051e23d447c820703c22a0424f827d04fe058453e883f1212189c09a85830c8e053a24fc295115508460c88a170422059a142c191142e059c1498295042223b20e1c2071501070601d8183141607041b581c28383282c0e089c483870da410389d083830dbc1038ae8832704d476b4191835a283a0a7c1e7047603c476a828681cb022c27683408077060c01d8a5508820574317861714c60a944da836b14b900ee0c181790076267c4cd8993088205743178615010e0394051836b134d039607589a68077060c0bc8191136e291c4c78167042a039453e843b02ba189c317862d0c5618a470786470c2a1af42fb803b142e1b6420a8425144e149c2a1855914f2113c4f8403b8caa021c11c89ef007503964db857f14fa263c21d815d0c4e18b43158e0f0c8e195435e803b142e295c36c403b810e059c1428239091a064c0cb81e704ba097c0a7849f0386070401d84e909d6176c07282190ded064610a8191136626bc4e4836b14a127264d98167023a049414a8a51020203ac41f81bf144526be220815d0c5e185c4f482b6832311040ae862b0d7a189c3238e0f141627dc0c889af0db2273c2438415084a26c42528e290afe27242ac8526832308e44ed81930322103c4fcc00103cd276e4ed816693ef11040ae862b0d7a18bc30a86270c8e0a44043836b13d208e40f3840f15ce38743f789ef85220a3c04f825b0fcd27a6220815d0c561af44f486d9090e105421289ef15b2156c36c8415083a27dc5348aec93ef0b7c55949ef894a15fc293855b0ab228dc7148ad493d30dac51049db837e26c24d5c48d0949265633186e4830705e44ef8aa913b6060c4ca89aa93cb1b1435f4995841a27e44f784e7087a2774557858513ed060e4ed809d042a26541ad836513d227ac2ad83ab071e060c4f248bd84b622f24cac08713ba27dc21c8994955305e44ef8aa913b538762bf84a495532aa41028207135638744fc4ec58146184c33482b69c3b10f470e866d056d38760438ac98c160282557c50d1e9a1b52554c205040e26ac1b789f8952f024c05a49ef86d227ba543c415084a149a52bc4870949278e1d9834093af04e4762418385a6278a0bcc17903ea060c0fc89f8932b0adc336860b014603ac4f7418382f207d44ef8183132a275c7aa89ab1e8627a454389f7135a2a5a4ebc9f7084a1b644eb848d1e8627a41b184e514ae26ac0fd89dd0b0a143436886bd0d71295e7a189e906c6139452b86d50a1a161454bc1f313b92a1e52b86d4950b06ac50749bd8c6605b20c1c179030610f40fa89de830705e40fc81f513f105e60bc8441087e060a0bcc17903ee26f47a18a0106ca0dbc0fc8ac894db0adc70f84a0937b3d0c4de81f913a20d8c5004a698b8a16d426d847a94af185c70d4a1b8ac608d250cc15d06ce02243178615014127fe2668a68935b0d9c2728e1c8db30a4414a8f4e82f305740bc8a7c842306fc51341798c5a1b140bc818383f22a020bccf4314da13940f981f714aa26dc1b386d882cf060c0bc8211135a295c7a289ff02ce123416c8a1882cf05e42648167086a2a424ffca571e8a286c24689fe94af059c0bc8435042226b452b8a87150a132454ac48b1523057471784a094af05e416c8a97091627fe0bc8167086a057431586bd1c5228ba0c1c21102f226b454a82d9156505e67ad8211135a27fa0b3c167030605e24f8c4cb08dd060e0c1821082f33d6c4f88211135a05e20b3cf5b042226b40b389f102f30b744f1416785220a54108829302f610740bc800d0352059c50a807f1435059e1088f5b135a059c4ffca9105b62aba0b3c9ff0422059c14a8293052205ec20e8179001a06a4524c203036d27fe108816713fe3d6c2e285b5035e135c52b8a2300fe292252bc5bd052216d42cd8f6900fe2acc52b8aa909963d9a7b4c5b50b7a166c1488a2f147e289451c84c91ecf08e42c489269ecb) (q (ReplayFast.packedGroup 6 0x356c180900d035a09c41d68187040e14cc199892b065607544814533986214cc6398da702c2372a806c05902c606cc0aa8ffd0b7216fc23b8d5b055a007c15f8e7d0a3207b410a837909f931663e38c591fee0eb46ca8edb2017058c0c54c59875a402c3e3816318b2062c0188d5aa01713141d68d5b062e0c0a1fcc0c907f124fe2e5893ea013058c803c27d037540160da81bb04ce246e7478308853b175c14e484f909e246c12c893ea00734fc2658d3c9f43175c7d050018b7206b41268ffc9ff70d241cc4d959ff60b9416d8d949f373e6c26784cd1bcd3ffe09e81370f453ff624981a89ab7356c6b382d71b193fee6e382dd1b193fe62218fda9fef11147ed4ff588ba0b2a62cc163031608a4231491d9286214412c891c95ab3f2c56a49398a06316248bc15502a206d2262c5c50b72170c2d88f5b1fb6105426240bb927224b405d891688c717142dc85c30b62118a020c041007e04ba7f9c01f00c53fc601582ce88c7118c0c0420f8b2a083c2cd4fef83da3f427f6c01301693e9609182508dd705540ab87711f4a1d7a2c7c6eb0b1d3fae1d584009fd300742a74f7983da3de277bc15502a6055c77b4683864e0b0c34183fe9fcf115423f46838d0612ba7f2c011059d3f561a784fc8f8f3f547e487c69fc704d412d8287132a3f627b6c24b1eda0932458c8b1118d3f861a383989fbf12d424041e981a609a40f4824c9fbb16e42d885989fb7115423d4e17897e385a7ecc5cb0a0615227ebc32b01753f5625c8fb29fa7034c4c94fcd87423f327e8c5b90b7e0d1c28c84fc9f9f006c05a4fcd868e030e1cc839501860b3a7e5c2b3055e0e527e4c22f0f611c26383870908553f1e017822495ab38041cd48b183aa22c22c6c5030b190fe656a83f89f870e6c7e183948a67314c0df8c72862b01ac05dc0bb058614cc18a4fc581122aa23e3c7c703aa1f22456c8c303aa22b27c7c5d507fd3afe06282248287050c78c4e4384e63afa62ccc79037e316225ecf8f09792b567218ad4871b07a410a4315871a0c5219fc3d704b60cfa7e1c0bf06ad3e1e1e183bd01b239b2462c5d907fd22be7c388af11893f0660a82e318693efe1938f8a9f7b0ebc1a283ac9f77114c1624fb9837e315a7dbc48b152126f64de86268a9b140c2a64fb596b22ce616e8b389f671ec41178f8c9b23374c16e8d909e7f3cfc315416d88a605b27c6cf8d0f9d3ec608c84de8c8b1914314815c9f5f158c24140f58b7216c42cd40f381e6042407a4fad86de282a7becf7d10e93eae167807103953ea611983ae9f4f30c41708c189f4b037c1284fa3806205f27c7c06d1f1d3e867d0829c9f033e0460a4fa1932a152a7cfc49106050e0e1a283829f3b37542658dd69f33132c6b64f979f323e5a7cdcdc7099637225f1cbbd1b1e2f8a7ccc4cf099a2f827cbcbd109962f3a7cac0791611273600289cc9f27387c1524f9198320b5c6124f8185ae308a7bacf751f0231227bac4cb1ee927c609b89f09f1f010c0e54f8d83b61f227c5c13d1f150cfe7438e3d067d3e2e2ee8ebb067d3e2600980629f0f07640ed88a893e327c41ff4f8585c230e27c1c52d0a953e062668c349eff08c42414f7d83b621ba7bdc8bb07fd3de6069824c939f021c1b789ce8d6b1ad42a54f7785c230da457c1d5115d3dd62678c369ee7399c1834053814600040294ab3810e2aca7b8c2e31add3dbe1718d1c9edb01240d24f6b822e0932142c5b90b620a120bfc417082608840bf800f03e1387619a8e1c93eb0d9c4fa4a9188762a420c8c4ed0321148676f8520833b37f40ce4505886e1412789c1371e253a8609c8ea095cb0f2c57249e386c2278a47cc29111f1275614689d49e1f0f2c787448583b61212752c13b1d490fee1f383fa9caf150472b4f1784b23c5a737c3751cdd3ad609a8eb49d6704dc75946ad829a1ab27b4c44106d628027b3c037091a06527adc45508ae171a7aac62702b53c5609f8f14843f14b410f49b5833226d27a6c043007e073a7a2c0d5078110860a084028833108420c847a9e5300bc1664d5b85c20b6c6ad4351801e02fc1a8495f86660cac19a895e8923124417f4f0b88ba0b3a784c02b025d24ae195892a9dab3b5476bc07b00fe2c5a76accc31d6f01e459e4d8f86d20dbc5ee4d5d9d6e363c16e8d5c9d6f363c6ae8d8f05ca3562613cc3505b6309a6aecd5d1ad5363e1708d8e9d47021c5544d8f85c60b5c6c74d5d85ca0b6c6ae4e8b82a60abc232856a9caf3c2c0628373073538ce34c868a9c5304f4410497d87ce0fac4be4e1d8956198432f86850d923a8a70bc4bb0855385617a8df58d02101408b811b078616e431b4b6989ea149a579c043034d2bb62d885b90b292b9e2e185b309b52b960658ad5826e03c2564c1351d6d2b1e2ea8f069567139c0f249e38112278a557c0fb008606b47704aa99c2e05724dbc9b710ad05860a481611cae1ab2540c005057d29d6794815c94db05340df86ac94d3010c0d24947928e0f4c4ae4989931221a2489c94303aa244a530c98b064e259a52ec0ed00a514162c1850494af0ce44a4498993120f2c4c54a53889e05b2528c009057d0c16027830494430ecc07249f78b1219da35ac6df0d6927d627289db1c3127c645d854a93df17ec334485987de0fc442c896f079625c24f4c04d09320bfa4e7c9cf1c35) (ReplayFast.packedGroup 6 0x2542522c5ed080101f64d4807d1489416617282e115e22a0c5028adca0af13b40f242f189160bc282ac44102b93a961eb825b1d49413e018904ea0a70a042ce447588ea11c421550518bda12dc202811b0645413e23282cea09b14f41cd4ef384863bca824d04903993cae21f8f2a89ef13e427b85c6a0970d7c60b4c3b86c630ea824c06d034d191673584591fe200c470841dd8c8a0772823c4f109de171a822c1871cfd02be05480af1d11410e05380ad1d11241e2f38e348a6f14dc29a842a8bbf076c48343ff8bb20ffa2d3c5df0b29134e2d384d287ff04ec19b83fea083356c6ca903f803e3ce2446c41d084a223281ec0ad00ba0412446c357001e0b3a440c87911020754446503b88c2171a81ccf5b08f540de16b8ca690f3076c0ec8878a06b3b6c0e884c31fe9228644781db114140ce0a981d2a06304e470e829e9223174c488502f993633141b58b8aa05b107c23d502b9182076c46a4e399c72327a7f2c4231fc940a620f8ff09f7f3efc6508ce106de2e42813c36b19394096168802b0c6d408e6508ccd06ca2e42810c2830b39407e2dc85ad09ad4076292859c9dfb013c0db490199263232326c51d0c8309fc2ce41c5827a2402087c5b90b5a136a085c47508e215aa084c5db095a04240e2810b021e3bf2084c6411c8a193432c82410212395280dc47308ee15aa80cc5e909bd405e22c847ea02b061c7d74f3d89163cf2677c089010e33ba809c2571059404607480ed170538b67168b1aa01f09c47324fd7855e3f5a806c82f1122096444348f384ae21a2427c8f3109d21964c0898b07a221924d6c437135910ce22084328feb17543fa4fe18a763f82802c56f07853de62ba8f78895f12c425743518a760d427ffc56f1d313e8e2328fa291eb0fd447a4fef873a0eb27ebc45d085539e622a844508fd348e2dc85bf073a04841e0469987b61a6433343b992860eb2025c04b07720382377cd230dde39e27dfcfbf172e0da45c24fbf86da0dac653445f88be05ea7d0c455088e11fa7cfc1f904493dbe1b482b69ecb149428e83ae941b00f45064f5384720642778c15502a206ca76bc22104293aee21f8ce6989310d46f94433887210cc6244ead886a10ec2208d8282fb117c0be4e3d99ce0dbc5ca4e3b86ea2a5a71cccdb06de2e3a691ce7906ce0dbc64e4cb18d8a3266272850c9227244c64c8c9a9227244c64cc2db05c23262628cc511947331c1718c9a98a30b941708ca2958f089411a49f18a4627c2142c5b90b62165c14289f18a2e39f24a1c23503e63afa49fc93d05ca3dba49ecd2305c234f249cc2e51b9124de66182e519ad24c666182e1193d24b60fc85968faf13ec3eb49158872394a489c2d719512416489890519460b4c6584913993632a416a8cc68ff30e3c1d34135826a1fe2107c5b90b62083a1fcc13707f11fe67ff87f8922311b4269490f8b7e11740618ff4921b335c66182df193d241e2ed82a08ddf1bbc5c6490585b20b7c64c49019d7638e2048c09101691ea609e85dd07fe38f471f41359ffe04d43d448f391e6095c12d884891e7249412a8866849f0ebc1a483ac81a70664069826d049d23c60cc82670365194675986511d5923be2ea8f7b158d0c9e48981db064d23b60b188eb84fe06ea008c8eb0f8e058c00883091d1e06d2475c7c702c6004413381ba907b02c4082458f8b1e3ab23fac5d7127d1fce26784cd1be51f767a9893103aa241a008c90b0022136205dc0bb03b623ba3ebc09906ad1c466b782d71b2502ee05d89148e1b1acc2c085448a9b076441e432792860764480413184fe0a1205dc1d911d50046117801080d7175419389f08023242c25b8011030e119c3e3871100d60e7c05d8253035a08a413f82070fba04c43f887d50fe61ffc1958938826304e42eb81d5053a3e8432e852d0dbe23cc2a688ec81771c44485847703121f1c0d981550e1a12cc7a780430b62243a035c7111216062423387c7122206cc12984b7095208a405d84b70b6212a420281310fae1fc43ea87f50fc201ac7eb47d783aa1f5c7d040bb9de223c40ea80bb065624b2478cef111e224147eb890c92232444156c2b1055a0c0a488c47709663d3c02181550b6239f4487c1ed20021c6608b84048e23242c23b8011075e0eb4388825303e63f4448787190e2e39f2487c4b7121e1c363868e7c921f1c4c7df870e8e23242c00883ad075e06243e381b3121e1c3638881d50e19243e2598f4f02aa11dc7f78e7c91df0754477490b845e025247fc5b90b6238ea008c7c700c200423ebc52b0fad23f60df8160802316c4200801091f723ec0ec81d5126d14ce47e81db0a6523ee47d81db12151f763fe81d50fb923f649e81d5121d170e2e1894103aa24422e1c1db11fd02567b280948a67076447e40958ff607543ed40118a6602543e38455031211dc25b805f0b7e030c2638fcb030e170c18082bf068e39f40aa801112560b3c628862702b63ade16d8c248b871f1c25b80590b7e030c7e58d5b059e004473e834f1f3d02561178094898b06cc1518043022e400204ac5330f8e051402c805f0b7e3f2c22a85c50b86131423d841b1c022b541cc82c906360252635c52d1f41314670782db18a236245368c6a98b33b5c75b492b9b9230c46398903891a2a42299c7c702c640143e3816318b212dc7fa83ad09b2)))) (q (q (ReplayFast.packedGroup 6 0x4004534455d8b7e12ec1ad802b1f86271c22482bf00163f5a095c35b00560f9431b832302560b1c4e3815f8562112415f800b0ab901f603e8dfa8257411c27984ef02560e6203ec94b0056057c27985bf1f9612ec25f807d0855252e015877f8892106622183c594e20b7c56b415f8b7e0f141cb407d896e0f9c70a83350f2900ae20c802b0802057c20c8951005625542d78965137217b403e83ed0efe0cd44a5415f8832254401589550b5e25944dc815f057e0014201811907362534167496592ca3be24aac41900560fb41f589b9080217b419a8954937300ac70a895081b3036400c477f950629c2015c41900560b6c545434b869e26e2015c3e707da00ac1f58953083225341a5877f137314ec061494d88320b9422c8ad68eff0f9c1f6802b0efe1df41f5895312a2057c2b9842b06960bec1de434b859e00144a8841902be0d1415f89c6805726e44a8802b069e0d14159841902be0d2c16982bf05ea002c70b831c85a729c41698a8a8697254417a802b058e26e44a8834f068a0acc0af834b057e002c70b85731dc90d2e20c89c6805710644e3895105ea0d2c20c82e502be2b5c22c802a86970fac1f3894c80570b44002802b057e0d2c31b49b992a20bd44dc49c785c229c24dcc3bf12a10f162dc83171e3a0e6218cc12306320f121cbc397072a04a42df832292d30e644b2c119080525862f1840092a3418c20c815f07da0fa41f589610802100c2d885e90bda04644b2847b08b241344a8496588320b9456b49618832206608d84028abb0bdc215441988321574831478d8bce384a3c4c129073915762ae84190f1220643c6494d863a12dc19a897a90330d6c1df87f9100f0c7418f85b91db90efe1de83bf0b723b8a3c6c3e707da1064403478988320fa41f3881908320fb41f388070aba1e343c48637063a048c1c783be8f1315743c685b90f120d141de47898b72057c2ae84190f1a0f9c3c387891c2e0d3c1de478d88320fac1f3896b07d60f9c20c855d07da254c1f4897302be0d2c31b831d00e60b4419a845912f63b9c26a434b87d60f9c3c583ed12a60fa44b9878d0b72385c1a583bc8e33178c38c44198832416c2ae8df50f0610662ae82e502be01f41cf83a3129a25844b489cb138e26e4516841908f610748288964945b01f41d1894d02be0b942ae839f12c225a44e589c713720fb42f68405022e3bac1e1857720a2202a4e3c637063a046c16384050bda11ea4b4c07d02be0b942ae839f074625344b489ca93730fb41f48af492d33f6c22a84c7097212040088a2d148210dc17585831475258678c89cb023641944b08ff10c6d25861f683e910091c6638c90048ae715cc2bb842a929b0e7c83483ed1c2a20024a4c4b70c6d1f8e21f835f0b0e32622aec55d0fc60bd43c1c3eb07da200a2aec7e305ea01f41f6906b15de15741cf83a320ca25344b4878306d20d7c1b68583137229fa3c1d06b07da1f8c17a855d07461e0c1cf894d15de0bec0af807d07ca26444e38ac31fda17b44b2455d95de41ac3f182f505f6057c03e83ed07ca0f9c3be8961074215744a48a6f13223fb456189c786c60d9c53b8a05138d3fb61588fec94df0fb41f387e305ea41ac4b083a112922bbc2ae877d05f60ac40af807d07ca0da41af836d1372263c5378fed876e0d3c7f64aefa0d61f8c17a82e502be01f45718aef20de0fb41d189cb129941ae3f182f505ca057c03e83ed20d62b8c57789cb10012bbe172834515de2b12837c3ed07ce272c4a4506b8fc641ac1f382f520db0fb4403506b8fc60bd417d82b107da0e7c400905182be01f42819050a0cb178c82fc56f0b2941461f683e5101a1c4c78c85e30ade383408e8aed0b8d1f8e172815f00fa0fb41f4810d20b6417c83180c720ca41a4402881b0fee4144281881d04521f8c63582530b39261e19a8986a0a3120c240845920a141a61cf906787d2203a832d05b20c60e7c172815f00fa0fa44e5880e95272a4c1698a7a95df0b9403e89e115dd418e1f483e7103141861ad83aea0bf416c172815f00fa0fa41f383a1074625b42b189ca937f0cd44c049b9940a26fc16d838f1371272e571836906da29ec79389caa0b70fa41f58816a0b33f6c23d845906453fc625b8fda9fdb3d6c2154e33800e3fb2706c4570a7610aa57ac95b0a062572578c02306f20afa532c2d914c927ce34d83dc891f007c15f42f387da0fa401e848f05e5057e03e815f088a27cc1728aee93e7112c22282e513e62b8c2c18e910c561af419a840885d7122c1758e0709392bae175905b15952b7600780b495a70c647f8415f82be01f24d4c3ed07d226a2565c3e907ce274a0afc2e102be0b9453d415f85c2057c16d8a6493c30fa41f584e506be2784719833a93c30fa41f3858306be0f6a0afc2e1159629bc22389e1085a057c27283e907d61a2419d835f14ed2b2e1708a7f088e27845388417085a104c1f483e7071e0b440078e6d06b6057453b862f0b062a7e34e83da95070da456949d38b060f6a175c3ed07d2122c17549a980720bb203ec07d05c22a0a03ed05913a60b945788add088a26a400f807c93530fa41f382bf153e0d6c1b88aeb13512a7e57a83ed07d20afc180835b06e22a7c565848b05d6383419e4aeb95d62b2c82ec0e9067a38cc1ee433d87d20fac044833ca0b719bc34b49518646) (ReplayFast.packedGroup 6 0xc6e23c84d8862b372c1b18dba85ef107420a847a85a7055481942c7852a17b425c85c685670a4441641af85220a5451382d305ee285c1598315133e05e452382c7063606bc52a8239031221da163c31502f2291c4cf8a2705ee0acc50b82d314fa0a442e285b5052a29e426b84cb11ee08e452a81af058d0c6e16982f703660c541634319949206d217bc2f7133e0c5603c8a2685ef289c16981ab13be29f414a82911d1e299c24589ff15210b4e1698a0f05223dca169ca27142e0acc1698a55040a0b4c52a8a7d0406277c72c803a85a70a5414888a7051e22a42de85b504a6095c11c88b3125a291a163c20500750ace0b381bf142d0ac62ab8e08853b12c418a421fa0222bdc0758b0e829b053401b85f284232b9c1f783f512be2ab20f4c3f307ea04320ebc43f02bf29d464c411181120d9c06ec4e5068100d64de815c80570504080401787d2005c1f688050222031c00b83ed0fe2044406e81d70746057c01581e91da63a7406a83930b5a0f04293838f006907a608880dd03ae0e8c00b83ed03d2202c00b83ed0f4a057c00b83ed100216a41f68fe3101907a61f281110bc603740eb8f19022e19ec1c883430e320ac400b802b07da1c4c4f883351011075e00b878282bf0374088801707da0fac1cf8802821b116416540dd822200ac4e3810d12c211242018401022e17a406e812b89e60ddc293410d87da005c1f48111080e24a401584ff0b4a04342d084210802214c2f485ed0bc6256c4ac895d03b6096c150812b0d2103761e085ad0801036606e80d882230f9c836801782221a0400b4113871e0ea2088c11103ae005c1f483e703d2044c4c285e50bc224ec09589808227075c10886e50cc61b6c3248111002e16b41f4810d02260f9c10f893b02be0a7210fc01707d20f9c2f789be83d3075c1088111002e00ac27f85a507d2044c2d083e7137e17842f7898503d224ea108c02b09fe16a42d0854883d316b436d86dd0c921b4c2c5815f84a6096c12b885f124637e40f481df043e2462088c01707d20fac2f68111066a25d2088c0170bc617b40eb8543022216bc015815f0a4e0e7c10882d3078a0b1c23d4211873e0ddc4b4415f80561124221815e825700ac27f85a9021a168426484cd0255075e0eb801700560fa41f385551305075e00b85e907d217b44c34111802e0fa408882b30bd217b44c380170566178c2f4802b05ee13fc27a81110be208441cf90670bda0fa43fb83e9103a16a42d084ff0a921b94331810d053a094c15083e91fc6095c18c8f790c76218441b819903ae210218cc3e90fd108462d483e9021a16841f58979126a25dc18d821085ef005c15985ed0bd2044417b831886370fa41f5825304b6095c42d8df9123d0c6620b841f07d60fa44ba897708f611b456b42f7802e0acc01584f30b5e25a2159d063022300ac27980170b6216b417a831d063218da03ec7890645005e1f3801700fa0fa418d4017822201f400b802b07ce0bd41df8807056613cc1a282c7071e1e1c1cd8ee50aee0bdc181439b805612ec7eb82f70831044600b807d07ce0fac4b583e912e600ac17a83bf06ee0c0a03ec07d08020e7c00b83e91c2a203a03ec3e907d6385440b401780fa005c088854306b63faa088c07d0a86005c1ad802b07d20fac1f389730736044442e83930a4e112417a8302872713c42798f4482230fac1f3897f06b60f941ec8991022212dc82383930a4d04461f583e707d225cc2d28111021a25ec4bf84ff05ea3a4c1df892109e6096429384bf08920c1225fc6210c7d0e6e00b802b07d20f9c1f589730ade0d6c17a8f8709e60efa1cbc0df0af6093203ec01700fa25f401583eb07ce0fa44b9851f06b60bd4181848f061101f670a807c868715bc17985c680fb416c00bc07d002e0d0a1c9c44309a90d0e1f483e706370cd47098980802f005c157c11b0809057e17282e114f504ae15089950a8d01f603e801702463a5c70a812d07ca00ac823835b0256149c1d7877e825701f417a831d058e0abc00b812d07ca00ac823835b0a72171c2bb82f7138e0bd41c783be80fb005c094835b005616fc25f84bb06360e6c1ce82b309e601f42ab82f7068501f62df801702520c6c1ce802b09e6048c1ad8e970a4e00d62248392802f00d400b9061006a156c01540179c2a0bb401a835b005601f400b8637063e12ec25b82af071e04ac0af82f788920afc005842a82bf00ac1d18ff905ca0bda095c4bb00560fa41f3878f1fae11241814017856201f4176803506b600ac0af812b06ae0e3c00b83231c2e0e4e2218342825700ac1ad807d05da057c09543178886149a176c4bf058e0c8a095c03500fa04ac18b8323058e0bb218bc02b096e0c5c7fc834395260b7c53242f7868629ea176c2e5006a0c8c1c9807d00560fa41f282ed131e29ec17b85c685db00d4191839305da01f401583e907ca0bcc2e382f706872b141ae8ae285ef125415884430e2a10aa179c11d08090bb61ad803500fa0ebc095c2b100560fa41f383a30f1e04ac19182c705ee147c215412b8f1e0ac428f8e1680fb00d4015851307d2206c1ad83af005616a41f48e9d0f4e145c40e8fe3018e1fda01ac02b07da0fa41f5807d025616fc25d84c30aba138427a84f3072e0e6418b8121153a2afc526808b06861a2c33c82f305da26a450f8035134a)) (q (ReplayFast.packedGroup 6 0xf5c3b9441b884e0f5c20d44278e560f24396441b87a21e3a169c5650ace15a437542418cb23914330828d00ce04e40e3821d843a045211fc5d1053508ee11f823b04810a8e77882998852106c21384230e1109461148754847b3b043438663053108ee0c7845080cb1c2c11e80650d060cbc2ed406580ca1c2c0a981551dbe072c2d8811b04761cf415182710e6508ee032822f0e1d019611e83e70e1619240a981550bba094431d81db0d1638fc1698edf039616fc25480651dee08ec3ab468b8e1608f4128863b03b6055c0aa8c830472317231dc15102aa1a2c7c5825303661d3a128c70b047a09440ab815302aa3b7c37681cb0b723e943b445db8c92054c0aa86ed0f0109462ee864902ae076c1288e271c7e0b4c3b080df0ef60f2c1e487291fa61e12169c1db1c3909460a8815504a60b4c0d98744847b18ec38586490efa1cfc345879509560fb40ab815302aa3b7c0e586830b7e16e403281231dee09443ad8767047608bc3b9423b8516055c0a9815503b6176c09c8c8318ba313411d8219847a086410d86f68d17054c0aa86ec8d0718ec3858649066e0cc43be4681865a0eaa169c15702aa092412581230b720b4a32ec3a50801194612b829a8c9301d426182d28c771c2c76f85b102aa054c15781ca86370c6c1e2463982ae05541378e80837309f40dc463584fe3bc22bdc04f122d06e60a8815500c206e206fc0df0af515e61c78eda88eb0ab42ba857908e9188e1e783d907aa261210fc21f1d0918865948d3b01d22eba2bdc15702aa15ec12844218842225a307c1ad1de5180669083631a8507162ee81c48023004418e45f989621a0a2f9c2591d0517c61fb83ac8a37018428d42c3858612ba2f2c1270b8d16a665886be8073052401c8eb88b4b052421d848b0c0205722d0c453006905be229816e8b3f048408c81008b1737646bb83631bc915de25b831c8abb01d42cf45558a5e3ba21dbc5c7076e152e27b83568a93359c6e5836f1795151e5e983651b85150639e81d50e6d147e0ec87b28a3709f40824515923a1454425825b124d145612a88f28a27075442145118f72076c3e044d789e60d5a269c5391ff510ce7568433183e10bc60e44d18a22146c21544bf897e133c7cc44bf9ad613346c144bb918e076c473442183b6222a20ccc9320050ff635e840887cb178426e43c5897200421dfc1bb008606ca0cbc23913f2065a1cdcb0d01d22daa1a2c13b1f1d0cb62a08ebe8593107c20b847a8567129431c863481e3032412c80f0854312dc16483228403076c44841e1837e3d9a09ec13d149607840fb89c083c3078452d8ad1027a292c7a18abd0b7a16d408e8125013a03ac1b08101054227ac1008adb0b320e1436c42a1827a292c7a18abd15a20d840f08a5b01d6022405186150daa1f8c0fc8ada83c304f40f98a4a827b04f44f58209027a27ac1968a5b02ce052c148811d024a0a544e0808715a2040407581e1143a3a3c5428a9b13460aa401c85f9068907860b38291052a28dc11c81bf107504f61df8ad1023a16d426f832d14b60e6c50e823902b2077c0b38291024a0a4c14a828f1382085408080eb09fe211c422884910760acc10d813d0bba06fc11982a103c221321dfcad1023a16d426f832d14b60e6c50e82390b7a0a441068adb0b32139c332843f0b0e18b449286c50caa14341ea825e87370cb452d8291052a3a3c54d8ad90876057431586bd13ee2b421a2c03914b90cb610289c1040627ac1038adb0cca18b43628ad909ce1b845684313950a00ea13dc42506ad01a60348418841f0fcc76140699d9e01a2069c41f082e1202034c82901a620841f287fd0fa21f0c10787ad07ae096c034807510160cbc25d8eb30d4a18640b1839b009e06d2034c069039e0ccc25d420f8f861f4409fc061201104c61a28f1a81a701a4069882501ab17b426d40d383b61ff480787d080d3034c3fe827b00d1034e034825309722094261880b0103176c04040698972209403487fd03b603d441480d30f5a01a43fe8eb5097220942ed84c31c3a202a069c4c3101612e441280690ffa03d441487d10bb616e406987ed04ae02060ed903080d301a4732882080d312e441284c3101616e425483f70bb20cb4210813110520efc10783d71e061eb406a8e9905d201a418986870cfe183c363808109a2013c2c48103078a04fc3fe43bf88420fdc12983c50ffa09ee13887d0841f12e441284c310160cb42ec85b1041e0ff435486af0fa2380c33183bf04f61ff21dfc1311052108425c88250b72395475a82570f5a034c3f6427b826220a421084b9104a130c405832d0b623c543d684bb1dfa0202107c137027a1eb474687fc826303d409887ad08420fdc129827b078a1ff2098c7d1026e108425c88250986202c19685d90b7216c438e871b077e0ff43578663041e1ff472a82531cee188c2cb84f5026237f2107c4b9104a130c405832d026e17641df83fd0d52380c21082790102013c10781ba897706340cc86510fd9108625c8419904a076c3fe83e5845e1f0a1e2c8210986202c25c8825065a38a471f86610d5623121dfc5b90b621c7438d8aed0b361454141881307aa1eb21d4c16311e10e6e5648ae50fda206c13389b48327174c32e865f0dbe1b24269854a8197174406583d103250e4e12a8e5f01923bfa1a1c08b20ad) (q (ReplayFast.packedGroup 6 0x4e42e8829f0cc21aac00a87911c2a1e541eb8e86802b174414f865b0da6198432b856907a2032c1da86cd0dd23894703821a80070a8c383800b08a2099c13e830f04a6019400187250ebe397c75286610cb21d9c32b8e451c2a398c3b2863d0769000e2e68065095a0a8c383800b0e061144133827d00ce0c3c129828d02ae054c2b48015000604e472a86610cb2198c72281c700a21cac1f480cd022a1acc0aa80b70a520894391405180ca12b415182530272395432c8e45038e198c33085690b9a019c06480510e3a0194146815702a604543598155016e14a4112875880a3032415182531caa196c36986590c96198432b85690b9a0194256828d07d20f441da86b30dd20aa411d40038b9a019403382a304a60a340a386ff0e4e176c3b8813307d20f4410c861f0cae045407885f3076a0214028821b000619f210dca0d05de163a10cc5690b9a0194256828d0c86193c35b81c71e2e086c12840158b9a019425682a3001609f41298e15002e0054321864f0cc2398c0e38e550ee60cdc10c40158546002c13e8e150d5600543b984271cb90056151800b04fa385400b82531caa005438b421987ce0194033828d054609f413882670e4e0b4c3af85db047a3c5c10c875482ab08742d54017827604cc396400b802e0554402800a802f0a8c00b827f0e920cac00540178546005c13e87491d4e002c197874c802f002c00b832b0e51005e005801706561e1200bc00b08a20cac099806500ce002c00b82a304a60a343b681d5047e1d2433082670ec2032408a80b704820ccc06a877c848317a432c85d100ca055c0a985bf0952089414482410ead055619a800a81bf28243378e0a802b198435583fe80171c1c15182710e1e0a8c005825300ca019c2bd860c80170a8c005801502aa09b413180df04ce1d9a06fc2a304e6037c13882a304ce1d7a06fc2a304a601940ea85dd1c4e38fc75083d707960f54330804f0d0a037c3b0876b0eca1d8c76085e10ade417c174830b06ee0ef206fc0df0c721e4a139c2a304a60194392865d01be09943988727083609da131c26d02aa002c131874d0e4209cc151825300ca0f2c3a3827783aa389a131c26d04c509ce3a280df0e95098e15182630e8909b638382a304e209cc3838155058609dc0a387270dfe09b2161c6350e0d09de03282a304a617742bd8ea084e71c1c00582a304e609fc3cc427380161c1c139877d02aa1cb416187730192019425883ed0546094c11f82770ba219641208288858709c415142738e0e0554005806505460754161827304e21dca161c2a304e21c9a139c707054609c403281d50e0e051c37f863504db03bc3bc4155854609cc18d801500160a8c13682c302aa1e64141874c85870a8c3bc82830e8d09b6032815702a609b413b813b0b9e05543b68755065a17e43b742778546094c032815702a61dcc3be875b0ba20cb414d878b0cc21a14161426d8546094c03282770ee61df42e883ed09620a6c32c873f0a821d9c136874c8a8305440a982890a5a1e5c23c818a84ef0a8c12987a904ee0a8a18dc2a300ca1a2c0ea827784fa1d1a11ec065051a055c0a9832d045a1dbc3bb852b0df20d1200ac00b05460054397823d0c9209dc3a7423d854608f41398774847b1e540aac2a304a61ea200ac00b0f2a0a8c129801502aa1e6c11e87a90ee908f615182790e9d0556151825307ae389c2a0401582aa0a8a005c2a3100e002c3c08015047a05560aa8648847b1e6c39782a3047a1e4406f87690ad2032418d854182aa1dd218dc72f0266019425883ed0546094c146815702a6174411f86610cb2275435980b70a520904112875c847b1cbc11e87750196013c48b874e847b0a8c0aac2710e9d005600586350e9d002e40382a302aa09fc18d82a304a6019400a800b00c61c843a4813302861d1c18482e904790c6e18d870282ab15040aa831b863603520aac15102aa31745fa89031991150622882a30e66099c2a0806500ce1cec3a1873d0af6275a2a0c065037a1502228c2a304e21142403c2a304fa3a9c3a7480586561e022dcc02f1e1106960268499034913562d685b908ea1352401c0730031200604483408ffb108c22d8459006600623fbcc19188626bc61644d189e60ddc736445d88ba40ea156c2ad09a11fb61568eec8ae70ab42b947e9855a383206cc2ad01b102be15680ae8f5b0ab476547a7855a406a085c2ad021514de15685368f4b0ab48214285855a0a123c7c2ad1c2d14861568520833b0ab40ce4789855a37f23c3c2ad1cf91b9e15686e68f070ab4723456b855a15aa3bfc2ad1bfd1c7e1568e0080330ab400c442b855a10aa348c58308111976151863905061c92328c4e71e550a66151829904fe1c7a2f2c1250bc917a62e886508197096c065434b883e0d2a29ac5350d21134e2f4865c87430e8426942a180e60a823bdc43d1edd177e09c85de858f0fbc163460f8086183a39bc01713751c7600b8a308e37005c5354715802e2ac2389c01715551c2e00b8a068e13005c4f346f7802e2682375c01715691b9600b8a988dbb005c55046db802e2ae236cc01715111b1e00b8aa48d5f0ab40de80651d111a4620f8fcc8d1709cc151468784e61d1a341c4390939192603281d503b21dd231dc5e31c81176e3af80c90e4d159e117874688a308bc39944278e4e) (ReplayFast.packedGroup 6 0x14fc2404731801e39aa397c45708b20ebc1d6871f073a0d243fe472d8e5a403412d825511111cb641a9013105d07ae0f5824883db07b4125472b9fa21e1a394c2671d1e0c1a122c24504291c9e38f839889371e1c24d410b8546042c2ac8e7a841f083c0dc433f8f9a1f243e9833f0f3d117e25c845e8e4b13cc10a47239816282c68f470f8e1e1f22390c25911711c5e12a88bc815b029c05680188e1f1f4c12d879e8e0f35241728d388e0734e416d8d2a8dff0b6c60946f99f4611647e382d08b4b0aa42d246e9879a2372367cf1110611ae635c8cdc87ab0f541e988348d9b086c29346b985ba32ba29ec36b0a791ade5bf8c7f06da31ea1e3c3c710c51ace3bf82348d63104c20f85268d1b364416d82e51b3d1a2e75b8c308d0f0b6c6cb4685892e06e233ec0b70f5d19e61708bee8cc732341708c8a8cc310ec75d465d85b632b232cc1290946074232bcef51c21193e1b889fc8937126c215453f9cfe14fa324c43d0882245462546438886164411d4325808a0c9231ec1f3040a026a1e4c98907ae0f24430463985ae2f0a31ac0ab0031183610383868487125c121454f845e22ba0d0c54f008609a40d042438486068a10ec21d1cd917e60f982248a6f008c7024065897206f403282950bce14dc0dc45bb828a08d4111812e8a7b16ec6f8420f841e14f421545e986da2cfa2b9c5731fa9176e5f082e3177d174678089e88b930dbc1b68d768b8f094416745bb86de0db46bf45b998820b8c60c45b398322d9c1b58c3e8b57026c35745398a720b6c1708d1a8b531e9c2cd458f93b6028a2c6c71f1e51093e1278fee8af701e459445678a9e07322afc123023604022a5cfc105c20b9460e4541808612647338f1b05fd14e669482d71a3914a62c18589192d13de7dc8cc889d33734258cdcf09963312254c56b0b29129e6648bf5198a2c4c74880e9092b014c317445d80b20c2402681b488a316bc2df84da884f10ec0ae862b0d7a109c63a8f5f18dd109e21d89ab0b0636a462a88fd1989037e6198c2b185e2fa461c83b301bd014e30a860700a5106e7a5815a882316242c38dd687ff0ccc19588ca87f31564240823508ae3e7a1fac7c703a203544574299873e0a621f9c9e509390fc6717869087df13347db43cb88f20f0e269895e877714e406143b7885612cc26d43b5892a0bfa1a9c3bb0bc90ce62c4840885671234159432f986e30cc2c48c0881df0ccc07740df886e160c06f431b8ae60f0a185c4370b0616a43484247848e06a2178ce7106b10bbe148847503710ba627289e2829730045f98bff17ca2fec5fb814b000310dc24582a90766139435884110cf21a3400040db81b6035c00c42d3896e3f9a161c32b0666224a14fc2d71a550a66201840102323c8a146c4ad03b22442144c07b1a8109de3f48ad4833f067c06d8eaf039d05561ec815484e71abc0e9402d805a00a4097426d86f627f2131d02d0a4d027e04f85b884a3027c22e4241813e0eda11fc09f0a9508f604f84a68477027c81c4041813e010210ec09f09ed086e04f90468433027c7ad4211813e23e20f4c09f09d1071e04f855e820f027c083408d813e02320dcc09f0b8d04be04f812e82ab172c2c6411f813e16e4167409f813e084208ac187107d037603088ae8193116c23f409f87de0fcc06e81c7022a27b40dc811f013e0554539844101920d6c50041b981ba047c04f80c906f607a40dc8a8c823f0374064811f06f6272208fc0dd07de0fcc08f81c78ab60eb208fc43501920d6c5008a7281bb037408f815503730b6c55340dd823e07a40aa8a8c80030bc400080dc82ab0fbc1f985630759051e0ae862d0c561b1435e81278a1a103c35c411f813e27442dd85b307de0fd42ca895f157628cc55b85830996209a08ac20b040616ec09385b30b32047c104810107de0fc441140f18ab2120a065c00515b9032606580c90b7616cc103859a819716cc2dd85950193032407880cb10b103c61f783f10c4603c41e383cd10cd03c61f883ef0c46218c1e9885e819703241f783f10196215442b40cb87de0fc41eb83d112d9032606582070191032e48480c903e6080c06580e315be270c4f68a4f06da10fc75140cb840a032608f812707e2040c03080c90196033446c83c911a103361e983c711bd032e093811f0206018406583ef07e60fc446d88dd0672234a065c0cb023e049c08083531545032e064811f024e04041a983ef0196033452c814701e204544b8414787de0fc44c281158b0e083456640f187de0fd41e680ef8656258a066c0c901960fbc1f983f107ea0cac4ab8a5712a5032e1fa80cb078e0f24197894e81970fc41fa832f128d03262dd85b30b3502de4d987a104ae1e8a042c455088a3fd41678fe11501019e27384370b0a123428686cf1c1e191c0cb4051831217f200ac08906ca0aaa005c43d06d2160c4f782a480070a643818065000607542b3806503aa00540ec800b0546051c13882670c921bfc393875f096e03543b98017866603ba00ac2a304fa1a1c151400380160a8c129870708a2000c25b8e1301aa06e448b85c9009e00543938773084e099c19983f90ebd005600b80650546094c14f8ea10cc2014400a826706661d9a028c3330e59005630f82a304a60324789871680071144383800b061e0a8c129827d04ce000c3ba872f0ed2))))) (q (q (q (ReplayFast.packedGroup 6 0x33dc16d8cf91a1e22862b186fa913f0b94683489b891a122c63847fd89923eda329cfdd07c90a0e141865300c2408410981048ca7018432940cf8246033c3fe467d887619f244bcea7115d1e9e501815c8c133cec30489aa8ec3087c3cf46cd820a1d843cf45df888606e43d386cc8b4f167477985a68327076c0c985de8b1f139c043858e89bf046c26f4837887e20da2dfc1af1416060a131c44304c50f561ea85be912b0d740a7476988561da4579489386560cd446647338a921cca1d2c3a504691dfe091877e9117160c28489e50ced222671e8ca4910b0b8c652487d91aa11b446b476190fa3c343b0487d97622cb40748d468b47168c7ec486985ca0b6c6cd464985ca0b6c6d045e59baa0b746c9457d85ba32a2036c06d003105860b08db88a53161c2948ce688c3337c2c28ce088331c84464439da0be0ed42ca424788322402024c2cb1fea118402485e5092e091a06cc0d90af9083e3248e5282a7054c018801883db083c1ce408f811e07b2410c2d717811fd66ad8f2f12191f765f48be7037e2fd23d1c435086210bc625419388da064a14ec87f1136221414e889283db07b421543e381d20f8a3bfc129013601ba111c0030efe088c112434980260d24393417182e23ba237fc7c7115e0a540dc40638006006437f806280ef00fc03b413982721e8a3d6c7dd064e140c2e143d587aa1fd444f474d968a01e4665472f80f22bf2386c82100fe214a37fc7ad0135051e2c281468abb1bfc7c0431f8aba0c7a321c0030e99108e211872e8b97172c38643f988860fe21e3c5930c8500061af8000828f10dc0a34097936e0f1c04b486780c23f3a3b1c867066e21a2310cb0316ae0d9c5a345af8c421d8a107c5af041d218e28188a090c30cd428a485f88da373242ec36d1ba90a261448b328a9b076c2a6475d8eba33120bec3211f4605f242dc2db1969216666585871989215e1728cbc863f0c7418f802908c51abe5c982dd170d1886357862090ab0804451485380f62c62426cccd17220d9c670484b97ae37941b38dd8909305cc29048478b5a3daa422cccb198a0d7c66048439b8a372c1af8dba9083282c5fa483f9a3a282c60447338e6630c241dc4e7106f3d240ae4833a06e32d2418c3691415203e5af8a0b1709202e40582e1101d206e40b900a859b1bf440d42a9a06a01c403a82cc83df0aa40f781ca9037206c82784131f5520b61cf8eee815303e405447ed8312120a2bdc57b0fd916ae1a685aa8d5f03ac0768afc87ab0f542df434d85520d340e5c6af0395209640d8fa29043331403c8b3e903b26340ed894480b7408c1b0902680ab015402d8018902f205c7d1417d863e0c74039817c8e870e3c1aa4223805a088c3a1481b8dfa413c15490290395205e11489968b57072c09181290b55204e35781ce901f0b946c248038b0e075a037c06f1005202e7b88dd4900f35ac6df83631ba920160de80348d031a0411a47558efe0892392c0e716a516de39285b70ea91b3e45288a28b171b3c2c54755a0963082392cc471876306a300c6011aa51b3e36783690e491b3e3aa8d7a8b7f1b3c44a43cd9b7a37441b18d68812f219c1e6885e8097025c02545b786d20d7461e420f8b6e16fc2e0820e8e4b0d7c6b843578fae1c941ab47f587b220ca2a2c5d51ef617542a2476f8ede0ac23f7c09f025e047c03780188af701fc2bd42858bc20a1426d47ed961e01ec64645a98bc216a23f4cf9308111f362048e2f1d211ea60048f888dff0b8437f468386d2160c34147a1827231aa2d4c0030b511e6e3d38e3084830e441204799992e32542c18c90864b00fc19246838d060a92395c0030e551e5e57b807b17151a16507868515e502a605480f7013e0062341ce1f0d051e5626982be8f27086c18b479189721d2a14fc29f1a3d1e3e3dc81d50f65009e02f80268f17111479343f188760fc40ae4789a04a0432185c35f061519f679f815c816f02dc33e87ff04aa1fba2ffc3b30bfd1e1619180731d3d1e0616e8c248efb02c41c44779808a0ed202ec05d003118d622280c88a1f001c15f408d811a3f3a284c50f08161422059c0b30c691dde2229016878f188c1e983c68eeb03a4029477386de30e21c6c26707191dc613f901c8663298419b833112c519461b686508dcf0484373476f8b2208623b6c4c917291d9e661876719ad1dae6928d270b0634823b4c57104311d965c2835d1719147e28f87c084df06d40dd826f1d1d1d265f187650e9109ee13d82fe8ecf132466c45eb8bd63c523b2cbe31b1e0dac6f747639a762cfc0738bcc8aab15547804761969a039c5eb475f84e206ea122c4971de609140d3475d97160db4665475b91a60cdc46a47578eae3a3a3acc0e700a51d5e1cb89e88e531ca40da475586ba376a3a7c78f06451d363c481d08e973bec29047499b0a0db46be4747840e06ea2ffc6ad0bfe282237ac27104691b9e08c80fc87930fdc1e442ef8bce0bba146c335051916367f2858c8aeb10ec4d543a19dbe1fb20cec00303390aa600186e683db15d40f6419f83563fa209bc1370de901b6036819e817f02fc1d04039855200e2142c2a305091d161b98f468e8701dc097473f9aee35ec1b68bba8e7b323c66c8c8519b6019c62f449b8006126a394c72903751cee44581d510f91cce5058d668b9f1fd42e789448a7f) (ReplayFast.packedGroup 6 0x1c0a019c5d11659009618684470312080c0fa820b13fa167441e8051022e04840298ebd0b92080c08b80531d7a048c09080250312054411585630aa21c0c39680db05de117c0194053824a048c0908025088e06240a88635090611fc7d08033038e036c06c405184060c344fe883d041616740128447031207d4104805100a618d47d784831f42101c80c811b03a222041e9821f1069014e3ca8a450bda031c20283a5023214fa028c203061a002c1058051098e09340298d2d05b634ea029c9fd06b60cc407480530d820a243488d3f05b634ba198cb2d16662cc4327830b1655093602884c704060c344fe883d041616742238189001607d4198824d0ea2213c3a9c2311fbe1a823a8cb450ea22d0a126c20303ea043c126433181ce20d403d8753066237423a9c7510b0e373a3a8c9fd06b6161421b84090d821afc3ac86c50a1a26b42738b230c9e2c92124c58508122794284405184060c344fe883d0416167402881891f5e120c11882488e9310dc445424984061c0c396820303ea082c1048249033222041e9821f0ec6330a214c2fb085210aa23ac47504991ab62b18d5a8bfb16146bd45d196a216145a744df89be190a2e4c53f046911ae425836d06c2376a234c73f0b920dac6f241278b0a10dc0934019810600621f9c0e714490ace2c38bde8017082400582b317c20b945e842b38412002c5ed88a30016082415943118ac61fb2159cbd105b62f0a0cac2e11041002e0ca82b500160c320cac1950412002c5808209032a002c57d820b10622bdc5818afd099a0c2c3278afe832f399c0d283970ba10656104807b00f22e2a033c1891d9900f62c28437091a26ac35d8e0f0c8e065a005c00b04160824418803d0b0a080c2ce806703560acc0ca848b171213641888bc4832b019c15981ab0406082c2ce8209106200f42c281f5032a139c5c084d917420c4626688e8832b082c1048831086e00f42c284a50d7e1b1403382b3040616740d587530ea214347158507032a11ac3a442b3831239320cac05109b223a42348f971725019e105800b041220c401e81f500ce0d6c4fe8194832f139c0cb41958b0a10dc0ca8311056608e45cd836917450c465db8369178d06565be836916ed019e101820b0b3a002c1048831007a16140fa819507e617f4033840916e62e7c5d086bb1c1e19bc53686ad141a2db40de83111f462e72033c58509ce019c0b2848b16f117f61058209106200f42c281630312136447443f3832a13345bd80671741002e1058209106207d4180800b17462e6c1b488250bf9002e1058301041220c40058fbf07e60da41708bcc87e701fc5dc400b8406082c2ce830100160824418803d0b0a236403383f303562ddc16f8b7a8017082c1048831007a161421b81f506b60c042fe882509ce143436886bd081213245e6800b177120965cd82df174117f61058209106207d41f98ba517462e6c5d081891c9a2e045b984cd091a1a0a1f9c20b041220c401e8585086e139c033850d0da21af420483f317ba002c5de43f3831239345b884cd16f5065641d8b8082cb10dc1f9850c807b21541018209007a2eb4105883103ea2e6427383011752002c5d9403d8412080c42a820b106210dc24585fd02c605940d58b8316ea00f45d784cd09421aec707866f032a28340df831116de20945d545fd8412080c42a801d10c617f47278ba905c62ed2431c203041206245da82e5175d2156104820315f201ec5d7483b80ce2dc22b5c56b0b3517d60b1872c884310844318854881b10ec7a942c58c4e18b42fa86c5058a1034370453b887238921a4c009069110a6214853a83d717b470940d781ae07aa054c01b01510906120821c8edf164c3b74789887e20ea29dc41f0a75192622c87888bcb19242f248d7984e0b9416e8c228c43188446b883106c22d2a46bc35f06da2bfa427c333109d147e26c851e90cb3ba42328f008193111c0644851a0b2257a418cb9700fe2f4a3ccc1bd102d1d862da85c509b90e6e1cd8c448ae704143b0453b8a7615ca374c5af0f3d03fe091811b01fd16fe058837d1dc2011418143c9879221922cccd7f05ae3672294cc6d05ae319a230ce331dc10f4e3cc852908c10cc62c48dd685e73244643823918c10b562a68850825b0bcc096418386c6282a096c04f025a06bc106820903060b54521883114710b56102820d06622ba4104804f025a06bc2df835b06c604f456083af074e0e3c2b182d486630a3c14a86e9025a06bc0278209030616d410685bd0b3214cc19383d3141504b617986e9052a0a3c46b8881041a0c0452185bd0b8a04b42da8595147e28bc31b8a390b060cc246bc2f3046604f41be83ae85e716d417946e98b8a16d426d42d5951e0b5457040cd819a1ba447248d580c2401a468c0eb06d63b12466c37b207d232e7fc844309e61e1a464cb8f06d63352463c2a91e01231602781ba84eb09d411a418588920dec24740c9830a032245ec1870c6922e622c88ab88863d62452c0e70f3d227e683889f05ca345a44fcd07114a227c5028d0e913f341c452889f06b6341c81f88aa913f227c64448ab80f62c9a44fc89f180a22ac5058cf691572e9c44f8c051a0e22ac67d83ef1a3122ae44f8c051a323a443178301164e1dd468948a585c233da451c44703121164455489f9a0e227c68b818905c2)) (q (ReplayFast.packedGroup 6 0x266406c811d024a04040dd810681b7036401c8a4300760a4408e8125051e036c2ac8207144a040441c813d119a06ea06dc13d02ce28f422789d9086a03644d88039148607e451181e30c5217dc23786270c66021c01d8169051e06142ad818b1332294c3a0888f029a121201cc9d901b226c421f8039147a078c31686c501b628d47a18a2309ce0384285836d147103862a181670072038206dc9d9007228f406c89b103c618bc30a86270d1213941b381d7100238641e88a388073276406c89b1087e00e45118f43143228d201cc9d901b226c421f8087007228d41b38f32807304f44ec86650c4e00ec222843f05220a541b8903f057e266400280391e6228ac5148e8f054e053450a40d993b2036c06c80fd82ce03860b48293051e062c11a40db83ee288c01d85431db2290c3c48a3f0b0628e206cc03b140a04f201dc0d9035e00ec16f8a2e81b30364005829505220384747828f01b622bc0dd8205024d038600585bd0b6a170414780db036a1bfa06dc03b08ce1d8201dc0e10076042c06d80fd009e04b418940fd801606ea06dc10b01b2002c0d840d9809e036a01dc0d901c206bc148811d024a0a545128a151d1e28ac01d8a0f034628fc4cc84870872040c07e810782ca1e7a081c291051e08244ec87a71d2a096c390403b807604b410481ba8077002c462803a81b3002c08180d9031a03840b38291023a049414a828f0076013c07e81b10f3e05940df88a711520954531410381b20634070812d001606c451f812d02ce0a4408e8125052a0a3c0df88a71152298c12a81030f3d03660c680e10b7a16d40e6812d036e036410981ff0b2e041c5128a43007a288a083c0e102ce0a4414a828f037e22a445388b304ae041a06cc0e1031a073409681b7013a06bc0b38291052a07840df88a701b205e44ce823913350366148829502ce06fc453828f115210e406c815113ba095c30441e1835e276406c8998839b063407081af023a049400581b30076013c07e879f02a205961f989b082a3059c1488295051e06fc0f088a9114e383c12a862720aa2772083c10714bd038610280e10016042c01d804f05220a540da8e8f024f0c1401d410b8b8a16d414a828f09b622ba083c295051e06247ab40e1840a26c40d7800b13b23da451c40d9888205743178617054a18ac35e86070c4e383c06c8f3a81b704b4005803a81b304cc7118f670cd63cec4d583d90b9a17cc30e8f1e81ab0e3c7b140a3963a01ec664408f98ee36b427b8dcf0bfe3702032c07900fe2d0a029c28b0a5a1ad2028c4531389009626584c9198900763a6807b00fe2c7a005c00b03ea082c029889f010e0144012801d00ca37546b78dd713fa0d6c05186110d7a1d341808ccb1e7a36ba032c00b03ea082c029889f010e0144012801d04060b946c28d571be627f41ad80a30c221af467287f3081216246f74053804a002c0fa80530862019404789fd06b603542c289f50b1e0b9467e864f19fd0356101808f13fa0d6c005806500a610c401281f501aa160c2c782e519d10356101805305ca34ea047c01d040624fc005806500a610c4028802503ea16140478ced0b1e0db46b4408f85ca014a032c06500a6080c10582e51a7e10446e7406580a6014403282e51ad90196029802513fa0d6c00581f50862163c1728d0480a700740298dd300fe338a029c01d00a2002c029835b06da27f46be4053801610dc0288025003a080c0fa820b00a6163c2c1804880a710dc6798ceb0b0a27d4684864f1a150146012801d001607d40288e1b0cda182c71b82e305c2340a028c20b003a0ad44054025803a082c012880b00a607d4101800b003a0094028836f1c3619a433386c50d7a273c67581271a29014e01282e300a1009600e800b040627f41ad8065004a0074005820303ea082c180808f01aa03ac6ab8ceb1aaa091c0298d3681ab33746888def1b6e37b402484cd09ce122c0b2408f9a7a03ac6e6406593fa002c101820905ca023c0328d3f01d6373a032c35b003a002c10181f5041601946988d3b19d2350412380538916014a032c42f01d637446808cc509960192047c3010b5d01962c284e70a1a0ff436840538b06139c0b2405180a2002c075801d1afa03ac1728d6880a30074101893e8093353c6f785851bd9009601280eb01d22cba012c7251a9d007600e820300a60624223802508b2120408585510bce08c445181f50416054406a80510efa1cb414884d508ea0bbc047810700ca23d4395804880a3111c22c84810216054406c8e6b00a200141838e4f1c960184047872c81b3111c3c68480803b007406ac9fd0312111c01284590902014c2f388a3041608240a883b708b204f41c284f9068e23d4165405188b239ac086800d001e0eec214827a803b0c341048203041600944518d4d0312111c22c8481045614bc02985e7046207d40a8801d1c96392402c8c8f00a2384c376808f0b1a39ac086873b027a003c1c18a4501c205143f74053804a1164223818908fd01460308318804b06240288f7f00a2062422380251c96080c0fa820b0412120c7d080c90ac60734440873d06b627f471c40518312111c0128e4900b2007410181f502a201442b180d3090239fc3c384570eaa035411a85631d7a046c2114051804a06242238e491c9607d4101810f04960a143a980610bea) (q (ReplayFast.packedGroup 6 0x8fe1c783aa8407080c36c414182822a5a10fc02f001e006c07b80f9043d080e36380e90406084e00f816901b1080e16b871a81d303a439b820d01b103a637b80e907d20f9c375871306d6084c15240e98dee036438d8ed90892080c39b8715047e27f415f870900120b7436386d901aa1b74389836101d20fa41f383dd0d3e18c474886ea847f03641f483e706b60ddc389905d0db9080e06c871b08923b6437b87370e3a1c4c37580e904860914101847b08b2116c36c870b047e19c430181d902d909162ac80d884871bac38980d9098e1564101c0d908920fa41f3820307ba0f7c1ad83610afe09067a386dc8407036422486970d361a2435f820308121b742bf812a84070d8419e414f808e0eba06cc6db0dd61c4c10180d90e362b2c34d8669029e386c38482090e6d036606c86f70e26080c37586db06022bac37242038dd61b6c2c1843701b21bdc1b4836d0e361b1c39b8a050e2a0c0437282eb09961c7206cc6db0dd6090436e87130b06080c38d80d90e12193c36340d981b21cdc1b680e9092a199206cc6c70b06080c38d82410dba0de412180d90db1090e2c182030e361b1c50282dd0e2909064f08712847f0fb41f58fba842719a407489f284070fa41f3877b06d21a620e3c1630365069e1e284da831f002c0c54151801623aa099c20b11d604ca084c8cd0801011e4b0804706f6156c0c281690756001c28b82070212000c2f18405022e046c0a881ef0bc618ec120859a82a30e3c2b5867b04260bb4120404782a21904023835b0212050c2f18405023616540c78e8b1e4e0fd40c0418f831e2bb42f184050236011c1ad81090646143c1ce418f808e0d6c0848f270bc6101408d81510c82011c1ad8143061216742ca860f207e407c0ba8181909a063c5c6835f106105d63e381cf115d0546023835b0212178c82f8aed14a207fa026c17502a1011e023824d0c8204240a1804d09a63c9c81582330301013600585e3080a046c2008047049a096c320810900063b4c0a1857f0b3a417c2ca8aed095209ac2b6804d048622bc0d387a90602071c23282030496091411f8bfd19ca075c667423f85b208fa122cbf50d9632da11fccab17e2075c65a420386e207fa0e3c18b04e9069e0a18047049a19042f18109000612a4202811b0b3a1654135856d009a090c4578ed30f3e069c23286b9040a0a1471686af01d20b6458841a783161ec2026c1a70c1e01341844047848a178c0e381090006178c23d82c908b2011c0f7c2af0e9d011e084847b08b2116c22685e303de15bc16482f70c82000c7698143008e1ea411f859d091e0c047f9803f05320fd410183590296224c144cccb084e3322023c10908f6116c2f181ef0ade19040a18309076a10040238a0507ea002c4498285894e2e2a12dc64104521ec2126caed07c9092e6688bff03ae339a122c5e315da136a121c4c1039d05e6235884b10620d7c5ea4109889209340bc84490b3a09fc22284d9057204240c0c87110ea0cd43ae41098452104c22284490572112c26c81790486167413f8aed057a3b4c122879f0212092c11986b90d5e38b4074887d06da2c7a084c413088a112415c844b09b205e41218ed3057a2bb42ce827f048a178c82f810903160604119800f03fe096a122c7a9139a204c0c0818a8487167413f85e30b2a2bb482f8ed30c1e090c1228ef3002607fc119825b8f3e1ae43578e2d031e21f20bcc4490b3a09fc22284d90bc61654576905f08960af415c842d1da6050c2bf88af2056092c10281790c1e3bcc00981ff00f218820bcc8af1efa1e7c40987a9046612ec142825b0d8618c40ae817907350a1603c8fb484b726ac204846d0d6d063e426836106da334a084c24b088a13642f184490b2a15c42b2859d04a6417c22582b91da6050c2bf827f115e09443cf887310da21ac437887110ea0f3c2568109066a14c45fd818f1d29094640b818a849b08142ce424b8bc611242ca85710b3a112c15c841508263b4c166824b1c6609fc0d3424b859a09162b8827f048a399c0068321059d09061da8308807300e42ef423f80721da2046c0390119088e01c8222815300e4054423d8072090211dc0390edd08e601c8792843f00e43f7421d8072087210dc039078d086601c85ba842b00e42e3402d807200b208fc039023d084e01c825083ff00e411f41f5807208f20f7c0390475010601c804083d300e410d41e1807207a20e6c0390f0506e601c81b8825f00e409741cb807217842b78218838f158c20041bf89b211e43dc409f807203dc05680f9013d06de6e28db11bc630fc1f78cd4836334ec69a8d51181a0fbc64841af81a60c5a0d1c11d1922322c7b48bec812f025c787862312de0f5c4b6410b86d6042a0bcc7d108da1f3a0b4c37b1d51059e5798f7282cb0ccc19a889c82a34124321414d8f3e1c5c20c413d8072071a09cc849074104ce76c82070d9904b611c843b0b120702093c00b0429049625b8f010f0904765d7807f1705042e1b488308033139c00c81e4820f06640f74103896e19242bb40fd998a03f4664410186e2330a07ec583087e13fc7488e950c5a103c362875d0a19038627283670112127a06dc1730395036679384171cdd00ee0998138807300e414782950b8a16d426d80948073002c06d80390a8603f201cc13d0072290c01d88cd040e) (ReplayFast.packedGroup 6 0x39600e818900ca083c02d84c701ca1b0c318815d02cf01fc60a40e59c461024634858318cd0196103847900b60f1400e818908ee11cc00184c70b521d140b3835b06fe039421d815d0c561af4250848700c9039660d8b61180e305c2c480eb0112102450886c080cb1464215405b803a062423b847908e6131c6508bef0876087411c8a9102ba12343158c5b0d7a10242c48c8b035a2abc5c28bef0876328400184c70c4e18ac32386890d7a079c24e857f0e8a07f402d8c9d190233bc07283d100c9079e5c2840f090e10ac57984f509e608dc6408cef03cd08e65f784c707e2329a10ec01d061907fe2f681fe842b059c10385a8833f18b420785fa82cf11e40b34181812607fa06cc5830b12349a052cd6f05b6358203ec07d075901965548ec517dd0076032801d014a062418080d9098e01fc61980e39f6e36a206cc4c717f63edc65d40a5803a1c3201cc47708f2000c01c85e11e8d028e0e783ae80cb00746e7807f19bd0076502801d01b2019423b848f06e20294051818901c503d634482e881c70db427f818100fe37040888c36814b11dc032848f06e20c0408783bd0006007427f879b03d6208c23b8065091e0dc400f8a05060208f2051c01d0b0601940878451009e036400184ff0f3611e405180c71d4e0b1c3ff87af105220343ef85d701d60cac75040a3803a03641b68583000613fc3cd80ef086e11dc032848f06e2043c1808473098e028c2438425093a126c36086c30d7e185431886c50cca32640528c2f01c6067a051c47308ee0194247801d01b2160c00184ff0f3603bc1b88301098e10ac27084370b060db437086d50da2185435e80a1093a02242458da480cb007406c836d000613fc3cd80650b06028c1b888148147007403284c7061603d2032c065014503d626380d9003a0db410a81890471036650280d906e240fc07a40d9803a281426380d906b60874180824500fe2f241858bd0848b2e2c5c68b951712160c21b848b076612743608333153d087650280f58f2e01fc39740d988ee11e481f82bf000a001c10e80d8803b11dc122903f057e0014003801d01ea087423c80d981b2136a122c37b0496091412681891801093603f81891871092e180801c848b05641b8837b140a09140c0807f1bad09161bd84c7048a3edc65f424580fe2a442458dae847b015c001810312921c7c091855f0c7a01ba10ec479096e3c2c18484911a460eaa0ffc23d043a07fc18d839106a503d623b8371057e002423c8473000613444658f470722178407a856a830333440c08b9519ce04445ff423997ee01e458542158cca18ac35e8111042a01e43488cd0842b199431686c51692160c370840f0cf90446332862f0c2a189c34481d702220f4470c4213842608543d0832b066622fc0f588c2842b0cac19988cf03d6238a109c32b066622d40f588b6839f17b40d341c18b7e11820dcc47908ee41120c8c6871b9105ce1808d5a829b11e418b84ef0006003401c85ed02e60ad400ac47908863d1c18b84e109de000c00680390bda00540c8814d193a40fc03d8b14832311e41d78b8e829b05347aa41739f5224c20a6c15b08f20c5c2778003001a00e42f684c7029a0ebc66c414d887618ac35e868901120c5c270840902e62aa41a083d1029905ce1b0814d9f52335200ac18919822e2c6648e910c4e1a2400a8c9b207e33141b084a6802b00541c58212801b11e418b84f109c2110c7a38b69031216c41e284b7097205cc103820d045e0eac1c5814d0cc6244c10a800d0346064482a82e10c4e33040dc8b8a832332946408c9d087610340c88c5b046e3ff20dcc6890029068e33c8bf4829b0c5c2788a8708862da446681bb020a3db40a6857a82e712dc23c83c508863d1c4878cad05b6330a0b3c23901b317b41d7405d80ba0a0c3d8405381b2014a096c0d90b9503d62c9859103710176829852501ea01741f282810b51017676990530506092c12282811cc2038c12681f9001608342af805d097a22bc79b812d02ce2304469875b038904b60968ca482cf3d944644063972a0dac66f405da0a608341418ed30496061c02e87cb00c6176c7b2836b1bc5018e122828320a6398412680e30afe03d4140824b03f208342af818700ba3b4c3e5806315e6121c0058433094a1b0c318815d1eca16ca031c00b0866073c0ba881703461abc1b58bfb05e6070202ec1870502414c106855f001607e47308283049a092c122800301c6018c0b3812d00863cdc0b9805c825b05d462d81a319022fbc0968ca082cf0a042af82831cc232946bf8bbf205605d41b08e671aea3ffc1ab40638502414c106859f0a3a07e476982830012004c007806302ce0ebc6bc41678502414c106855f0a46145c14180031cc2096c215816708ca05d4482425b801610cc769857f090e1294361863102ba307460c82dd0ff2304a126d05303f23f4a125c24520a6148c24742458502414c106810481eb0a0407a424386660cd447042418b52194a02dc05b0eca408a109c3a71985080e39f846902162f5a0f4cb4109962d0a074c44303d210aa06cc0d901d2084c10186c7119a1c6a101c6c70e26090c109820308b2036415884430aae11ec38e81a7141617841ad835d0481090e109820301b2116415881890e11084e38a86c704260b8c38d40d586e60352109c21301d1)))) (q (q (ReplayFast.packedGroup 6 0xc0416d801d0152003423d84591852362c1f78cb48153120c37d84c718523edc6c5401d81460b6c81f84450602007c11984d30ac615446cc8777003a044c16140a58146111405280a8816f0b4c18e40a985b637ac4508da2814b0034119847b08b20b6c6d140a380160c046d78dd1207e029461c8dd7087607cc44f815d06b6189c3448a210146370a052cdd7001630e46a083011ba23d746d740a386e2372a04bcc011416329a046c70f075202da042c45900ed00060a4800080ef22ac00682b080cb031c4af406385c2029201ccdcf0b0a3742019c0c7065600be49781db12cd00a60148076803b000c3c384b71cd600bc042401589b200360c480630072003400e80151262081410682410fa601e40194063803a005402dc205037500e600e8039036a06ec23c80150f16018c1e28023037202ac13383a1123500e623c8015001a1e2c5228063078a000c1c0879b06b6008c1bc80390372119c26380ab01620e843cf88b1115a1f4c1eb81371bc630fc5678de51bb21a9c3518a911d22160428086df0d26122c2448627025a1a54344852b067500e62f78479034e00540c48062803b08bc00a820900c611e40e7801d00c2051402c83c5002a006c006847708e6000c01c835b00b60de41c08301021e1144393864901ca082400184c703ee13f4215848715221a2a02dc209098e025c7d3820d040a282c39185fd0f9900e600680150412018423984c70f160234106803901462b4c0b94039802a006c0308a970f1600342c5401d802a0824239800d08f2018c1e281cf003a1e2c181801b000601140b98ee1043e2b4c07c81cd05a100761048003098e0d6c00e80a3008a05cc0548ee0803b082400d84c706f20e041808451003a044c16583ff0322016c61840158312005401c80c308f20f1423b8473001a033462c82bb08a2131c1808113029a0b2c0c88fb700c9053615d84510006131c00e83470856121c54880e48227000c31b8103069201ba066c00d186201fc00a40c3831200e423b8473001a0d6c00184c7012e0e2428c842b090e2a444d38c18812f310c5058d7880b72a442458db507e236c201cc4770186123c02d801508f2069c2f08189039e003401c87cb00c20c0c17a80971aee282c61f403988ee030c247805b002a11e40d385e1039e033418182f5012e00e2066c0c300b6005423c81a70bc2043c0e780610c4a033401cc4770186123c00a845108f20f140068bd71aee080c1b280391bb1030e00a800d18b1016e00a800d08e6016c1658c59001a410202dc01508f211440c481cf078a11dc239800d0006030c01c8c59091e016c215873307fe016402f8ad5111a0bec181405b86960d4402d83ff0e65016e02c827b0605007600180c30e4e0be400e40158312003466c84c717f2016c263800d19b2044c0a68bf9162e3a4431586bd081215fc31782b5171e00541ad877519a9053666c8bf90876131c1808a951971047e21d86650b063cfa089c00d19b2062464f8bf908820034263815d141618ac1ad8e390d7a13ac0a640e580fe3722051c7f71416358c7db8d7880cb369c32482db1b1100761ca801d0731018e00684c719b22fe44988ed900b7336c1f88cd4803b048408c81291292047a006c0a3003a016c23c8065001a282c1ad8063078a0852006c065003a016c2638a0b0f9a0d6c2bf800d0429019602d80e508720624051801d08ee11e42398003098e11440328b65134e121c2158113078a146410a4113803a07e4051805b03122fac5fd8b5f010e23441038bec81cb06247bb805a8147083400e4065803a11e400188cb06e600e200ec18900b601947bb84c7003a062402d80650146059c0728479041e044c33386bd0d223e12089c2b70ef60d6c2db81131851059e16b805a81cb131c0c4805b00ca028c0728479039d03965ff8c010d22387c3bd40a380ca016c0c482e11865019602d8a0b00ca007402d847901463efa032c06500b6415431586bd0c5e185c00e8479098e03945058691112a028c1ad8833047e334a072c05b08f2039467080a394160d6c05140e5803a0624263805b20aa18ac35e80650a76083c23b847908e6000c5058e23081212841ad8585090e0ebc1d58205085607ac63186011a6a0d3c4f4406580b611dc23c847300ca039466f8bdf1be20f140b381831bb9039602d90550c5e185c3bd80e482cf000c1ba809303fe0eba072c06500b611dc23c84730006339c41883c514160d6c1ae83af1bbe17b40c0406580b6007429e8a0a80b7016c00e8065177e11e465281cf0312307c1d783ad06b60e2c07283731aea02240b3840b05561a3c318815a82cf007402d8479194a073c1d780e506e635d41d6838b06b6062460f815d0c4e1a240fc8f2d19e9039623c801d00b632940e783af075a01941c3838f01b3357c16d8d6c80cb00740c4805b183e11e465281cf1afe0ebc1d6820d06b60dd41c5820f1b0e35d40ae86270c5a1a243628f2d0fc633d40fd8d2480b700740c48479098e016c0e78065041e03941d7837502ce057431586bd040a03620b3c4c7183630841858c1681cb039400e818900ca083c23c805b039e11dc23984c708ce0c0c0d3830d1cea17bc270816702ba18b431586c50d7a036412981ad034a079c109817107fd079e5dc8d6f0dc235a206cc40901b236047108d2082cf007402d818902cd) (q (ReplayFast.packedGroup 6 0xb603085be805301842df80fb00360a8c0d080a7034a00b403080fb1cca064c10482a301ee03e400d812f008201bc04f8029112e062c81f8912805b03ec73283a303ee0a8c07b80f9046a1a04062802d008202b20d2c0fb003603dc0c982a301f20ebc2b085631d1a015c38f812f09b2037409e80730159068602b871e8327006c07d82a301ee03e402b871f0f4a04ba0c8cf0711760fea0c1c5dd0b9d0606102860c82230d7c0884125801a049206dc43b1c45033e00280da802704840674007800e004a0a3c37b028d05ce023830c82e320b41c440d1866a064a067c0d1019d05be19a83c882cf0cd404141578f8211b43e1414f84e21ec20a6c58319a9004e009804304e5052e21f843b1bad0526627816f1ab104f64af80828273124c24b813c826704cc010c0210036016a099c20500363ecc3d88233078a003426e85e10bda08bc19f883d04660f1400684dd0bda16b40f08c58822b1ecc25787ba820f16c42624103837615ca07ec1050dd102862c183b107b5023e22180648107020c661408980620452041c00b0142332c09c80a11996156c04483730106023c00680e7a07e041a050c0a101fa2fd2050c0a101120dd404789fd1945023e0418089031615e404740a1940a02241ba856307560e3c48940838112020c1ad80a101ce040c0998a050eb904ce044808306b6028405a89128207155c03b81af09ae072c24140e78112020c1ad80a10012024c79c902e816b11641c78f310596003c736841709f2034c16981f48143020c050808f0eba022406a800902d2328a050c0a100463142050c20d1996331c0508bf5086a0224049808306b608140fb80b5191a320c02e81e309ce18b436280e710b2141a073c5030f890286044864f18a1023e2be8cc68107020c5c5808f1946008c04483750126083410280b5191a017442c8898811f020c5c58a050112158c48980d31cdd020e044808f0c2602840438c830106331c65182dd06e21d0c654408381ce022404786130142021c64184fb02ae020c08187bd01120dc4489410388b20e3c80b842b06b2043417e810281cf023c309800b17ea02840438c830112039c1c7835506e2326c7b48cc481cf32a416e8cc7088a244a047c00b0c5a02245fa808f19960dcc27981390892078c66385571ec2120c293800900ee072c26b408f97ea18b4332408981ce0224665837b06b604ca044c089001619945fa408999821394073835b0c4e18b4344814906fa2e2c662808913c60aac65b838b06022c4c0478cc8829318bc30b80e706b6326c21e82b681cf3304073800b17ea332c662884503ae160c66440e781ce33041068b8b06c23312073c0e717163b6409c41478aae0522073ccc10ab6051c64d80e7198e052603b814f0d61039e0a38c9b13fa2fd40fc8c8309da078c21a86271f8a1a240738301198a278c65b4147856a04e66518085122504ce64d800b1081039e58980e7040e3232096c45900c9047620e841500c9018e03187108227075414d410784c6011c1d781328203284c33240e58b5a101205fc4b1017e3e5c7ba84cb1bae04446e040bf9982332c5fa8111171502de0d687b0815f05fc09340a5801e39b2047c5830d8a1a6c28283e30a8617c2032c481001a11ea026c00d0f6100ce6e48c31028e372a000c3010002007400682330185007681f8301003e111416980b70c6e192437d8003017d000600e87b1014a111400e848108ae000c822800103e6007c02c87550de900760058001040a01940528445208a07cc019801d207e0c0400f800d045e11ec17b82c9089a11640268641035a16ac07285c3064e02bc047837103210136080804d04d2159a080c8af034203961448bf480cb00cc81f8065001a0cd41958808815f160c2808da90b4a30ca052d03f09a608cc161903f088a0004019801f027a183c1028563070a08c411980a508b611c41a688811985029609e8233021e11fa019c00104a640fc2228455006639e424080030f0e12e426982c30a6a08c411581bf1f160a72019c44501490006005801d088a000401980a5801a08cc7ed403388aa0a8c81f835b088a0c0473c8481098e1e1c2a184d309c20b0c01982491e5630da000c0010b3a002c00e903f06b611141808065006602bc31a847f090611342a18231014902be35080e4814b00cc05280ae81cb002c26384db0bce03941e98cc90f9a2fd2072c4451cfe167400f87b100c21cb4083878e80cb019426d85ed058501961e18482806734fc0808c0880031674005801d207e0d6c2228301001a000403080e5079601944af847b0592116414c8229025a044c0938139012a23c443081b1006604742c18c110222351208ec11d0b0a0aca09ccf4101320bc2089d03f001a007c0558139012903962228001001a0394030800d0b3a002c00e903f06b60c04226845b045e02bc080832f17ea302404683268203051c0d88f5f1a6102be61b8cc91a7e373c62b843f0b0e00d40de83268003002c00e903f06b60c040578113089a116c09681010296331465b8cc900023302096c00d0b3a0f4c0544113801a1114072c23308f5033669f85831a7502be006903f030e0a8c11788af1e9a07447f980af0abd02fe05f806e818711147fb8e9b08f502a64068329104d02961248585040233143a48cb6814729142698482803b029400580a3088a) (ReplayFast.packedGroup 6 0x1a8447f80730dea34742c287c480e7089c038c563002639446b78051003200d40058235182a085c0ae86270c66191c0a48e9f00ee08845dc8ced11aa032c1ba807080a300d40b18019006a0144027872880a335b460a843b0106057431386331aba356401a8b3500e606b46328051030e313a039cd6d182a10ec041815d0c5a19546ae800d003200d468e81b3077e004c6b78585019a06a411b825d052e025200cc00b003100860b180348033006460a81bd1ab235b421d815d0c4e18cc0b682dd189e061c6b54019806a01cc5dc80211ada356460a843b02ba0b746b580131ade06f4313863302da313c323800300fa1ab411a8217044205dc1028ced077e006203ecd5905ba3c1411884831ad501ce6b68d59182a10ec0ae82dd1ad6004c6b781bd0c4e18cc0b68c4f0c8e00d404e8d5b0ac623c403b8073046901de10b8221156633b2039c0131e0a09c4057847c80e30d0c6b2403580e61ec40c380830f621f1c62780730312305403b81bd1dd2074403880131ca200d42298e6b1ab101de04187b100e600342a740739ada020c6b584d90189017e2d1815480ab05f45e7402b83760132013c187044e3c14734401380261564221806508b2001c6ad4013840e009c02680130f3e083400580070d9a0c040db80fb1a7203ac5e540278ab2110c82280070056009c02a800d0bda3ec41fc4055804e00ac10681f900161564221806508aa116420f9045040e004c00380f10376017c02a86430cb20e8426f81230136178c095808d053d01562ac811d040e110c0328459000e002c1df81bb0366009c0fc81a91ab604244238402804f01540138207001615640dd83bf002600ac09a844300ca11642269045023a0a8c00384ff00be257c09e827718a6372461880770876201202ac02b0ab2003411a8443208a0fe40908013028a009c0fc800b00ca115c10380f703760efc02f822280571564221806508aa08bc3508482804f07e4005855908864114103802b00aa3ba40338207001601541df855908864114015800d0376007410682a307f2009c3594055809a00ae02a80f10ab2110c8228ee900ca115422c802a80ab004c078822f00aa04d42ac8443208a3ba40fc800b00ca115422c811d040e0a8c00384ff03760efc0d981a9072e017c083832304ee048c03989930fea208c29988fb0b86060c0c840558ab2110c003881920b100ae00980070a9e00ac1928ff31ab500ae106800b040e040a009c5590886081c10682a3208a004c0068e43046a0fe406080bd0dce015402640138ab2110c032845508b2107c8228207041a120c117855f020a40f4191864300260374015813c80ef14cc2e188ef11f5001e06c814701a6003445c8557088601dc08e82c91fb6116c03e80bb1e020c34181800705fe03940ce854103a50396091811b01ca0f0205dc19701a6003404a80d3001a051c45c891280fb155c069800d00fa039c05d81970b85039e03b80d901a6003445c855708b6000c2218fdb023a039a05dc0fd00fa0364069800d1172155c1d7811d0006110c27f8467032e03e447d8e5703da04ec05d81290a5a21442a240f9832e03f42ea84670aae034c00683af06fe01f427f8f210dc61aac45785250a360c9c09b80f8832f08bc06940fd80ee116c069800d0006110c2ab8fdb023a036445c80fd01cf039c0e840fd81a6003440f807d03b21f6203ec08300ee115c06c80d3001a22e42ab84431fb601f44af40e7825207b41d640d981a6003407384430aae1d1406c84f306e609fc069800d1172000c181830d00b2071c24c819b075d03661b9855708861d14069800d01b203f426b821b0c763ef207ec05d0f5103661b984430aae1d1406c84d700123d8418640d981a600342ab8309061a0bd476c80470436257c07e40d38886155c0a3807701b20474241800301a6068410381f90e8a08340428303061a065c02f80f70eae1dfc3a741a188aa115c108830d1d9e3d3a0cdc63b0bc607bc17f40d981b2155c24181af041608ec05940d986e60dec2ab808503f2081c005835b0906131c29c855d1416056c31586bd03360ce406c419b8a521664678840d1ae5039e2ab837b01cd0656717815c811f000c2f084db096612d457682ad011d064e1b7819482ff3e8c489417d986a37546df81111b9904e60888b3a825f111409640e981d2154c047410786020c7207cc0f905a903ee19a87ce81f3153428940a5871e029479840119e020042059c1b3009901d60068fa30249019e0dd81070d41012e07b890709720134006810f01f2231c77486fd0aaa2194150819b00ce012c76b800301660782025c0f91dd20134483886500ce06ec0068e350de6231c0be807508a23c1425c865907320184025821881f3003407b81bd0c8a03e407d800b0586372c6188c531b1a372421b85a081f703e43228907208a11146ad40f98c8a013471a86f308a23c1407b84b90cb2241c00680f9208a05fc127812700421e4450d40f98c8a01342288907097219647088071001606ec02f824f0a4103de0fc844309721964483800d208a14fc708811b1d7a08d2066c1390239031626587ce816310ec624409f819a3502014c0b100ae00a407d82a3013e4102056cc311a7237146e58843100636ea053ce351d3d01be2288224805b00046ad4029805a00a41d580290ac200b407c8405074d))) (q (ReplayFast.packedGroup 6 0xbfc0988f4f040a02ca037c0ab01a600342b1823503ee0cb4067811900dd035e170876a8157003401481c10036158c25c8f05046a02ac3a540d388b600341048a0502f601d41108303040a1d5c05940a7801a032c05340cf9d560eb2066c76d010503260b08c7c8183327437789fa80db136425887c08007000c03640bd800603a205dc0030ad502d600186b2816306542ba40af99261f3a04fcaf309261a12047c4cb0d21022e04784d880af00a4230404180ae05140204085823a022c17f407786061de4186407399c633942c18cdc806735540058033031601ca019c4d9006624f426c800b181e091c3e78a911bee122c1808d3680e71364019406b8a8e0d8c1b78bc880c70b1c025400980d6136400980190012282c1ad84d9010a00542a480731f5a151c05a806280e7005426c8019010a002450585490ac61f0c2638bd100e620c2004c009001630da004c0770032131c04f80af001216143f440098012002c60440af801630e204fc019010a002c3b98b62810b02c404284d9015e001c00c8209013e02ec361863120aa30ca05dc009098e00e420440b1813e373a057cdc5013f027c00c806b80d61364056c0130001027e00484d9098e027c00980390216282c00580ac813f082400484d9098e004c01c809f141602b63f48c36813f002426c80130b3a0054035802900360d6c1b4835d07aa370c0a08eaa80ef004c26c406b80d6002c0dd800980ee002403c808280ef01dc04f80ad1b9e13645058dc906d2001c6eb40ad80ee01ac0d684d9098e02b405783f118e6001c63c40af898e240a056c90318e901de04f806b035a002c61b8c3317d2123461b82b509b2131c34180771f4d027e04f806b035a002c263892a813f006403581ad00161364003903f06020dc404f80ad01be30da056c4c702960574313862b0d121af40568dad1bae373c1748dc0813f002c10284c7179a2d8c5e883f1106100e601c809e815b389406d8c6e814703d435d40738a061f3201ac435006901ae02684d88013002415a830c80132cf45a1806b0012001c0398b4080d72cd413680098012002c5844009968a00240568b4080132cd45a28a0515fa17a40108afd168a028c59a80ad16823ce400486650c4e1a2421f862d0d8a038459d806b06aa39b4590841f1e4a150c028406b80422bf45a2843f071601ac0e18b2080d7008457e86650c4e1a2459a80a30c5e10fc31686c501c22cec0568b4116863ce40028f31166e1a743eb83b1167e160c08082c513a60f8428484e300d502b65a180ad00422bf4332862d0d8a2cfc2c181010a12103c236811e815b00842f48afc81472cd41b88139167d01ce103807281373ba409e408b824a120a044c43f0161021615a802080fb205c0c7406d8332099c06b80cf00d901de0038c3880e3064c031403d80320d741b4810b1b8639bc03140378f023102019c2470f81008610280191db201c401c8019040a01c4019837d1db227f401e830900ee00846eb8dcf186e1994076862d0836195401b825f18ee08dc0dd8e66804300cc1be89fd007a01c45028021186a01ce04184d903760312010ced906fa27f403b874d1d2218b432a86c50c5e1a743e68e95081e14dc20b8a051db220dc03e802100e501f61be8a051ce60ec442f80ed04c20f7c0ed81c480ef28145848b430f9a07a4041403d80e200cc1be8ed913fa14dc20b842d060200f46eb8c371b9e36b403b8c7702ba189c316866f0d8a28243f183b11ce6370203bc03306fa373c4fe8c371db2375c18080710a6e105c20a842d02ba18b436287e300fa370201ec03306020df476c807113fa14dc20b8415085a281403b8c39060230ac61986770d7e1b1401e8be9010a30bc1af8c98810b0c041be807d812639cc738886715e500f601e81f7180501de74887cd0c561af4252848b004236aa038c03306fa27f45028c0900e234fc12387cc80e33b6404f40339db201c41ad83791a7200cc0058dcb007201dc3d18c3102be36ea03bcc3500e6052c53a40739baa37343f18dbe80673b64019807106f2062405640718f161c1c76c878b13fa372c6188dc90b0a1f347cd808280673b64005807100661e2c69c8dcb1862371c6e485850f9a131c2ce86ce80673b641ad80331a7101c60058ed900e2111457880ac8073104401c40719db2150c00587071b9630c46e285870f1207dc67f406581463ce202ec445208901462228064806b10bc61b40218996020a00ccd6700a200641548035004202141c78d6500ba1554774821700e2305422380c9120e04b2038cd6f0032008421f815d0c4e191c0448d6f09ca33b404581e480bb00640288035004219147d7403580a206f400c802108b200d400681890026061c60a8d6f1ca2313c774815d0c4e18cc344816b042e01741c582cf059a003c0cc8d670ac60e3c1648d6503e233b4796835f1ad101760288021030e0064774810c80a300840418051001a242a028c0210032119c1608d6705ce3ebc2b186730cea1f0c33f86a9068a04540f587be80431364186803500a206b468e81ab182a00840cc8d6b010612fc6b6842f037a07743f5825504ae1eac02e882680a30064166802180420144128801880430084028c07101050066041805100321364038c4bf0f810066041801900a201c47bf888080e3356c0098d6f1ada014401a856300e2) (q (ReplayFast.packedGroup 6 0x21a2025c4e7020101067648ec7013d00ee00380d5120900be0008062805b03c44998605129d00ae199833500e5000e1198003007602b407b807507b203cc30d86190c3e1b7c32d86f1050e017c04540258a0601a2007c00f18a2009404182e5005609b4032402b801e314401280fb01060b9458d802f00822e4c03282070156019c08288a4804b24dc007c0830182020c0078093005603d40168563012e012c04d8445012a04bc06180cb020e09bc17a80ff01da0092007c0150026020c06f802b01ea158c05e80fd122624540d1815d0c5e1a7400780a50dde0cd4078400f817a0d6c1cf8f2f001e282c653835b07ee005465080a102e103f6097885b05b62e1c5f880cf195d037e04180c19262197409789310106197411980de812f020c00a8c511262244c0d1802b087605743138689000e158c0288fa9075a0d6c170838b071e203c060809681f706140314025804a012e06d8082804b2fec01288530105009600a843b02ba18ac35e86270cde012c18780fb197638942458a0d1d2a31840d683d30026009466e40fb8602020c1708ca081f33e6c3b34005800a03ea07bc0050f5503d600283108137001404d40f1800a2042077c0050f81031600280c481db00140b740eb800a1eb2074c0050f9d039e002815681cb00147c640c3800a030a070c00502e9037e002877681b7001412140d3800a034a06bc0051179032e0029058817b001416440b7800a0c9a059c00502c902c6002881c815f001428840ad800a1452054c0051ff102560028ff6812700144af408d800a1f6a045c0051281021600287e480f700143fd4075800a209a039c0051315019e00281bb015d01960058cd717fa018c672801500822e4c0678cdc80c70c04005801500c600245fe86cb1979018e04182e500e5017600280a880b7132400a4057800a3eca028c0051f5d013600581b28097001409e4027841200ac013804b11ae152c1be83010a6e018420980cb059e0c8440d80168097012c1068021056a00ac00d80291c7602b4505404b80fe009e104802b0106009c017c2e517f900ae005802b140a009c0d1402b801600ac02d8205009608bc017804b800a019a017c02f007b001404a402f800a001c2ce800b005606cc0998a05033200b4774856300520b2471d804b005e0cac01e808d107d012e002859d0072218406b402d800a4052015c02b0b7e015a015ca050619009e0158041004e0c04016402b841a198400a804102ba18ac35e802b060232fc10283d30ced0106020804b009a00ae0158ca6809b28140048ce480973b640038c508083020c17280270106281403d8b1a805b009c5028015010600b466e87fd197500b600a85830106009c50286cb10ad009e00a802b1942160c01384370162316c1868aaf1916396c31686c50fc6327402b809310cd009e1ad837d06ea282c00a8437194232742c184e50a1a1b5c3188e90802b009c0158ca519b2281400a402b85c2020a013c01d194a009c6718013001622245058bfe804f221400ec01519b2020c2b1812f05b632ca00acce300130b940414005802a00b401582350bde384c002802707fe0022002c005003900ae0208227001600b40138005002a002426c8451005607cc4a18657075a1be400b865c808300b426c805d000a0c32016c78d002a009c1618008804f009c26c85ed000a136c25a80510619009e522856309b10076005875e801b116408e80bc800b13640098001003a13640058005001a158c08e8013002a043c228804d0166018c7a7838d004e12dc3508234804f13640028563023a043c00e845100c6002c0598f4f001a004c026838d002a002411a8e650585007600a84d9000a158c00e86f50f61007626c8005003a128c013802d0082158c1d78015060606047de8579010900b600a8451021e0b1c00b817e804f009c26c401d88a213640028563044e17e406d81191d55001600e8005009600b46ad404b89b2241c02e402d800a00b400e8015209e02dc37e40058096007400a84d91d3e00147d180651ab5012e00e801509b23e8c03a80170012004c04580ef0d0e053442d402d803a1364009801500963e8c016404b9da2012c26c401d948a002400a82c309b2005400e8ee9002e24c206ec2e11a3d036e00a83b8819f160c1b680ce807b00f41e640d98a3a167205fc467017d034e0538420819f10ec748819f1d2903360c2859c816b374c2c18dd4815b0064171880680e301c400c40918986118a037cf97019a2e4a00bc51f002e019e0538482802f1ec400b80a7001601bc0fb83bf026602442288067001a02d46ad8fa3158d01be00b80ad1cca17bc0378008815b02b43d88013014e005c00581b303763d3c1c68234815b029c08e4091802e1ec400581bb015a147a036c06d1b99005e3d880db04e2220400b887f0bda024200bc7b101b609c413f80d310f21ce439a80d9002e033a06cc7b104e209f406c40cf8f6209c43d88267019d036e3d8827103aa1ee206cc82b03aa20ba069c89103aa220a067c88703aa21da055c00b0e8d029e11880a70a2101ae0358018814f029c11881be814f179c0ea809180120cac71a8e1310f501be70982c2801b08240068205005500362b1800d0052006c0e0806f075e02442f6900f014e1a02037c0290382158c08e8209140a02ac03780c70d420eb425b845d0606) (ReplayFast.packedGroup 6 0x208bc0124001804e00940b180050002000c0058014800b0014001800b201600ac00f8df70062413c11487990602024402680090c6d0016102800382c600b40028001000e02a40068002800f00b400280bd000208bc00881870452003c0098017024e001c00e801b0e6207c200bc1ad002e01fc0114011800a00041864005801e062c002801f005600a4827801106020082002c00f00320014010402d846600e2010c07f0041001e0de803c8007000c003402b800600da014c1bd00f9008e00187dc8043000c7ca4017859a005a00fc0030b7100761d4801680373ba400b40198006152a00ac0031f4d004e001855c80230c8400b40098392005a001c02500124154317861714160044001823305c60b846e98013002a37ac3bd8de2802b02f41ad800b00d6375c0528fad0c710046008820d003200a400d80150006056450582e106b62a5c00580408033000c0ac8011040a06ec074800b045e1f240ed8930802b3a4431586bd0022083410280030016006449880dd099a38846bd401180120074008801305c22f3c7b480148023000c119801f024e004450582e106b615240358071017a029200ec2e3001100561708dcc8023081c1718a0b05c20042004c003001e01fc00c4003803e05640008009013a002c102820d004602240ae862d0d8a007401081bb027e013c2ce822f002a34346f580f9007a000c6a58f511bc5008600a822f01c900760008009041a02240ae862b0d7a0814005822f003a00a40178301005616747f981c701f200f4712803b1a6500760008009041a08140ac818b045e37dc01080e500910026000801d000a00246f38009003a001449c4009803a0024002800117b200b401f8032805b00140008207006a37a2004c01d02b618ac35e800906020b940028f3d1b4d00760ad862f0c2a000400f8043003a081c0228b591a2a2f846f98087005a37b200ec01d02b200040c5822f1bee0392022c2070086007403c804302b200040c58b5d169e01142bc8b3880870564000818b045e010c6fb80268087081c00080430092011c03c8b52808f081c02180490002011c0008079019e2d6a024c00100c9011e58280791725010e386815b0c561af41038021008623b4023820705ca033c3a640479062160c3c4846d00e9010e00f889f019e023c5c0402180420314041403f800a00046f08f5d060236ca01ac01f1a16012c6f0402d86da3cd200fc025045e0094016800103f200d403180e5005a00040ac81f9006a07dc0c58221003e00040318005007e0ea401e403f9e8205e407c80f0803f05640168001031607cc01a83bf03f2001400f81f7070a02640a98d94806b05640f981bb004d00b6012802d00ae003a016c229005a05644788f4103f207dc01f806b14160062016c025045e00f40074025808603bc01287bf066e04ec38287010f62011c01687c500921e7475980350f6e3ac413280b9002d01263d880430bd6011e3e180e7008603bc01287bf066e0d1435386df0bb23e0c11387b4804b011c01c8024808f3994021c0af001d00963d882530f8603bc01287c50b9a010c00b814f0f72044c32f86c90519010e0a787b9008600943e2825301de099c13e87b70f3a15a41c9818d0dfa02043dd4043829e02ba00bc0170faa023414b803d02cd005e1178017001d0006009800100863b52022cb07169204445aa404381ea010c00281bb04a6158c02880d708ce08bc0a8822904ce003c01e8ee900d2011402387e70ad21ffa023c04500f61fc43f085d30956014a022c7a101a20212021c051045e009e072800e8017003c00580e51f92002e0058205004e06ea020cfa7062a282a01fc07f001d00ee0748199015900e6053800e806b3acc35286d30c321a8c32583d70ad2096478b85f30c7e077c04e84ff04e2049a016c27901b100960a180471e320c0c186811b008a009428e864d0b4e00b2012c0351e32046c4b08047004a178c320827f0ee2148c2cd80bb00ee0bb41d54035808e0c0c18680350bc6399c1358040806b050c78c811b005b038400740258bc63b4c063871912c2101408b811b0cf605cc1808e4104d609fc73387a901c200ec832402181d2133c02d40079aba001c7c840119baa0dbc5e74005800a020c002830100160044010835b06f60df41b88055006a02fc012802d1866038c6e7402d805a2d8c1f88bd0805b0c040168c37185630bc0518690805b04441f88dc0804b36bc61c8a951bad0086008800500421ec4077806d00c206147ce864107aa031c0694021803e0afc15a800500421124008800b060208bc1198fa9008e039401680f100ea00e40d6803f004a03aa01fcc391bae226c548402d9eea13a4037803f016e02c4190846d10ba00b201fc4e9007207cc05a84cb08da375c3288d048057010c02c803f01c1001600880fb009200440028301003e036c0b480cd01260c8400b805f005501260c2801100c6031c023830100ba004400282e5009100460038000800b06140008301001600140c2806300ce024c05983210316206c008822d063d017602e8321016d019e0398047030a018c06380b700ce001402fc81b00bd01ce005806703160c040c280470642413c02f805c80cf0c040058005035a06140318017037a03bc3f98f75099e13340644049809200cc2c385891be5017e34685e50b06))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22308 : (runProg 6 (evenMask 217) (s22308,get4 s22308 0) p22308).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [30] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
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
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h8 h22 h36 h44 h72 h76 h88 h90 h92 h100 h102 h104 h110 h118
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u3 := (R u36 (R u8 (R u4 Z148 4) 8) 36)
  have u2 := (R u36 (R u8 (R u4 Z154 4) 8) 36)
  have u12 := (R u36 (R u8 (R u4 Z159 4) 8) 36)
  have u20 := (R u36 (R u8 (R u4 Z160 4) 8) 36)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22308 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5029 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z1323 90),Z6250,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z7214 u88 88),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3327⟩,⟨⟨(R u8 Z377 8),(R Z5219 u20 20),(R u8 Z377 8),(R u8 Z377 8)⟩,⟨(R u90 Z1545 90),Z6566,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2697 u100 100),(R Z7491 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3683⟩,⟨⟨(R Z720 u110 110),Z5463,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u102 Z1957 102),(R Z6896 u44 44),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2966,(R (R Z7614 u104 104) u110 110),Z2966,Z2966⟩,(R (R (R Z4053 u12 12) u20 20) u76 76)⟩,⟨⟨Z969,Z5863,Z969,Z969⟩,⟨Z2182,(R Z7082 u88 88),Z2182,Z2182⟩,⟨Z3182,(R Z7765 u110 110),Z3182,Z3182⟩,Z4638⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5052 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u92 Z1369 92),(R Z6334 u110 110),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u113 Z2532 113),Z7256,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3458⟩,⟨⟨(R (R (R Z483 u2 2) u12 12) u26 26),(R Z5310 u20 20),(R (R (R Z483 u2 2) u12 12) u26 26),(R (R (R Z483 u2 2) u12 12) u26 26)⟩,⟨(R Z1631 u28 28),(R Z6631 u104 104),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7527 u88 88) u110 110),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3756⟩,⟨⟨(R u79 Z747 79),Z5694,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2027 u104 104),(R Z6964 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3008,(R Z7693 u110 110),Z3008,Z3008⟩,(R Z4126 u22 22)⟩,⟨⟨Z1070,(R Z6075 u104 104),Z1070,Z1070⟩,⟨Z2271,(R Z7100 u104 104),Z2271,Z2271⟩,⟨(R u63 Z3235 63),Z7795,(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R (R Z4909 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5097,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1471,(R (R Z6395 u88 88) u118 118),Z1471,Z1471⟩,⟨(R u49 Z2551 49),(R Z7284 u44 44),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3538⟩,⟨⟨(R u79 Z555 79),(R Z5366 u22 22),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1765,(R Z6658 u110 110),Z1765,Z1765⟩,⟨(R u127 Z2850 127),(R (R Z7546 u88 88) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3816⟩,⟨⟨(R u79 Z788 79),Z5750,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2108,(R Z7019 u104 104),Z2108,Z2108⟩,⟨(R u127 Z3063 127),(R Z7717 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4247 u20 20)⟩,⟨⟨Z1141,(R Z6150 u44 44),Z1141,Z1141⟩,⟨(R Z2344 u110 110),(R Z7138 u104 104),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3259 127),(R (R Z7821 u104 104) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R (R (R Z4934 u12 12) u20 20) u76 76)⟩⟩,⟨⟨⟨(R u102 Z293 102),Z5184,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R Z1526 u22 22) u26 26),Z6524,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2634 113),(R (R Z7407 u88 88) u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3618⟩,⟨⟨Z669,(R Z5412 u22 22),Z669,Z669⟩,⟨(R u36 (R u4 Z1831 4) 36),(R Z6690 u110 110),(R u36 (R u4 Z1831 4) 36),(R u36 (R u4 Z1831 4) 36)⟩,⟨Z2912,(R (R Z7563 u88 88) u110 110),Z2912,Z2912⟩,Z3861⟩,⟨⟨(R (R (R Z889 u2 2) u22 22) u26 26),Z5833,(R (R (R Z889 u2 2) u22 22) u26 26),(R (R (R Z889 u2 2) u22 22) u26 26)⟩,⟨Z2143,Z7043,Z2143,Z2143⟩,⟨(R u92 Z3116 92),Z7740,(R u92 Z3116 92),(R u92 Z3116 92)⟩,Z4482⟩,⟨⟨Z1248,Z6195,Z1248,Z1248⟩,⟨(R Z2373 u38 38),(R Z7170 u118 118),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3292 127),(R (R Z7843 u44 44) u110 110),(R u127 Z3292 127),(R u127 Z3292 127)⟩,(R (R Z4980 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5033 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 (R u90 Z1328 90) 92),Z6270,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R u49 Z2510 49),(R Z7241 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3380⟩,⟨⟨(R u1 Z415 1),(R Z5257 u20 20),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6575 u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2701 49),(R Z7500 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3697⟩,⟨⟨(R u15 Z726 15),Z5493,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R Z6910 u104 104),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨(R Z2988 u26 26),Z7620,(R Z2988 u26 26),(R Z2988 u26 26)⟩,(R (R (R Z4060 u12 12) u22 22) u76 76)⟩,⟨⟨(R u92 Z1011 92),Z5867,(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨(R Z2188 u110 110),(R Z7087 u88 88),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3197,(R Z7771 u44 44),Z3197,Z3197⟩,Z4660⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5056 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 (R u90 Z1422 90) 92),(R Z6366 u88 88),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u113 Z2538 113),Z7264,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3489⟩,⟨⟨Z492,(R Z5316 u22 22),Z492,Z492⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6638 u104 104) u110 110),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2806,(R (R Z7532 u88 88) u104 104),Z2806,Z2806⟩,Z3761⟩,⟨⟨(R u79 Z751 79),Z5727,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z2036 36),(R Z6985 u104 104),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3018,(R Z7698 u104 104),Z3018,Z3018⟩,Z4158⟩,⟨⟨Z1075,Z6099,Z1075,Z1075⟩,⟨(R Z2291 u76 76),Z7118,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u63 Z3242 63),(R (R Z7799 u104 104) u110 110),(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R (R Z4917 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5134,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1494,(R Z6422 u104 104),Z1494,Z1494⟩,⟨(R u113 Z2575 113),(R Z7290 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3572⟩,⟨⟨(R u15 Z621 15),(R Z5372 u22 22),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1809,Z6670,Z1809,Z1809⟩,⟨Z2871,(R (R (R Z7550 u88 88) u104 104) u118 118),Z2871,Z2871⟩,Z3829⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5819,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2113,(R Z7025 u118 118),Z2113,Z2113⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z7724 u44 44),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,(R Z4282 u22 22)⟩,⟨⟨Z1167,Z6158,Z1167,Z1167⟩,⟨Z2351,(R Z7152 u104 104),Z2351,Z2351⟩,⟨Z3264,(R (R (R Z7825 u44 44) u104 104) u118 118),Z3264,Z3264⟩,(R (R (R Z4941 u12 12) u22 22) u76 76)⟩⟩,⟨⟨⟨(R u15 (R u8 Z309 8) 15),Z5191,(R u15 (R u8 Z309 8) 15),(R u15 (R u8 Z309 8) 15)⟩,⟨(R u90 Z1532 90),(R Z6542 u104 104),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2652,Z7452,Z2652,Z2652⟩,Z3637⟩,⟨⟨Z689,(R Z5416 u22 22),Z689,Z689⟩,⟨Z1871,(R Z6698 u110 110),Z1871,Z1871⟩,⟨(R u49 Z2927 49),(R Z7581 u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3868⟩,⟨⟨Z917,Z5837,Z917,Z917⟩,⟨Z2153,(R Z7049 u110 110),Z2153,Z2153⟩,⟨(R u63 Z3128 63),(R (R Z7750 u104 104) u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4502⟩,⟨⟨(R u90 Z1262 90),Z6210,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7195 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3296 127),(R Z7847 u44 44),(R u127 Z3296 127),(R u127 Z3296 127)⟩,(R (R Z4997 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5039 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z1333 90),(R Z6286 u118 118),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u49 Z2524 49),(R Z7246 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3415⟩,⟨⟨(R u65 Z440 65),(R Z5267 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6590,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2738 113),(R (R Z7518 u88 88) u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3719⟩,⟨⟨(R u15 Z734 15),Z5506,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1978,(R Z6950 u88 88),Z1978,Z1978⟩,⟨Z2992,(R Z7627 u110 110),Z2992,Z2992⟩,(R (R Z4080 u12 12) u76 76)⟩,⟨⟨(R Z1044 u22 22),(R Z5939 u110 110),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2218,(R (R Z7091 u88 88) u110 110),Z2218,Z2218⟩,⟨Z3210,(R (R Z7780 u104 104) u118 118),Z3210,Z3210⟩,Z4698⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5066 u20 20),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R (R Z6375 u88 88) u104 104),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u49 Z2543 49),(R (R Z7273 u44 44) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3496⟩,⟨⟨(R u90 Z504 90),(R Z5325 u22 22),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6643 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2826 63),(R Z7536 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3765⟩,⟨⟨Z758,Z5735,Z758,Z758⟩,⟨(R u8 Z2040 8),(R Z6990 u118 118),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u63 Z3036 63),(R Z7705 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4186⟩,⟨⟨(R Z1123 u88 88),(R Z6114 u88 88),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2295,(R Z7123 u44 44),Z2295,Z2295⟩,⟨(R u127 Z3250 127),(R (R Z7808 u44 44) u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R (R (R (R Z4921 u12 12) u20 20) u22 22) u76 76)⟩⟩,⟨⟨⟨(R u8 Z249 8),Z5145,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1499,(R Z6434 u110 110),Z1499,Z1499⟩,⟨(R u49 Z2609 49),(R Z7365 u44 44),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3596⟩,⟨⟨(R u79 Z646 79),(R Z5398 u22 22),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1815 u100 100),(R (R Z6674 u44 44) u110 110),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2883,(R (R Z7555 u88 88) u118 118),Z2883,Z2883⟩,Z3845⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5823,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2125,(R Z7030 u44 44),Z2125,Z2125⟩,⟨(R u92 Z3106 92),(R (R Z7728 u110 110) u118 118),(R u92 Z3106 92),(R u92 Z3106 92)⟩,(R Z4309 u22 22)⟩,⟨⟨(R Z1180 u88 88),Z6166,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2358,(R (R Z7156 u104 104) u118 118),Z2358,Z2358⟩,⟨(R u63 Z3268 63),(R (R Z7829 u104 104) u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩,(R (R (R Z4950 u12 12) u22 22) u76 76)⟩⟩,⟨⟨⟨(R u79 Z343 79),(R (R Z5201 u20 20) u22 22),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1537 90),(R Z6551 u44 44),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨Z2678,Z7467,Z2678,Z2678⟩,Z3651⟩,⟨⟨Z695,Z5441,Z695,Z695⟩,⟨(R Z1896 u38 38),Z6707,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2943 113),(R Z7593 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3878⟩,⟨⟨Z948,Z5849,Z948,Z948⟩,⟨Z2164,(R Z7068 u88 88),Z2164,Z2164⟩,⟨(R u127 Z3154 127),(R Z7754 u44 44),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4534⟩,⟨⟨Z1287,Z6222,Z1287,Z1287⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7206 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3300 127),(R (R Z7851 u110 110) u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩,(R (R Z5004 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5047 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1355,Z6314,Z1355,Z1355⟩,⟨(R u113 Z2528 113),(R Z7252 u44 44),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3452⟩,⟨⟨(R u65 Z452 65),(R Z5297 u20 20),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1627 u28 28),(R Z6603 u104 104),(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u113 Z2745 113),(R Z7522 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3745⟩,⟨⟨(R u79 Z743 79),Z5643,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2016,(R (R Z6955 u88 88) u110 110),Z2016,Z2016⟩,⟨(R u90 Z3001 90),(R Z7632 u118 118),(R u90 Z3001 90),(R u90 Z3001 90)⟩,(R (R Z4108 u12 12) u76 76)⟩,⟨⟨Z1051,(R Z6046 u88 88),Z1051,Z1051⟩,⟨Z2238,Z7096,Z2238,Z2238⟩,⟨(R Z3226 u110 110),(R Z7790 u44 44),(R Z3226 u110 110),(R Z3226 u110 110)⟩,Z4718⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5086 u22 22),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1452,(R (R Z6386 u88 88) u110 110),Z1452,Z1452⟩,⟨(R u49 Z2547 49),(R Z7277 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3517⟩,⟨⟨(R u15 Z524 15),(R Z5352 u22 22),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u102 Z1755 102),(R Z6651 u104 104),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u127 Z2841 127),(R (R Z7541 u44 44) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3794⟩,⟨⟨(R u15 (R u8 Z766 8) 15),Z5741,(R u15 (R u8 Z766 8) 15),(R u15 (R u8 Z766 8) 15)⟩,⟨Z2084,(R Z7007 u118 118),Z2084,Z2084⟩,⟨(R u127 Z3050 127),(R (R Z7713 u44 44) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4195 u20 20)⟩,⟨⟨(R Z1127 u118 118),Z6135,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2339,(R Z7130 u104 104),Z2339,Z2339⟩,⟨(R u127 Z3254 127),(R Z7815 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R (R (R Z4926 u12 12) u20 20) u76 76)⟩⟩,⟨⟨⟨(R u102 Z283 102),Z5177,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1510,Z6512,Z1510,Z1510⟩,⟨(R u113 Z2623 113),(R Z7382 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3614⟩,⟨⟨(R u79 Z657 79),(R Z5402 u22 22),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z1824 36),(R (R Z6682 u44 44) u118 118),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z7559 u44 44) u88 88) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩,Z3854⟩,⟨⟨Z864,Z5829,Z864,Z864⟩,⟨Z2135,(R Z7034 u118 118),Z2135,Z2135⟩,⟨(R u92 Z3112 92),(R Z7734 u104 104),(R u92 Z3112 92),(R u92 Z3112 92)⟩,Z4450⟩,⟨⟨(R u8 Z1192 8),(R Z6178 u88 88),(R u8 Z1192 8),(R u8 Z1192 8)⟩,⟨Z2367,(R Z7164 u44 44),Z2367,Z2367⟩,⟨(R u63 Z3272 63),(R (R Z7833 u44 44) u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩,(R (R Z4962 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u8 (R u4 Z365 4) 8),(R Z5211 u20 20),(R u8 (R u4 Z365 4) 8),(R u8 (R u4 Z365 4) 8)⟩,⟨Z1541,Z6558,Z1541,Z1541⟩,⟨Z2691,(R Z7473 u104 104),Z2691,Z2691⟩,Z3665⟩,⟨⟨Z708,Z5457,Z708,Z708⟩,⟨(R u102 Z1901 102),Z6890,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2955 113),Z7604,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3883⟩,⟨⟨Z964,Z5856,Z964,Z964⟩,⟨Z2171,Z7074,Z2171,Z2171⟩,⟨(R u127 Z3165 127),(R (R Z7761 u44 44) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4550⟩,⟨⟨(R u92 (R u90 Z1318 90) 92),Z6230,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R Z2476 u44 44),(R (R Z7210 u44 44) u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3321,(R (R Z5008 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z5030 u12 12) u76 76),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R u92 (R u90 Z1325 90) 92),Z6254,(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z7220 u104 104),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3328⟩,⟨⟨Z406,(R Z5221 u20 20),Z406,Z406⟩,⟨Z1546,Z6567,Z1546,Z1546⟩,⟨(R Z2698 u100 100),(R (R Z7494 u88 88) u104 104),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3684⟩,⟨⟨(R Z721 u110 110),Z5484,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R Z6897 u110 110),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨Z2977,(R Z7615 u104 104),Z2977,Z2977⟩,(R (R (R Z4054 u12 12) u20 20) u76 76)⟩,⟨⟨(R u92 Z998 92),Z5864,(R u92 Z998 92),(R u92 Z998 92)⟩,⟨(R Z2183 u110 110),(R Z7084 u88 88),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3194,(R Z7766 u118 118),Z3194,Z3194⟩,Z4642⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5053 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 Z1375 92),(R Z6350 u88 88),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u113 Z2533 113),(R Z7258 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3460⟩,⟨⟨(R (R Z484 u2 2) u26 26),(R Z5311 u20 20),(R (R Z484 u2 2) u26 26),(R (R Z484 u2 2) u26 26)⟩,⟨(R Z1656 u88 88),(R Z6632 u104 104),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7528 u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3758⟩,⟨⟨(R u79 Z748 79),Z5698,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2028 u104 104),Z6965,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u90 Z3009 90),Z7694,(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z4138⟩,⟨⟨Z1071,(R Z6082 u44 44),Z1071,Z1071⟩,⟨Z2274,(R Z7103 u110 110),Z2274,Z2274⟩,⟨(R u63 Z3237 63),(R Z7796 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R (R Z4910 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5099,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1482,(R Z6398 u88 88),Z1482,Z1482⟩,⟨(R u113 Z2569 113),(R (R Z7285 u44 44) u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3542⟩,⟨⟨(R u79 Z556 79),(R Z5369 u22 22),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u36 Z1770 36),(R Z6659 u110 110),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u127 Z2852 127),(R (R (R Z7547 u44 44) u88 88) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3817⟩,⟨⟨(R u79 Z794 79),Z5751,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2109,(R (R Z7020 u104 104) u118 118),Z2109,Z2109⟩,⟨Z3071,(R Z7719 u110 110),Z3071,Z3071⟩,(R Z4250 u20 20)⟩,⟨⟨Z1142,(R Z6152 u44 44),Z1142,Z1142⟩,⟨(R Z2345 u110 110),(R Z7143 u118 118),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3260 127),(R Z7822 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R (R (R Z4935 u12 12) u20 20) u76 76)⟩⟩,⟨⟨⟨(R Z294 u72 72),Z5186,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u90 Z1527 90),(R Z6526 u118 118),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2635 113),(R Z7440 u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3619⟩,⟨⟨Z671,(R Z5413 u22 22),Z671,Z671⟩,⟨(R u36 (R u4 Z1834 4) 36),(R Z6691 u110 110),(R u36 (R u4 Z1834 4) 36),(R u36 (R u4 Z1834 4) 36)⟩,⟨(R u49 Z2914 49),(R (R Z7564 u88 88) u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3863⟩,⟨⟨(R u90 Z901 90),Z5834,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z2144,(R Z7046 u104 104),Z2144,Z2144⟩,⟨(R u92 Z3117 92),(R Z7743 u44 44),(R u92 Z3117 92),(R u92 Z3117 92)⟩,Z4486⟩,⟨⟨(R Z1256 u26 26),Z6198,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2374 u38 38),Z7171,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3293 127),(R (R (R Z7844 u44 44) u110 110) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩,(R (R Z4986 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5034 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u92 (R u90 Z1329 90) 92),(R Z6274 u44 44),(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨(R u49 Z2511 49),(R Z7243 u44 44),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3395⟩,⟨⟨(R u1 Z426 1),(R Z5261 u20 20),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6583 u44 44),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2706 49),(R Z7512 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3701⟩,⟨⟨(R u15 Z728 15),Z5496,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z6911,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R Z2989 u26 26),(R Z7624 u44 44),(R Z2989 u26 26),(R Z2989 u26 26)⟩,(R (R Z4062 u12 12) u76 76)⟩,⟨⟨(R (R Z1019 u68 68) u88 88),Z5870,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2189,(R (R Z7088 u88 88) u104 104),Z2189,Z2189⟩,⟨Z3199,Z7775,Z3199,Z3199⟩,Z4678⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5058 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R Z6370 u88 88),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u113 Z2540 113),(R Z7265 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3491⟩,⟨⟨(R u90 Z495 90),(R Z5320 u22 22),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6639 u104 104) u110 110),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2814 63),(R Z7533 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3762⟩,⟨⟨(R u79 Z752 79),Z5728,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 (R u8 Z2037 8) 36),Z6986,(R u36 (R u8 Z2037 8) 36),(R u36 (R u8 Z2037 8) 36)⟩,⟨(R u63 Z3024 63),(R Z7700 u44 44),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4170⟩,⟨⟨Z1108,Z6102,Z1108,Z1108⟩,⟨(R (R Z2292 u76 76) u100 100),Z7119,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u63 Z3247 63),(R Z7800 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R (R Z4918 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5135,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1495,(R Z6430 u44 44),Z1495,Z1495⟩,⟨(R u113 Z2577 113),(R Z7292 u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3589⟩,⟨⟨(R u15 Z622 15),(R Z5393 u22 22),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1812 u100 100),Z6671,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2872,(R (R Z7551 u88 88) u104 104),Z2872,Z2872⟩,Z3830⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5820,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2115,Z7026,Z2115,Z2115⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R Z7725 u44 44) u118 118),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,(R Z4294 u22 22)⟩,⟨⟨(R Z1176 u88 88),Z6159,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2352,(R (R Z7153 u44 44) u104 104),Z2352,Z2352⟩,⟨(R u63 Z3265 63),(R (R Z7826 u44 44) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R (R (R Z4945 u12 12) u22 22) u76 76)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z5193 u20 20) u22 22),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1533 90),(R Z6543 u104 104),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u36 Z2655 36),(R Z7456 u44 44),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3639⟩,⟨⟨Z690,Z5432,Z690,Z690⟩,⟨(R Z1892 u38 38),(R Z6699 u110 110),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2930 49),Z7585,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3873⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z5839,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z2154,Z7050,Z2154,Z2154⟩,⟨(R u127 Z3151 127),(R Z7751 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4510⟩,⟨⟨(R u90 Z1267 90),(R Z6214 u44 44),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7202 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3297 127),(R (R Z7848 u44 44) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩,(R (R Z4999 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5040 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z1334 90),Z6290,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u113 Z2525 113),Z7248,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3417⟩,⟨⟨(R u65 Z441 65),(R Z5288 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6591,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2739 113),(R Z7519 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3733⟩,⟨⟨(R u15 Z737 15),Z5507,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2001,(R (R Z6952 u88 88) u104 104),Z2001,Z2001⟩,⟨(R u90 Z2995 90),(R Z7629 u110 110),(R u90 Z2995 90),(R u90 Z2995 90)⟩,(R (R Z4090 u12 12) u76 76)⟩,⟨⟨(R Z1045 u22 22),Z6030,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2223,(R Z7092 u88 88),Z2223,Z2223⟩,⟨Z3216,(R Z7781 u104 104),Z3216,Z3216⟩,Z4706⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z5069 u20 20),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R (R Z6376 u88 88) u104 104),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u49 Z2544 49),(R (R Z7274 u104 104) u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3498⟩,⟨⟨(R u90 Z505 90),(R Z5326 u22 22),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6646 u104 104) u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2834 127),(R (R Z7537 u88 88) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3769⟩,⟨⟨(R u15 (R u8 Z760 8) 15),Z5737,(R u15 (R u8 Z760 8) 15),(R u15 (R u8 Z760 8) 15)⟩,⟨(R u36 (R u8 Z2048 8) 36),Z6991,(R u36 (R u8 Z2048 8) 36),(R u36 (R u8 Z2048 8) 36)⟩,⟨(R u63 Z3037 63),(R Z7707 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4190 u20 20) u22 22)⟩,⟨⟨(R (R Z1124 u88 88) u118 118),Z6118,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2300,(R Z7124 u110 110),Z2300,Z2300⟩,⟨(R u127 Z3251 127),(R Z7809 u44 44),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R (R (R Z4922 u12 12) u20 20) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u22 22) u38 38),Z5167,(R (R (R Z272 u2 2) u22 22) u38 38),(R (R (R Z272 u2 2) u22 22) u38 38)⟩,⟨Z1500,Z6440,Z1500,Z1500⟩,⟨(R u49 Z2610 49),(R (R Z7378 u44 44) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3601⟩,⟨⟨(R u79 Z647 79),(R Z5399 u22 22),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u36 Z1819 36),(R (R Z6675 u44 44) u110 110),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2884,(R Z7556 u88 88),Z2884,Z2884⟩,Z3847⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5824,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2131,(R Z7031 u110 110),Z2131,Z2131⟩,⟨Z3108,(R Z7729 u110 110),Z3108,Z3108⟩,(R Z4311 u22 22)⟩,⟨⟨Z1181,Z6167,Z1181,Z1181⟩,⟨Z2360,(R Z7157 u104 104),Z2360,Z2360⟩,⟨(R u63 Z3269 63),(R (R Z7830 u104 104) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩,(R (R (R Z4951 u12 12) u22 22) u76 76)⟩⟩,⟨⟨⟨(R u79 Z344 79),(R (R Z5203 u20 20) u22 22),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1538 90),(R Z6552 u44 44),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2680,(R (R Z7469 u44 44) u104 104),Z2680,Z2680⟩,Z3652⟩,⟨⟨Z696,Z5442,Z696,Z696⟩,⟨Z1897,Z6708,Z1897,Z1897⟩,⟨(R u113 Z2946 113),Z7594,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3879⟩,⟨⟨Z949,Z5853,Z949,Z949⟩,⟨Z2165,Z7069,Z2165,Z2165⟩,⟨(R u127 Z3162 127),(R Z7755 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4538⟩,⟨⟨(R u92 (R u90 Z1315 90) 92),Z6223,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7207 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3317,(R Z7852 u118 118),Z3317,Z3317⟩,(R (R Z5005 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R Z5049 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1356,(R Z6322 u104 104),Z1356,Z1356⟩,⟨(R u113 Z2529 113),(R Z7253 u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3454⟩,⟨⟨Z455,(R Z5299 u20 20),Z455,Z455⟩,⟨(R Z1628 u28 28),(R Z6610 u44 44),(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R Z2750 u118 118),(R (R Z7524 u88 88) u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3746⟩,⟨⟨(R u79 Z744 79),Z5659,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2022,(R Z6956 u88 88),Z2022,Z2022⟩,⟨Z3002,Z7688,Z3002,Z3002⟩,(R (R Z4114 u12 12) u76 76)⟩,⟨⟨Z1052,Z6050,Z1052,Z1052⟩,⟨Z2240,Z7097,Z2240,Z2240⟩,⟨(R (R Z3227 u110 110) u118 118),(R Z7791 u110 110),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩,Z4726⟩⟩,⟨⟨⟨(R u1 Z211 1),Z5090,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1464,(R (R Z6387 u88 88) u110 110),Z1464,Z1464⟩,⟨(R u49 Z2548 49),(R Z7279 u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3521⟩,⟨⟨(R u15 Z531 15),(R Z5361 u22 22),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u102 Z1756 102),(R Z6652 u104 104),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u127 Z2846 127),(R (R Z7542 u88 88) u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3810⟩,⟨⟨(R u15 (R u8 Z767 8) 15),Z5743,(R u15 (R u8 Z767 8) 15),(R u15 (R u8 Z767 8) 15)⟩,⟨Z2104,(R Z7016 u104 104),Z2104,Z2104⟩,⟨(R u127 Z3056 127),(R (R Z7714 u104 104) u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4206 u20 20)⟩,⟨⟨(R (R Z1128 u88 88) u118 118),(R Z6143 u104 104),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2340,(R Z7132 u44 44),Z2340,Z2340⟩,⟨(R u127 Z3255 127),(R (R Z7818 u44 44) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R (R (R Z4929 u12 12) u20 20) u76 76)⟩⟩,⟨⟨⟨Z290,Z5178,Z290,Z290⟩,⟨Z1516,(R Z6514 u44 44),Z1516,Z1516⟩,⟨(R u113 Z2624 113),(R Z7401 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3615⟩,⟨⟨(R u79 Z658 79),(R Z5404 u22 22),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u36 (R u4 Z1825 4) 36),(R Z6686 u44 44),(R u36 (R u4 Z1825 4) 36),(R u36 (R u4 Z1825 4) 36)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R Z7560 u44 44) u88 88),(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩,Z3858⟩,⟨⟨(R (R (R (R Z885 u2 2) u20 20) u22 22) u26 26),Z5830,(R (R (R (R Z885 u2 2) u20 20) u22 22) u26 26),(R (R (R (R Z885 u2 2) u20 20) u22 22) u26 26)⟩,⟨Z2136,Z7035,Z2136,Z2136⟩,⟨(R u92 Z3113 92),(R Z7736 u44 44),(R u92 Z3113 92),(R u92 Z3113 92)⟩,Z4454⟩,⟨⟨(R u8 Z1202 8),Z6182,(R u8 Z1202 8),(R u8 Z1202 8)⟩,⟨(R Z2369 u38 38),(R (R Z7165 u44 44) u118 118),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3273 63),(R Z7836 u44 44),(R u63 Z3273 63),(R u63 Z3273 63)⟩,(R (R Z4963 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u8 (R u4 Z366 4) 8),(R Z5214 u20 20),(R u8 (R u4 Z366 4) 8),(R u8 (R u4 Z366 4) 8)⟩,⟨Z1542,Z6559,Z1542,Z1542⟩,⟨(R Z2694 u100 100),(R Z7483 u110 110),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3668⟩,⟨⟨Z714,Z5458,Z714,Z714⟩,⟨(R u102 Z1905 102),Z6891,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2958 113),Z7611,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3885⟩,⟨⟨Z965,Z5857,Z965,Z965⟩,⟨Z2176,(R Z7075 u104 104),Z2176,Z2176⟩,⟨(R u127 Z3166 127),(R Z7762 u44 44),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4630⟩,⟨⟨(R u90 Z1320 90),Z6234,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2477 u44 44),(R (R Z7211 u88 88) u110 110),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3324,(R (R Z5009 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5031 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 (R u90 Z1326 90) 92),Z6262,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R (R Z2504 u104 104) u110 110),Z7226,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3375⟩,⟨⟨(R u1 Z408 1),(R Z5243 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1553,Z6570,Z1553,Z1553⟩,⟨(R Z2699 u100 100),(R (R Z7496 u44 44) u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3686⟩,⟨⟨(R Z722 u110 110),Z5486,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z6898,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨Z2986,(R (R Z7616 u104 104) u118 118),Z2986,Z2986⟩,(R (R (R Z4055 u12 12) u20 20) u76 76)⟩,⟨⟨Z1000,Z5865,Z1000,Z1000⟩,⟨(R Z2185 u110 110),(R Z7085 u88 88),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3195,Z7767,Z3195,Z3195⟩,Z4646⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5054 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1393,(R Z6358 u88 88),Z1393,Z1393⟩,⟨(R u113 Z2534 113),(R Z7260 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3465⟩,⟨⟨(R (R (R Z485 u2 2) u12 12) u26 26),(R Z5312 u20 20),(R (R (R Z485 u2 2) u12 12) u26 26),(R (R (R Z485 u2 2) u12 12) u26 26)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6635 u44 44) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7529 u88 88) u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3759⟩,⟨⟨(R u79 Z749 79),Z5704,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2029,(R Z6966 u44 44),Z2029,Z2029⟩,⟨(R u90 Z3010 90),(R Z7695 u118 118),(R u90 Z3010 90),(R u90 Z3010 90)⟩,Z4142⟩,⟨⟨Z1072,(R Z6083 u44 44),Z1072,Z1072⟩,⟨Z2280,Z7104,Z2280,Z2280⟩,⟨(R u63 Z3239 63),(R Z7797 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩,(R (R Z4913 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5115,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1491,(R Z6399 u88 88),Z1491,Z1491⟩,⟨(R u113 Z2570 113),(R Z7287 u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3546⟩,⟨⟨(R u79 Z557 79),(R Z5370 u22 22),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1791 u3 3),Z6663,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2855,(R (R (R Z7548 u88 88) u104 104) u110 110),Z2855,Z2855⟩,Z3823⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z5752,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z2110,(R Z7021 u104 104),Z2110,Z2110⟩,⟨(R Z3092 u44 44),(R Z7721 u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4266 u22 22)⟩,⟨⟨Z1153,(R Z6154 u110 110),Z1153,Z1153⟩,⟨Z2347,(R Z7145 u104 104),Z2347,Z2347⟩,⟨(R u127 Z3261 127),(R (R (R Z7823 u44 44) u104 104) u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R (R (R Z4936 u12 12) u20 20) u76 76)⟩⟩,⟨⟨⟨Z300,Z5187,Z300,Z300⟩,⟨Z1528,Z6535,Z1528,Z1528⟩,⟨(R u113 Z2636 113),(R Z7446 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3620⟩,⟨⟨Z683,(R Z5414 u22 22),Z683,Z683⟩,⟨(R u36 (R u4 Z1837 4) 36),(R Z6692 u110 110),(R u36 (R u4 Z1837 4) 36),(R u36 (R u4 Z1837 4) 36)⟩,⟨(R u49 Z2920 49),(R Z7565 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3864⟩,⟨⟨(R u90 Z908 90),Z5835,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2145,Z7047,Z2145,Z2145⟩,⟨Z3124,(R Z7748 u104 104),Z3124,Z3124⟩,Z4494⟩,⟨⟨(R Z1259 u26 26),(R Z6206 u104 104),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2401,(R Z7174 u88 88),Z2401,Z2401⟩,⟨(R u127 Z3294 127),(R (R Z7845 u44 44) u110 110),(R u127 Z3294 127),(R u127 Z3294 127)⟩,(R (R Z4988 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5035 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R Z6278 u110 110),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u49 Z2515 49),(R Z7244 u110 110),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3397⟩,⟨⟨(R u65 Z434 65),(R Z5265 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6584 u44 44),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2707 49),(R (R Z7515 u88 88) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3703⟩,⟨⟨(R u15 Z730 15),Z5497,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),Z6914,(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨(R Z2990 u26 26),(R (R Z7625 u44 44) u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R (R Z4064 u12 12) u76 76)⟩,⟨⟨Z1023,Z5872,Z1023,Z1023⟩,⟨(R Z2214 u44 44),(R Z7089 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3200,(R (R Z7777 u44 44) u104 104),Z3200,Z3200⟩,Z4680⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5061 u20 20),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u92 Z1429 92),(R Z6371 u88 88),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z2541,(R Z7267 u44 44),Z2541,Z2541⟩,Z3493⟩,⟨⟨(R u90 Z502 90),(R Z5323 u22 22),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6640 u104 104) u110 110),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2815 63),(R (R Z7534 u44 44) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3763⟩,⟨⟨(R u79 Z754 79),Z5730,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2038,(R Z6987 u44 44),Z2038,Z2038⟩,⟨(R u63 Z3025 63),(R Z7701 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4174⟩,⟨⟨Z1110,Z6106,Z1110,Z1110⟩,⟨(R (R Z2293 u76 76) u100 100),Z7120,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u127 Z3248 127),(R (R Z7801 u104 104) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R (R Z4919 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5136,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1496,(R Z6431 u44 44),Z1496,Z1496⟩,⟨Z2594,(R (R Z7313 u88 88) u104 104),Z2594,Z2594⟩,Z3591⟩,⟨⟨(R u15 Z634 15),(R Z5394 u22 22),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1813 u100 100),Z6672,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2875,(R (R Z7553 u88 88) u110 110),Z2875,Z2875⟩,Z3832⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5821,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2119,(R (R Z7027 u44 44) u110 110),Z2119,Z2119⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z7726 u44 44),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,(R Z4298 u22 22)⟩,⟨⟨(R Z1177 u88 88),Z6160,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2354,(R (R Z7154 u104 104) u110 110),Z2354,Z2354⟩,⟨(R u63 Z3266 63),(R (R Z7827 u104 104) u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩,(R (R (R Z4948 u12 12) u22 22) u76 76)⟩⟩,⟨⟨⟨(R u79 Z340 79),(R (R Z5196 u20 20) u22 22),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1534,Z6546,Z1534,Z1534⟩,⟨(R u36 Z2664 36),(R Z7457 u110 110),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3641⟩,⟨⟨Z691,Z5436,Z691,Z691⟩,⟨(R Z1893 u38 38),(R Z6702 u118 118),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2932 49),(R Z7590 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3874⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z5843,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z2155,Z7055,Z2155,Z2155⟩,⟨(R u127 Z3152 127),(R (R Z7752 u104 104) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4522⟩,⟨⟨(R u90 Z1268 90),(R Z6216 u44 44),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7204 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3298 127),(R (R Z7849 u110 110) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩,(R (R Z5000 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5041 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z1339 90),(R Z6294 u88 88),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u113 Z2526 113),(R Z7250 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3418⟩,⟨⟨(R u65 Z447 65),(R Z5294 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6594 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2743 113),(R (R Z7520 u88 88) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3739⟩,⟨⟨(R u15 Z741 15),Z5605,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2002,(R Z6953 u88 88),Z2002,Z2002⟩,⟨Z2997,(R Z7630 u118 118),Z2997,Z2997⟩,(R (R Z4102 u12 12) u76 76)⟩,⟨⟨(R Z1046 u22 22),Z6034,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2236,(R (R Z7093 u88 88) u118 118),Z2236,Z2236⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z7788 u44 44),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩,Z4710⟩⟩,⟨⟨⟨Z194,(R Z5072 u20 20),Z194,Z194⟩,⟨(R u92 (R Z1445 u76 76) 92),(R Z6378 u88 88),(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨(R u49 Z2545 49),(R Z7275 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3501⟩,⟨⟨(R Z507 u76 76),(R Z5344 u22 22),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1712,(R (R Z6647 u104 104) u118 118),Z1712,Z1712⟩,⟨(R u127 Z2837 127),(R Z7538 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3771⟩,⟨⟨(R u15 Z761 15),Z5738,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 (R u8 Z2049 8) 36),(R Z6994 u104 104),(R u36 (R u8 Z2049 8) 36),(R u36 (R u8 Z2049 8) 36)⟩,⟨(R u127 Z3045 127),(R Z7708 u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4193 u20 20)⟩,⟨⟨(R (R Z1125 u88 88) u118 118),Z6126,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2319,Z7125,Z2319,Z2319⟩,⟨(R u127 Z3252 127),(R Z7811 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R (R (R Z4924 u12 12) u20 20) u76 76)⟩⟩,⟨⟨⟨Z281,Z5173,Z281,Z281⟩,⟨Z1503,Z6494,Z1503,Z1503⟩,⟨(R u113 Z2621 113),(R (R Z7379 u104 104) u110 110),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3602⟩,⟨⟨(R u79 Z648 79),(R Z5400 u22 22),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u36 Z1821 36),(R Z6678 u44 44),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R (R Z7557 u44 44) u88 88) u110 110),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3848⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5825,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2133,(R (R Z7032 u110 110) u118 118),Z2133,Z2133⟩,⟨(R u92 Z3110 92),(R Z7730 u118 118),(R u92 Z3110 92),(R u92 Z3110 92)⟩,Z4426⟩,⟨⟨(R u8 Z1190 8),Z6170,(R u8 Z1190 8),(R u8 Z1190 8)⟩,⟨Z2361,(R Z7158 u44 44),Z2361,Z2361⟩,⟨(R u63 Z3270 63),(R Z7831 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩,(R (R Z4955 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R (R Z5205 u20 20) u22 22),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1539 90),(R Z6554 u110 110),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2684,(R (R Z7470 u104 104) u110 110),Z2684,Z2684⟩,Z3656⟩,⟨⟨Z697,Z5447,Z697,Z697⟩,⟨(R u102 Z1899 102),(R Z6711 u118 118),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2947 113),(R Z7595 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3880⟩,⟨⟨Z950,Z5854,Z950,Z950⟩,⟨Z2166,Z7071,Z2166,Z2166⟩,⟨(R u127 Z3163 127),(R Z7757 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4542⟩,⟨⟨(R u92 (R u90 Z1316 90) 92),Z6224,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7208 u88 88) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3318,(R (R Z5006 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z5050 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1361,(R Z6330 u44 44),Z1361,Z1361⟩,⟨(R u113 Z2530 113),Z7254,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3455⟩,⟨⟨Z459,(R Z5307 u20 20),Z459,Z459⟩,⟨(R Z1629 u28 28),(R Z6611 u44 44),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R Z2774 u38 38),(R Z7525 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3747⟩,⟨⟨(R u79 Z745 79),Z5660,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2024 u104 104),(R (R Z6957 u88 88) u118 118),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u90 Z3004 90),(R Z7690 u104 104),(R u90 Z3004 90),(R u90 Z3004 90)⟩,(R (R Z4116 u12 12) u76 76)⟩,⟨⟨Z1053,Z6058,Z1053,Z1053⟩,⟨Z2241,Z7098,Z2241,Z2241⟩,⟨(R (R Z3228 u110 110) u118 118),(R (R Z7792 u110 110) u118 118),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩,(R (R (R Z4904 u12 12) u20 20) u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5091,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1465,(R Z6390 u88 88),Z1465,Z1465⟩,⟨(R u49 Z2549 49),Z7282,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3524⟩,⟨⟨(R u79 Z550 79),(R Z5362 u22 22),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u102 Z1757 102),(R Z6654 u44 44),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u127 Z2847 127),(R Z7543 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3813⟩,⟨⟨(R u15 Z768 15),Z5747,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2105,(R (R Z7017 u44 44) u104 104),Z2105,Z2105⟩,⟨(R u127 Z3061 127),(R Z7715 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4210 u20 20)⟩,⟨⟨Z1129,Z6146,Z1129,Z1129⟩,⟨(R Z2342 u110 110),Z7134,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3256 127),(R (R Z7819 u104 104) u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R (R (R Z4930 u12 12) u20 20) u76 76)⟩⟩,⟨⟨⟨(R u102 Z291 102),Z5179,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z6518 u110 110),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2632 113),(R (R Z7404 u88 88) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3616⟩,⟨⟨(R u79 Z659 79),(R Z5408 u22 22),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 (R u4 Z1828 4) 36),(R Z6687 u44 44),(R u36 (R u4 Z1828 4) 36),(R u36 (R u4 Z1828 4) 36)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7561 u88 88) u110 110),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3859⟩,⟨⟨(R (R (R Z887 u2 2) u20 20) u22 22),Z5831,(R (R (R Z887 u2 2) u20 20) u22 22),(R (R (R Z887 u2 2) u20 20) u22 22)⟩,⟨Z2141,(R Z7036 u118 118),Z2141,Z2141⟩,⟨Z3114,Z7738,Z3114,Z3114⟩,Z4458⟩,⟨⟨(R (R Z1204 u20 20) u22 22),Z6190,(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R Z2370 u38 38),(R Z7167 u110 110),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3274 63),(R (R Z7838 u110 110) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩,(R (R Z4964 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u8 Z369 8),(R Z5215 u20 20),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u90 Z1543 90),(R Z6562 u118 118),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨Z2695,(R Z7486 u118 118),Z2695,Z2695⟩,Z3670⟩,⟨⟨Z718,Z5460,Z718,Z718⟩,⟨Z1911,(R Z6894 u104 104),Z1911,Z1911⟩,⟨Z2961,(R Z7612 u104 104),Z2961,Z2961⟩,Z3886⟩,⟨⟨Z966,Z5858,Z966,Z966⟩,⟨Z2177,(R Z7078 u110 110),Z2177,Z2177⟩,⟨Z3175,(R Z7763 u110 110),Z3175,Z3175⟩,Z4634⟩,⟨⟨(R u90 Z1321 90),(R Z6238 u88 88),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2478,(R Z7212 u88 88),Z2478,Z2478⟩,Z3325,(R (R Z5010 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5032 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z6267 u104 104),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R Z2505 u104 104),Z7238,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3378⟩,⟨⟨(R u1 Z414 1),(R Z5247 u20 20),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6574 u104 104),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2700,(R (R Z7497 u88 88) u110 110),Z2700,Z2700⟩,Z3688⟩,⟨⟨(R Z723 u110 110),Z5491,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z6899 u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R Z2987 u26 26),(R Z7617 u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩,(R (R (R Z4058 u12 12) u22 22) u76 76)⟩,⟨⟨(R u92 Z1005 92),Z5866,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨(R Z2187 u110 110),(R Z7086 u88 88),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3196,(R Z7768 u118 118),Z3196,Z3196⟩,Z4658⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z5055 u12 12) u76 76),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z6362 u88 88),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u113 Z2536 113),Z7262,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3488⟩,⟨⟨(R u90 Z491 90),(R Z5315 u22 22),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6636 u44 44) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7530 u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3760⟩,⟨⟨(R u79 Z750 79),Z5706,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z2035 36),Z6970,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3012,Z7696,Z3012,Z3012⟩,Z4146⟩,⟨⟨Z1074,(R Z6086 u110 110),Z1074,Z1074⟩,⟨(R (R Z2290 u76 76) u100 100),Z7106,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u63 Z3241 63),(R (R Z7798 u44 44) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R (R Z4916 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5127,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1493,Z6410,Z1493,Z1493⟩,⟨(R u113 Z2571 113),(R Z7289 u110 110),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3553⟩,⟨⟨Z618,(R Z5371 u22 22),Z618,Z618⟩,⟨Z1808,Z6664,Z1808,Z1808⟩,⟨Z2859,(R (R Z7549 u88 88) u104 104),Z2859,Z2859⟩,Z3826⟩,⟨⟨Z811,Z5818,Z811,Z811⟩,⟨Z2112,(R Z7023 u110 110),Z2112,Z2112⟩,⟨(R Z3093 u28 28),(R (R Z7723 u44 44) u110 110),(R Z3093 u28 28),(R Z3093 u28 28)⟩,(R Z4270 u22 22)⟩,⟨⟨Z1154,(R Z6155 u110 110),Z1154,Z1154⟩,⟨Z2349,(R Z7148 u110 110),Z2349,Z2349⟩,⟨(R u127 Z3263 127),(R (R Z7824 u44 44) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R (R (R Z4937 u12 12) u22 22) u76 76)⟩⟩,⟨⟨⟨(R u15 (R u8 Z308 8) 15),Z5189,(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨(R u90 Z1531 90),Z6538,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2647,(R Z7449 u110 110),Z2647,Z2647⟩,Z3635⟩,⟨⟨Z688,(R Z5415 u22 22),Z688,Z688⟩,⟨(R (R u36 Z1839 36) u44 44),(R (R Z6694 u110 110) u118 118),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨(R u49 Z2921 49),(R (R Z7566 u88 88) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3866⟩,⟨⟨Z913,Z5836,Z913,Z913⟩,⟨Z2146,(R Z7048 u44 44),Z2146,Z2146⟩,⟨(R u63 Z3127 63),(R (R Z7749 u44 44) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4498⟩,⟨⟨(R Z1260 u26 26),(R Z6207 u104 104),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7181 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3295 127),(R (R Z7846 u44 44) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩,(R (R Z4991 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5037 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z1332 90),Z6282,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u49 Z2518 49),Z7245,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3399⟩,⟨⟨(R u65 Z437 65),(R Z5266 u20 20),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6586 u110 110),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2719 49),(R (R Z7517 u44 44) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3706⟩,⟨⟨(R u15 Z732 15),Z5503,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1977,(R Z6948 u88 88),Z1977,Z1977⟩,⟨(R Z2991 u26 26),(R Z7626 u44 44),(R Z2991 u26 26),(R Z2991 u26 26)⟩,(R (R Z4078 u12 12) u76 76)⟩,⟨⟨Z1038,Z5915,Z1038,Z1038⟩,⟨Z2217,(R (R Z7090 u44 44) u88 88),Z2217,Z2217⟩,⟨Z3201,(R Z7779 u104 104),Z3201,Z3201⟩,Z4694⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5062 u20 20),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R (R Z6374 u88 88) u104 104),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u49 Z2542 49),(R Z7272 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3495⟩,⟨⟨Z503,(R Z5324 u22 22),Z503,Z503⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6642 u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2824 63),(R (R Z7535 u88 88) u110 110),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3764⟩,⟨⟨(R u79 Z757 79),Z5731,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u8 Z2039 8),Z6989,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u63 Z3031 63),(R Z7703 u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z4178⟩,⟨⟨Z1119,Z6110,Z1119,Z1119⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z7121 u104 104),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u127 Z3249 127),(R Z7802 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R (R Z4920 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,Z5144,Z247,Z247⟩,⟨Z1497,(R Z6432 u44 44),Z1497,Z1497⟩,⟨(R u49 Z2598 49),(R Z7355 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3595⟩,⟨⟨(R u79 Z645 79),(R Z5395 u22 22),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1814 u100 100),(R (R Z6673 u44 44) u110 110),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2878,(R Z7554 u88 88),Z2878,Z2878⟩,Z3842⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5822,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2121,(R (R Z7029 u44 44) u118 118),Z2121,Z2121⟩,⟨Z3105,(R Z7727 u110 110),Z3105,Z3105⟩,(R Z4302 u22 22)⟩,⟨⟨(R Z1179 u88 88),(R Z6162 u118 118),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2355,(R Z7155 u104 104),Z2355,Z2355⟩,⟨(R u63 Z3267 63),(R (R (R Z7828 u104 104) u110 110) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩,(R (R (R Z4949 u12 12) u22 22) u76 76)⟩⟩,⟨⟨⟨(R u79 Z341 79),(R (R Z5197 u20 20) u22 22),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1535,Z6547,Z1535,Z1535⟩,⟨(R Z2669 u20 20),(R Z7461 u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3642⟩,⟨⟨Z694,Z5440,Z694,Z694⟩,⟨(R Z1894 u38 38),(R Z6703 u118 118),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2940 113),Z7591,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3875⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z5846,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z2156,Z7057,Z2156,Z2156⟩,⟨(R u127 Z3153 127),(R Z7753 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4530⟩,⟨⟨Z1280,(R Z6218 u110 110),Z1280,Z1280⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7205 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3299 127),(R Z7850 u110 110),(R u127 Z3299 127),(R u127 Z3299 127)⟩,(R (R Z5001 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5042 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1341,Z6310,Z1341,Z1341⟩,⟨(R u113 Z2527 113),Z7251,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3420⟩,⟨⟨(R u65 Z450 65),(R Z5295 u20 20),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1606,(R Z6602 u104 104),Z1606,Z1606⟩,⟨(R u113 Z2744 113),(R Z7521 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3742⟩,⟨⟨(R u79 Z742 79),Z5606,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2015,(R (R Z6954 u44 44) u88 88),Z2015,Z2015⟩,⟨(R u90 Z2998 90),Z7631,(R u90 Z2998 90),(R u90 Z2998 90)⟩,(R (R Z4106 u12 12) u76 76)⟩,⟨⟨(R Z1048 u22 22),Z6038,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2237,(R Z7094 u88 88),Z2237,Z2237⟩,⟨(R Z3225 u118 118),(R (R Z7789 u44 44) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩,Z4714⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5083 u22 22),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1447,(R (R Z6382 u44 44) u88 88),Z1447,Z1447⟩,⟨(R u49 Z2546 49),(R (R Z7276 u104 104) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3506⟩,⟨⟨Z512,(R Z5348 u22 22),Z512,Z512⟩,⟨(R (R Z1737 u2 2) u38 38),(R (R Z6648 u104 104) u118 118),(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨(R u127 Z2840 127),(R (R Z7539 u88 88) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3774⟩,⟨⟨(R u15 Z762 15),Z5740,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u8 Z2050 8),(R Z7002 u104 104),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u127 Z3049 127),Z7709,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4194 u20 20)⟩,⟨⟨(R (R Z1126 u88 88) u118 118),Z6130,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2338,Z7129,Z2338,Z2338⟩,⟨(R u127 Z3253 127),(R Z7812 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R (R (R Z4925 u12 12) u20 20) u76 76)⟩⟩,⟨⟨⟨(R u102 Z282 102),Z5174,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1504,(R Z6506 u104 104),Z1504,Z1504⟩,⟨(R u113 Z2622 113),(R (R Z7381 u104 104) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3613⟩,⟨⟨(R u79 Z656 79),(R Z5401 u22 22),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u36 (R u4 Z1822 4) 36),(R Z6679 u44 44),(R u36 (R u4 Z1822 4) 36),(R u36 (R u4 Z1822 4) 36)⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z7558 u44 44) u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3849⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5828,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2134,(R Z7033 u110 110),Z2134,Z2134⟩,⟨Z3111,Z7731,Z3111,Z3111⟩,Z4438⟩,⟨⟨Z1191,Z6174,Z1191,Z1191⟩,⟨Z2364,(R (R Z7163 u44 44) u110 110),Z2364,Z2364⟩,⟨(R u63 Z3271 63),(R (R Z7832 u104 104) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩,(R (R Z4960 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z349 u72 72),(R Z5210 u20 20),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1540,(R Z6555 u110 110),Z1540,Z1540⟩,⟨Z2686,(R (R Z7472 u104 104) u118 118),Z2686,Z2686⟩,Z3661⟩,⟨⟨Z702,Z5451,Z702,Z702⟩,⟨(R u102 Z1900 102),(R Z6887 u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2952 113),Z7596,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3881⟩,⟨⟨Z960,Z5855,Z960,Z960⟩,⟨Z2170,Z7072,Z2170,Z2170⟩,⟨(R u127 Z3164 127),(R (R Z7759 u44 44) u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4546⟩,⟨⟨(R u92 (R u90 Z1317 90) 92),(R Z6226 u118 118),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2454,(R Z7209 u88 88),Z2454,Z2454⟩,Z3320,(R (R Z5007 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R (R Z5051 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1364 u28 28),(R Z6331 u44 44),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2531 113),(R Z7255 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3456⟩,⟨⟨(R (R (R Z480 u2 2) u12 12) u26 26),(R Z5309 u20 20),(R (R (R Z480 u2 2) u12 12) u26 26),(R (R (R Z480 u2 2) u12 12) u26 26)⟩,⟨Z1630,Z6627,Z1630,Z1630⟩,⟨(R Z2775 u22 22),(R (R Z7526 u44 44) u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3749⟩,⟨⟨(R u79 Z746 79),Z5693,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2025 u104 104),(R Z6958 u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u90 Z3006 90),(R Z7692 u44 44),(R u90 Z3006 90),(R u90 Z3006 90)⟩,(R (R Z4118 u12 12) u76 76)⟩,⟨⟨Z1063,Z6062,Z1063,Z1063⟩,⟨Z2269,Z7099,Z2269,Z2269⟩,⟨(R (R Z3229 u110 110) u118 118),(R Z7794 u118 118),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩,(R (R (R Z4905 u12 12) u22 22) u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5095,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1470,(R (R Z6394 u88 88) u118 118),Z1470,Z1470⟩,⟨(R u49 Z2550 49),(R (R Z7283 u44 44) u110 110),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3536⟩,⟨⟨(R u79 Z551 79),(R Z5365 u22 22),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1762 u100 100),(R Z6655 u44 44),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u127 Z2849 127),(R Z7545 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3814⟩,⟨⟨(R u79 Z787 79),Z5749,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2107,(R (R Z7018 u104 104) u110 110),Z2107,Z2107⟩,⟨(R u127 Z3062 127),(R (R Z7716 u104 104) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4238 u20 20)⟩,⟨⟨Z1130,Z6147,Z1130,Z1130⟩,⟨(R Z2343 u110 110),(R Z7135 u118 118),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3257 127),(R Z7820 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R (R (R Z4933 u12 12) u20 20) u76 76)⟩⟩,⟨⟨⟨(R u102 Z292 102),Z5183,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1525 u22 22) u26 26),Z6522,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2633 113),(R (R Z7406 u44 44) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3617⟩,⟨⟨(R u79 Z660 79),(R Z5411 u22 22),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u36 Z1830 36),(R Z6688 u44 44),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z7562 u88 88) u110 110) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩,Z3860⟩,⟨⟨(R (R (R Z888 u2 2) u20 20) u26 26),Z5832,(R (R (R Z888 u2 2) u20 20) u26 26),(R (R (R Z888 u2 2) u20 20) u26 26)⟩,⟨Z2142,(R Z7039 u88 88),Z2142,Z2142⟩,⟨(R u92 Z3115 92),(R Z7739 u118 118),(R u92 Z3115 92),(R u92 Z3115 92)⟩,Z4470⟩,⟨⟨Z1235,Z6194,Z1235,Z1235⟩,⟨(R Z2372 u38 38),(R (R Z7168 u110 110) u118 118),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3291 127),(R Z7842 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩,(R (R Z4965 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u8 (R u4 Z372 4) 8),(R Z5218 u20 20),(R u8 (R u4 Z372 4) 8),(R u8 (R u4 Z372 4) 8)⟩,⟨(R u90 Z1544 90),(R Z6563 u118 118),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R Z2696 u100 100),Z7487,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3680⟩,⟨⟨(R Z719 u110 110),Z5462,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1923,Z6895,Z1923,Z1923⟩,⟨Z2965,(R (R Z7613 u44 44) u104 104),Z2965,Z2965⟩,Z3931⟩,⟨⟨Z967,Z5859,Z967,Z967⟩,⟨Z2178,Z7079,Z2178,Z2178⟩,⟨Z3177,(R (R Z7764 u110 110) u118 118),Z3177,Z3177⟩,Z4636⟩,⟨⟨(R u90 Z1322 90),Z6242,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2479 u44 44),(R (R Z7213 u88 88) u118 118),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3326,(R (R Z5011 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22308 ok22308)
