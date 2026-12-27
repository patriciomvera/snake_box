import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s22099 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85769960259608) (lf 57349) (lf 57349)) (node (lf 11142112670088899641358) (lf 117661569302606) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 134705007206597) (lf 936846584397053964) (lf 134705007206597) (lf 134705007206597)) (lf 1007727)) (node (node (lf 15944059559947) (lf 116554675683352) (lf 15944059559947) (lf 15944059559947)) (node (lf 4362543129) (lf 860288693024784392) (lf 4362543129) (lf 4362543129)) (node (lf 105181121531399715726983196) (lf 8560181044298291658772) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 3162407)) (node (node (lf 1237015) (lf 864783492532666408) (lf 1237015) (lf 1237015)) (node (lf 125357547602052) (lf 882803388063408178) (lf 125357547602052) (lf 125357547602052)) (node (lf 13282160193960349040680) (lf 114356457701424) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3277149)) (node (node (lf 2214830097) (lf 100063611813942) (lf 2214830097) (lf 2214830097)) (node (lf 8781650092016033906830) (lf 666607514862911496) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662515) (lf 7674755369545411149892) (lf 16443662515) (lf 16443662515)) (lf 1080943082922508304))) (node (node (node (lf 73733) (lf 95663954444312) (lf 73733) (lf 73733)) (node (lf 11216124826914795094032) (lf 983136) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1108007568553951382) (lf 1098986069003108364) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2105473)) (node (node (lf 13892968591) (lf 756690504405811228) (lf 13892968591) (lf 13892968591)) (node (lf 1414197357364863002) (lf 91265840758796) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 106390194929471084095471648) (lf 9003056024455457079316) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3506491)) (node (node (lf 6107144219) (lf 927833888658145320) (lf 6107144219) (lf 6107144219)) (node (lf 50033081294923) (lf 105015709368376) (lf 50033081294923) (lf 50033081294923)) (node (lf 1958123) (lf 7453367409167124955186) (lf 1958123) (lf 1958123)) (lf 3178861)) (node (node (lf 10846928735012546469894) (lf 954865381221695546) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 132505178595473) (lf 1044909887320358920) (lf 132505178595473) (lf 132505178595473)) (node (lf 138554908754132) (lf 9002947967751213940810) (lf 138554908754132) (lf 138554908754132)) (lf 819734303461523472))) (node (node (node (lf 9597689991) (lf 102261024309272) (lf 9597689991) (lf 9597689991)) (node (lf 7852154901) (lf 131948912312396) (lf 7852154901) (lf 7852154901)) (node (lf 104576584825608357357895706) (lf 828743699055116308) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3219847)) (node (node (lf 114358941237384) (lf 10469605404) (lf 114358941237384) (lf 114358941237384)) (node (lf 516151) (lf 801722101760671764) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 936839989206581286) (lf 7315726437) (lf 7315726437)) (lf 3211591)) (node (node (lf 10478164982626875817996) (lf 131953073193006) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 51132458688581) (lf 990900776048754758) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194343) (lf 8560235103986494619698) (lf 16175194343) (lf 16175194343)) (lf 3375481)) (node (node (lf 1384489) (lf 12885688384) (lf 1384489) (lf 1384489)) (node (lf 133605361361107) (lf 9002920909869565952008) (lf 133605361361107) (lf 133605361361107)) (lf 70926621024313) (lf 9664462864))) (node (node (node (lf 92918464454791) (lf 14362001432) (lf 92918464454791) (lf 92918464454791)) (node (lf 135801968418983) (lf 1135023662652391508) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555816989) (lf 9002812830075578630164) (lf 53332555816989) (lf 53332555816989)) (lf 3408153)) (node (node (lf 12013756563) (lf 954848890963263516) (lf 12013756563) (lf 12013756563)) (node (lf 581699) (lf 1098959680724262932) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 101162317971504) (lf 7047274535) (lf 7047274535)) (lf 3211601)) (node (node (lf 778263) (lf 95665565466670) (lf 778263) (lf 778263)) (node (lf 1695823) (lf 1098992666073096272) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991730552880) (lf 8117477220718175928376) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3539327)) (node (node (lf 128105521160359) (lf 981890278326222912) (lf 128105521160359) (lf 128105521160359)) (node (lf 6241820741) (lf 81371108376588) (lf 6241820741) (lf 6241820741)) (lf 9298289549712696230074) (lf 79172891050000)))) (node (node (node (node (lf 155659) (lf 864783491727163416) (lf 155659) (lf 155659)) (node (lf 1071961176664227982) (lf 13825409102) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098999269653364932) (lf 909828284765110284) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2105595)) (node (node (lf 9887797112474035109892) (lf 1135024762163740696) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8120639513) (lf 909832137216704520) (lf 8120639513) (lf 8120639513)) (node (lf 138553297944732) (lf 9002920916466635718676) (lf 138553297944732) (lf 138553297944732)) (lf 3211569)) (node (node (lf 12282159251) (lf 113260972589096) (lf 12282159251) (lf 12282159251)) (node (lf 12027736550504854511682) (lf 909832140035276850) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132506789404841) (lf 120953527566384) (lf 132506789404841) (lf 132506789404841)) (lf 3440993)) (node (node (lf 4362346521) (lf 981884780768084022) (lf 4362346521) (lf 4362346521)) (node (lf 44535523155985) (lf 7453151213295266594824) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846315699) (lf 8117504248913009967172) (lf 16846315699) (lf 16846315699)) (lf 702640713149677584))) (node (node (node (lf 4630618117) (lf 837769590141796376) (lf 4630618117) (lf 4630618117)) (node (lf 7717969971) (lf 16912449656) (lf 7717969971) (lf 7717969971)) (node (lf 8120967255) (lf 1098989367538040844) (lf 8120967255) (lf 8120967255)) (lf 8658067521)) (node (node (lf 26939175854093) (lf 7084333436405832597532) (lf 26939175854093) (lf 26939175854093)) (node (lf 1532059) (lf 101161445556236) (lf 1532059) (lf 1532059)) (node (lf 942183) (lf 1044926379994775590) (lf 942183) (lf 942183)) (lf 3408193)) (node (node (lf 12550643867) (lf 102266258800686) (lf 12550643867) (lf 12550643867)) (node (lf 99739700883462732043010058) (lf 891820484734795844) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68727060930667) (lf 8560172053591711318066) (lf 68727060930667) (lf 68727060930667)) (lf 3285391)) (node (node (lf 100617059377319) (lf 954865383637680186) (lf 100617059377319) (lf 100617059377319)) (node (lf 131955422773392) (lf 7453286321284087955464) (lf 131955422773392) (lf 131955422773392)) (node (lf 8121147447) (lf 8560280156475442823248) (lf 8121147447) (lf 8121147447)) (lf 837748703581650960))) (node (node (node (lf 11208351879) (lf 105558217064472) (lf 11208351879) (lf 11208351879)) (node (lf 1387172460663029780) (lf 138546787582028) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 138003542139035) (lf 990873288056373268) (lf 138003542139035) (lf 138003542139035)) (lf 3211529)) (node (node (lf 1204243) (lf 131951865233436) (lf 1204243) (lf 1204243)) (node (lf 1564855) (lf 891817739512496148) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 828760191729549360) (lf 7852630117) (lf 7852630117)) (lf 3342663)) (node (node (lf 14832345243) (lf 95663954690094) (lf 14832345243) (lf 14832345243)) (node (lf 51132458688525) (lf 1098987173548294214) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943791) (lf 9003056040948131495986) (lf 16040943791) (lf 16040943791)) (lf 3473785)) (node (node (lf 7046766631) (lf 954868679756578880) (lf 7046766631) (lf 7046766631)) (node (lf 8929188018558074372242) (lf 9002947931467330224136) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 8389615723) (lf 79171280273424))) (node (node (node (lf 756683911430455428) (lf 983064) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 9076653868811560468630) (lf 1080981566367072342) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555767885) (lf 7674674278363839266836) (lf 53332555767885) (lf 53332555767885)) (lf 3440925)) (node (node (lf 1220629) (lf 981870488727535644) (lf 1220629) (lf 1220629)) (node (lf 1630403) (lf 105015306240048) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 945863679390810160) (lf 16577798375) (lf 16577798375)) (lf 3162451)) (node (node (lf 1319063) (lf 837769591349788726) (lf 1319063) (lf 1319063)) (node (lf 131405666967755) (lf 1044956066809110620) (lf 131405666967755) (lf 131405666967755)) (node (lf 140753663541480) (lf 8117504242315940200504) (lf 140753663541480) (lf 140753663541480)) (lf 1597560)) (node (node (lf 127555698237606) (lf 1135012667535917120) (lf 127555698237606) (lf 127555698237606)) (node (lf 5704818709) (lf 1098969576328445964) (lf 5704818709) (lf 5704818709)) (lf 14020102025499227619420) (lf 756690501989793816)))) (node (node (node (node (lf 1204357) (lf 92367030124568) (lf 1204357) (lf 1204357)) (node (lf 35737416622097) (lf 14228062292) (lf 35737416622097) (lf 35737416622097)) (node (lf 1098999269653250196) (lf 1044936275599491084) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2056439)) (node (node (lf 5301985295) (lf 8053850136) (lf 5301985295) (lf 5301985295)) (node (lf 106115288719529) (lf 990866691188293640) (lf 106115288719529) (lf 106115288719529)) (node (lf 794719) (lf 936830093601931284) (lf 794719) (lf 794719)) (lf 3506485)) (node (node (lf 14429905047) (lf 11275075624) (lf 14429905047) (lf 14429905047)) (node (lf 98531217821735768159698950) (lf 1044940128856637490) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080992019110461608) (lf 7231952437086679138354) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3162467)) (node (node (lf 6510092321) (lf 1135007169977974838) (lf 6510092321) (lf 6510092321)) (node (lf 62128917192781) (lf 9002677715489687502856) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389599349) (lf 945863681135755332) (lf 8389599349) (lf 8389599349)) (lf 7600815242275805528080))) (node (node (node (lf 10000343173) (lf 100062001020952) (lf 10000343173) (lf 10000343173)) (node (lf 133053390700723) (lf 981901273039798348) (lf 133053390700723) (lf 133053390700723)) (node (lf 6510256153) (lf 1098992666072973324) (lf 6510256153) (lf 6510256153)) (lf 8657969249)) (node (node (lf 44533509398541) (lf 7084369465202851627036) (lf 44533509398541) (lf 44533509398541)) (node (lf 1532061) (lf 114355585286156) (lf 1532061) (lf 1532061)) (node (lf 1925349) (lf 7674674288259443916838) (lf 1925349) (lf 1925349)) (lf 3547567)) (node (node (lf 12550627467) (lf 864786792409727022) (lf 12550627467) (lf 12550627467)) (node (lf 129207314800843) (lf 990899676537126980) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314408012) (lf 8117477217419641045042) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3482023)) (node (node (lf 127005875314855) (lf 981886981401952314) (lf 127005875314855) (lf 127005875314855)) (node (lf 102158438020456222141603906) (lf 9002812823478508863496) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781943) (lf 9003056057440805912656) (lf 16577781943) (lf 16577781943)) (lf 7896071233846752313360))) (node (node (node (lf 13356032135) (lf 981890277923356696) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730989123407855638) (lf 113257751511118) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 7231925398996240449556) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244301)) (node (node (lf 5570256915) (lf 981870486714155036) (lf 5570256915) (lf 5570256915)) (node (lf 11806492703664705568816) (lf 936853735786283028) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 958565) (lf 990889780730806320) (lf 958565) (lf 958565)) (lf 3260747)) (node (node (lf 990879889489084564) (lf 954858784957300782) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 44535388872717) (lf 990902975072010314) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855513644349823500462) (lf 7674728341350577111096) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3391869)) (node (node (lf 3825606697) (lf 927847082797678656) (lf 3825606697) (lf 3825606697)) (node (lf 6241820755) (lf 81367081844748) (lf 6241820755) (lf 6241820755)) (lf 16980599027) (lf 927820696129224720))) (node (node (node (lf 1138699) (lf 117653516156952) (lf 1138699) (lf 1138699)) (node (lf 3825655833) (lf 131949449314400) (lf 3825655833) (lf 3825655833)) (node (lf 53332555702301) (lf 828743702544842772) (lf 53332555702301) (lf 53332555702301)) (lf 3440927)) (node (node (lf 83418980732527781374738436) (lf 1134992876326813724) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11953940565911115702338) (lf 111063492804656) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16040911015) (lf 1098986069003108400) (lf 16040911015) (lf 16040911015)) (lf 3342675)) (node (node (lf 1269903) (lf 864791190456238134) (lf 1269903) (lf 1269903)) (node (lf 131405532717255) (lf 127550597431391) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663492304) (lf 9002956965054864048184) (lf 140753663492304) (lf 140753663492304)) (lf 819734300642705424)) (node (node (lf 1532079) (lf 14227767372) (lf 1532079) (lf 1532079)) (node (lf 64327672045589) (lf 111055640854540) (lf 64327672045589) (lf 64327672045589)) (lf 16980599005) (lf 10469212184)))) (node (node (node (node (lf 873778601320824964) (lf 864786790262095896) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 62126769446953) (lf 14362280022) (lf 62126769446953) (lf 62126769446953)) (node (lf 118211661586583) (lf 936856480001851404) (lf 118211661586583) (lf 118211661586583)) (lf 2023615)) (node (node (lf 13892722831) (lf 138546787581976) (lf 13892722831) (lf 13892722831)) (node (lf 12886417576) (lf 1098953083654234120) (lf 12886417576) (lf 12886417576)) (node (lf 1827035) (lf 8560280123490093989908) (lf 1827035) (lf 1827035)) (lf 3522871)) (node (node (lf 2214797321) (lf 927833887450169384) (lf 2214797321) (lf 2214797321)) (node (lf 963883583311200390) (lf 1098976173398679602) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449976939) (lf 8117396152626348228658) (lf 7449976939) (lf 7449976939)) (lf 3211625)) (node (node (lf 105563922071696) (lf 12483035194) (lf 105563922071696) (lf 105563922071696)) (node (lf 12396716473473078771788) (lf 8560036922513145774088) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 139104664576213) (lf 9002947965552190685254) (lf 139104664576213) (lf 139104664576213)) (lf 7895990169053459496976))) (node (node (node (lf 1105927) (lf 12482723864) (lf 1105927) (lf 1105927)) (node (lf 466995) (lf 117655797940300) (lf 466995) (lf 466995)) (node (lf 1549291054145634328) (lf 134148204101644) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 17248952513)) (node (node (lf 114908697059465) (lf 7822284264148849655836) (lf 114908697059465) (lf 114908697059465)) (node (lf 2072733) (lf 127550328922124) (lf 2072733) (lf 2072733)) (node (lf 1990887) (lf 8560199068592405823526) (lf 1990887) (lf 1990887)) (lf 3260741)) (node (node (lf 1286173) (lf 116559910174766) (lf 1286173) (lf 1286173)) (node (lf 1053962173196812426) (lf 1098986074036666436) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211023) (lf 8560226096787239862322) (lf 7584211023) (lf 7584211023)) (lf 3195253)) (node (node (lf 1035927981531660455) (lf 12885524544) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 102158438020456222074355730) (lf 828737105475076104) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528440295481) (lf 1099005860212736104) (lf 66528440295481) (lf 66528440295481)) (lf 113259361976336))) (node (node (node (lf 9740061023700435124228) (lf 1135012667535654936) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 135802102669491) (lf 963886874932985940) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 7748434233061047418900) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3457297)) (node (node (lf 12013707411) (lf 927827291588378652) (lf 12013707411) (lf 12013707411)) (node (lf 12953526433) (lf 1044940126843371540) (lf 12953526433) (lf 12953526433)) (node (lf 16443547845) (lf 909828284765110320) (lf 16443547845) (lf 16443547845)) (lf 3457359)) (node (node (lf 221207) (lf 8855401021365870575662) (lf 221207) (lf 221207)) (node (lf 59929625468997) (lf 945870277333106768) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129722695729) (lf 9002893914660080746552) (lf 62129722695729) (lf 62129722695729)) (lf 3359103)) (node (node (lf 7046897705) (lf 9298113881832055013440) (lf 7046897705) (lf 7046897705)) (node (lf 51132995625029) (lf 891794094777597964) (lf 51132995625029) (lf 51132995625029)) (lf 16846315707) (lf 8855401004873196158992))) (node (node (node (lf 1171595) (lf 138546787221528) (lf 1171595) (lf 1171595)) (node (lf 66524816023607) (lf 74773166129160) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718556701) (lf 882786898073387028) (lf 68725718556701) (lf 68725718556701)) (lf 3227941)) (node (node (lf 116558702747794) (lf 100066832859176) (lf 116558702747794) (lf 116558702747794)) (node (lf 97926681115943859833552900) (lf 127556167467056) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908841) (lf 111057922768944) (lf 1908841) (lf 1908841)) (lf 3277145)) (node (node (lf 1564823) (lf 12214599734) (lf 1564823) (lf 1564823)) (node (lf 8781650092566125297862) (lf 666607512983797768) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7718199347) (lf 1044936275868319800) (lf 7718199347) (lf 7718199347)) (lf 79169937670160)) (node (node (lf 1925307) (lf 16107044940) (lf 1925307) (lf 1925307)) (node (lf 121510330785941) (lf 127550328537100) (lf 121510330785941) (lf 121510330785941)) (lf 16980549853) (lf 963856087935844376))))) (node (node (node (node (node (lf 90117) (lf 1134992876326060056) (lf 90117) (lf 90117)) (node (lf 11142328850567594819598) (lf 119860592590926) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121510330671253) (lf 990889780730806284) (lf 121510330671253) (lf 121510330671253)) (lf 1007711)) (node (node (lf 42333143965709) (lf 1080980466318344216) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120705081) (lf 882810539452432392) (lf 8120705081) (lf 8120705081)) (node (lf 139103053766869) (lf 891794097328144404) (lf 139103053766869) (lf 139103053766869)) (lf 3211559)) (node (node (lf 3691192343) (lf 864783493874843688) (lf 3691192343) (lf 3691192343)) (node (lf 1026937276495052932) (lf 882810542271004722) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282196222757368004648) (lf 1098992666072973360) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3318163)) (node (node (lf 4362346525) (lf 927841585239539766) (lf 4362346525) (lf 4362346525)) (node (lf 1712209) (lf 6567707497755597504520) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 8117477227315245695044) (lf 16577880275) (lf 16577880275)) (lf 79172890460176))) (node (node (node (lf 4630585349) (lf 1080959575597105176) (lf 4630585349) (lf 4630585349)) (node (lf 11216124835161333628944) (lf 16912449632) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1108007568553853078) (lf 936859778536783884) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8658067577)) (node (node (lf 7600842263877932630150) (lf 7822176177757792567324) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1532083) (lf 105015306240012) (lf 1532083) (lf 1532083)) (node (lf 843877) (lf 1098959680724369428) (lf 843877) (lf 843877)) (lf 3522875)) (node (node (lf 6107389979) (lf 1080956277062631464) (lf 6107389979) (lf 6107389979)) (node (lf 58829174317131) (lf 101162318291000) (lf 58829174317131) (lf 58829174317131)) (node (lf 16846250187) (lf 7674728338052042227762) (lf 16846250187) (lf 16846250187)) (lf 3195245)) (node (node (lf 10847144912193109426215) (lf 102261024456762) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 16107839694) (lf 1098953083654111240) (lf 16107839694) (lf 16107839694)) (node (lf 134706416615636) (lf 990902975944425546) (lf 134706416615636) (lf 134706416615636)) (lf 819734305072136208))) (node (node (node (lf 10134560903) (lf 1080966172666970136) (lf 10134560903) (lf 10134560903)) (node (lf 466965) (lf 8053850188) (lf 466965) (lf 466965)) (node (lf 121510733439179) (lf 882786895388868628) (lf 121510733439179) (lf 121510733439179)) (lf 3285391)) (node (node (lf 114359947894926) (lf 117658213859356) (lf 114359947894926) (lf 114359947894926)) (node (lf 516143) (lf 860285395295158292) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 9002947947960004640806) (lf 7852597349) (lf 7852597349)) (lf 3227975)) (node (node (lf 10478164982626875768844) (lf 11677925422) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 59928551710789) (lf 1044943978019749958) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194319) (lf 9002956961756329164850) (lf 16175194319) (lf 16175194319)) (lf 3408249)) (node (node (lf 3288670247) (lf 131954281152576) (lf 3288670247) (lf 3288670247)) (node (lf 120410819158163) (lf 8117504215927661133832) (lf 120410819158163) (lf 120410819158163)) (lf 8121032761) (lf 131951059927056))) (node (node (node (lf 92918464454789) (lf 14630469656) (lf 92918464454789) (lf 92918464454789)) (node (lf 7010591510958326464662) (lf 1080981565830070358) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605909) (lf 7231952420594004721684) (lf 68725718605909) (lf 68725718605909)) (lf 3424537)) (node (node (lf 14161240211) (lf 9298113862040845713436) (lf 14161240211) (lf 14161240211)) (node (lf 614467) (lf 860288695038050342) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 1098979471933243440) (lf 7449927751) (lf 7449927751)) (lf 3244369)) (node (node (lf 778255) (lf 1135002771931267118) (lf 778255) (lf 778255)) (node (lf 100949364644900102929465358) (lf 990907373118521426) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192074449) (lf 909828287046959160) (lf 132507192074449) (lf 132507192074449)) (lf 13087408144)) (node (node (lf 128104447402121) (lf 981890279936835648) (lf 128104447402121) (lf 128104447402121)) (node (lf 7852499029) (lf 1098959680723648524) (lf 7852499029) (lf 7852499029)) (lf 2072701) (lf 1134986279256850448)))) (node (node (node (node (lf 9518817189505810874372) (lf 11274616856) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 35737416622121) (lf 117661971955796) (lf 35737416622121) (lf 35737416622121)) (node (lf 990909030104334484) (lf 936849882931986444) (lf 990909030104334484) (lf 990909030104334484)) (lf 2105591)) (node (node (lf 1171471) (lf 119853210615832) (lf 1171471) (lf 1171471)) (node (lf 35737953443865) (lf 909801897895477256) (lf 35737953443865) (lf 35737953443865)) (node (lf 1135028616763703452) (lf 7748569341049868779540) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3244337)) (node (node (lf 14429642899) (lf 116559507521576) (lf 14429642899) (lf 14429642899)) (node (lf 12027664488512300269574) (lf 936846585403932722) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132506789388457) (lf 1098999263142838320) (lf 132506789388457) (lf 132506789388457)) (lf 3473761)) (node (node (lf 6509830169) (lf 100063611977782) (lf 6509830169) (lf 6509830169)) (node (lf 62128917192783) (lf 7674512142180183867400) (lf 62128917192783) (lf 62128917192783)) (node (lf 16309182643) (lf 8560226106682844512324) (lf 16309182643) (lf 16309182643)) (lf 702640714760290320))) (node (node (node (lf 172037) (lf 864791188308672536) (lf 172037) (lf 172037)) (node (lf 7718002739) (lf 113256140750924) (lf 7718002739) (lf 7718002739)) (node (lf 6510272537) (lf 990906273405468684) (lf 6510272537) (lf 6510272537)) (lf 8658034801)) (node (node (lf 26939175854089) (lf 783712103512260636) (lf 26939175854089) (lf 26939175854089)) (node (lf 2056379) (lf 107758515421196) (lf 2056379) (lf 2056379)) (node (lf 942187) (lf 7231925408891845099558) (lf 942187) (lf 942187)) (lf 3440961)) (node (node (lf 14698127515) (lf 837765194645454894) (lf 14698127515) (lf 14698127515)) (node (lf 99740291179273090748661770) (lf 909834883244310596) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129722712141) (lf 9002893911361545863218) (lf 62129722712141) (lf 62129722712141)) (lf 3375473)) (node (node (lf 96218610196615) (lf 963872581281824826) (lf 96218610196615) (lf 96218610196615)) (node (lf 16107839632) (lf 7674647250169005228040) (lf 16107839632) (lf 16107839632)) (node (lf 16577880279) (lf 990906274479308880) (lf 16577880279) (lf 16577880279)) (lf 105562780467216))) (node (node (node (lf 13355835527) (lf 927847081589604376) (lf 13355835527) (lf 13355835527)) (node (lf 1499191) (lf 8043744299713359953998) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 1044916484390125588) (lf 138003407855819) (lf 138003407855819)) (lf 3293449)) (node (node (lf 3422724115) (lf 10469965852) (lf 3422724115) (lf 3422724115)) (node (lf 1564847) (lf 891794096455729172) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 882803388063301680) (lf 7315693637) (lf 7315693637)) (lf 3162443)) (node (node (lf 10805813397) (lf 95665565302830) (lf 10805813397) (lf 10805813397)) (node (lf 59928551710733) (lf 1098987168514957382) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911055) (lf 1098976173398786098) (lf 16040911055) (lf 16040911055)) (lf 3187075)) (node (node (lf 26940786663433) (lf 105559559340096) (lf 26940786663433) (lf 26940786663433)) (node (lf 8929206032956583854226) (lf 1044909887589253128) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 8389615707) (lf 1080943082922934288))) (node (node (node (lf 92368171745412) (lf 16912449560) (lf 92368171745412) (lf 92368171745412)) (node (lf 1515577) (lf 1135024762164019286) (lf 1515577) (lf 1515577)) (node (lf 68725987057749) (lf 7748461254658811691028) (lf 68725987057749) (lf 68725987057749)) (lf 3490077)) (node (node (lf 1946361877) (lf 9298140883638609985564) (lf 1946361877) (lf 1946361877)) (node (lf 1663171) (lf 105015708942384) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 990899676335603760) (lf 15638257863) (lf 15638257863)) (lf 3195219)) (node (node (lf 1319055) (lf 837769592691966006) (lf 1319055) (lf 1319055)) (node (lf 114912858300559) (lf 120953527591004) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507124957392) (lf 8560226100085774745656) (lf 132507124957392) (lf 132507124957392)) (lf 702640708586242064)) (node (node (lf 127554691580040) (lf 1080969471739166784) (lf 127554691580040) (lf 127554691580040)) (node (lf 7852433429) (lf 101158828245004) (lf 7852433429) (lf 7852433429)) (lf 14020102025499227553884) (lf 783712100156669976)))) (node (node (node (node (lf 1138823) (lf 1134999473395925016) (lf 1138823) (lf 1138823)) (node (lf 62126769446959) (lf 119861129461846) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 101162317971468) (lf 1761367) (lf 1761367)) (lf 2056431)) (node (node (lf 9731956875) (lf 138546787385368) (lf 9731956875) (lf 9731956875)) (node (lf 105565532897448) (lf 1044940126038065160) (lf 105565532897448) (lf 105565532897448)) (node (lf 778331) (lf 9002947938064399990804) (lf 778331) (lf 778331)) (lf 3359031)) (node (node (lf 963870385950048390) (lf 131952670539816) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 127008023109831) (lf 105015306715186) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108541542568) (lf 7305739413381651562546) (lf 128108541542568) (lf 128108541542568)) (lf 3195235)) (node (node (lf 10805813393) (lf 105565599039546) (lf 10805813393) (lf 10805813393)) (node (lf 53331750395921) (lf 747672308155727880) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121131093) (lf 990899677409542212) (lf 8121131093) (lf 8121131093)) (lf 756683908678221840))) (node (node (node (lf 13221568645) (lf 1080963973643681816) (lf 13221568645) (lf 13221568645)) (node (lf 133053122240658) (lf 116554675683404) (lf 133053122240658) (lf 133053122240658)) (node (lf 8120868889) (lf 120953527566348) (lf 8120868889) (lf 8120868889)) (lf 8657969217)) (node (node (lf 44533509398537) (lf 819740900531290140) (lf 44533509398537) (lf 44533509398537)) (node (lf 2072763) (lf 115455096930316) (lf 2072763) (lf 2072763)) (node (lf 1990885) (lf 8560118003799113007142) (lf 1990885) (lf 1990885)) (lf 3178821)) (node (node (lf 14698111115) (lf 864786794020339758) (lf 14698111115) (lf 14698111115)) (node (lf 120410416439435) (lf 1044942878508122180) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788191944845590604) (lf 8560199075189475590194) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3506545)) (node (node (lf 100617059360903) (lf 102262635233338) (lf 100617059360903) (lf 100617059360903)) (node (lf 102157552558725185994768402) (lf 7231952413996934955016) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577650871) (lf 1098992666073202768) (lf 16577650871) (lf 16577650871)) (lf 864770299735310352))) (node (node (node (lf 1122313) (lf 105559559241752) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407757334) (lf 1135020364117311566) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191345281055680184474) (lf 7305712375291212873748) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3293453)) (node (node (lf 5570453523) (lf 85768350040092) (lf 5570453523) (lf 5570453523)) (node (lf 11806492703664705568800) (lf 936830092729516052) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 827461) (lf 1044932977064558640) (lf 827461) (lf 827461)) (lf 3342667)) (node (node (lf 270363) (lf 954858786567913518) (lf 270363) (lf 270363)) (node (lf 59929625501773) (lf 1044946171204460618) (lf 59929625501773) (lf 59929625501773)) (node (lf 1974385) (lf 8117450199120411656248) (lf 1974385) (lf 1974385)) (lf 3416479)) (node (node (lf 3288670217) (lf 927847084408291392) (lf 3288670217) (lf 3288670217)) (node (lf 5704933445) (lf 801722100888010764) (lf 5704933445) (lf 5704933445)) (lf 16980599019) (lf 954842292282884112))) (node (node (node (lf 1006739467) (lf 6443073560) (lf 1006739467) (lf 1006739467)) (node (lf 8120639543) (lf 138546787582048) (lf 8120639543) (lf 8120639543)) (node (lf 68725987057693) (lf 9002839851673342902292) (lf 68725987057693) (lf 68725987057693)) (lf 3522847)) (node (node (lf 117108525670547) (lf 95668786282536) (lf 117108525670547) (lf 117108525670547)) (node (lf 11953868503918561476612) (lf 114354578513968) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16577781959) (lf 936857579513495600) (lf 16577781959) (lf 16577781959)) (lf 3178841)) (node (node (lf 1564827) (lf 8855301946572114755638) (lf 1564827) (lf 1564827)) (node (lf 113813078204559) (lf 1099005865245966440) (lf 113813078204559) (lf 113813078204559)) (node (lf 1990771) (lf 8560280143281303289912) (lf 1990771) (lf 1990771)) (lf 837748699420622864)) (node (node (lf 1433739) (lf 14362001484) (lf 1433739) (lf 1433739)) (node (lf 64327135043605) (lf 114354578391052) (lf 64327135043605) (lf 64327135043605)) (lf 141304224719069) (lf 85767007469592)))) (node (node (node (node (lf 1089541) (lf 11677319192) (lf 1089541) (lf 1089541)) (node (lf 62125695639569) (lf 14630518874) (lf 62125695639569) (lf 62125695639569)) (node (lf 135804116066455) (lf 990899676335603724) (lf 135804116066455) (lf 135804116066455)) (lf 1958111)) (node (node (lf 11745222795) (lf 6420223628153316507676) (lf 11745222795) (lf 11745222795)) (node (lf 1414164371814629402) (lf 1098953083654496264) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1827031) (lf 990873289130475540) (lf 1827031) (lf 1827031)) (lf 3359035)) (node (node (lf 3825410057) (lf 92365419806760) (lf 3825410057) (lf 3825410057)) (node (lf 1035941177349128326) (lf 882810542673657912) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8255283307) (lf 828760195219259442) (lf 8255283307) (lf 8255283307)) (lf 3260777)) (node (node (lf 160535408869380) (lf 131953878499386) (lf 160535408869380) (lf 160535408869380)) (node (lf 12396644407632502292496) (lf 9002758780282980319240) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 139104664461525) (lf 1098987168515063878) (lf 139104664461525) (lf 139104664461525)) (lf 783705506442493968))) (node (node (node (lf 2617319431) (lf 102259682131992) (lf 2617319431) (lf 2617319431)) (node (lf 3825623061) (lf 119853210615884) (lf 3825623061) (lf 3825623061)) (node (lf 1794139) (lf 747678909252026388) (lf 1794139) (lf 1794139)) (lf 141304157569216)) (node (node (lf 114909770817673) (lf 864776896805077020) (lf 114909770817673) (lf 114909770817673)) (node (lf 138551351525532) (lf 7248535564) (lf 138551351525532) (lf 138551351525532)) (node (lf 1990891) (lf 7748569350945473429542) (lf 1990891) (lf 1990891)) (lf 3293509)) (node (node (lf 51129237020685) (lf 117659421818926) (lf 51129237020685) (lf 51129237020685)) (node (lf 44535388921925) (lf 1098986069003329604) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584210991) (lf 936846586276347954) (lf 7584210991) (lf 7584210991)) (lf 3277173)) (node (node (lf 1035923583082487942) (lf 113262583201856) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 120410953392339) (lf 9002839845076273135624) (lf 120410953392339) (lf 120410953392339)) (lf 8658034805) (lf 116557896908816))) (node (node (node (lf 9740061028098481635332) (lf 622616) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 101717107859607) (lf 1135023662652194900) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 8117369114535909539860) (lf 1810525) (lf 1810525)) (lf 3490065)) (node (node (lf 14161191059) (lf 927827293198991388) (lf 14161191059) (lf 14161191059)) (node (lf 17248559289) (lf 1044916484390510612) (lf 17248559289) (lf 17248559289)) (node (lf 134155989721284) (lf 936849882931986480) (lf 134155989721284) (lf 134155989721284)) (lf 3490127)) (node (node (lf 221199) (lf 963865985822670894) (lf 221199) (lf 221199)) (node (lf 51132458639373) (lf 990906273606893648) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129722499121) (lf 891813888537444408) (lf 62129722499121) (lf 62129722499121)) (lf 3383707)) (node (node (lf 7046766601) (lf 963875879816708160) (lf 7046766601) (lf 7046766601)) (node (lf 64327672045651) (lf 909808493555515404) (lf 64327672045651) (lf 64327672045651)) (lf 16846250203) (lf 963849493148254224))) (node (node (node (lf 1269899) (lf 113256140750872) (lf 1269899) (lf 1269899)) (node (lf 31339772715033) (lf 860268901815189512) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718491165) (lf 9002893894868871446548) (lf 68725718491165) (lf 68725718491165)) (lf 3260709)) (node (node (lf 116558232961156) (lf 819747499211669544) (lf 116558232961156) (lf 116558232961156)) (node (lf 125908377182341) (lf 127550328922160) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642281) (lf 945870276460675120) (lf 66528037642281) (lf 66528037642281)) (lf 3391835)) (node (node (lf 1564815) (lf 131953610063926) (lf 1564815) (lf 1564815)) (node (lf 8191291231262545068174) (lf 828737101985054728) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577896691) (lf 9003056044246666379320) (lf 16577896691) (lf 16577896691)) (lf 927820693310210064)) (node (node (lf 1925259) (lf 983116) (lf 1925259) (lf 1925259)) (node (lf 134704470319301) (lf 7248150540) (lf 134704470319301) (lf 134704470319301)) (lf 1153060609606975708) (lf 981870486713761816))))) (node (node (node (node (node (lf 548869) (lf 783718697226534936) (lf 548869) (lf 548869)) (node (lf 11745419407) (lf 13825212494) (lf 11745419407) (lf 11745419407)) (node (lf 134705007206549) (lf 1098976173398310924) (lf 134705007206549) (lf 134705007206549)) (lf 974959)) (node (node (lf 9887580933094851559428) (lf 1135023662652096536) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3825541145) (lf 882780300131205128) (lf 3825541145) (lf 3825541145)) (node (lf 121510733455517) (lf 9002902902068126203924) (lf 121510733455517) (lf 121510733455517)) (lf 3359023)) (node (node (lf 5838675991) (lf 9298023796645367906344) (lf 5838675991) (lf 5838675991)) (node (lf 1026937276495052932) (lf 882803389875388466) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282196226605860044840) (lf 990907372917112880) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3375457)) (node (node (lf 6509830173) (lf 954863183003811894) (lf 6509830173) (lf 6509830173)) (node (lf 53331750412365) (lf 6789068426640514777096) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577880243) (lf 909834884116725828) (lf 16577880243) (lf 16577880243)) (lf 1134986279256260624))) (node (node (node (lf 1409392645) (lf 95665565057048) (lf 1409392645) (lf 1409392645)) (node (lf 1466419) (lf 16107110512) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 990902974870536204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658067569)) (node (node (lf 1187857) (lf 8855193845887406506012) (lf 1187857) (lf 1187857)) (node (lf 12550824091) (lf 97862910623756) (lf 12550824091) (lf 12550824091)) (node (lf 876645) (lf 828753594659766310) (lf 876645) (lf 876645)) (lf 3350935)) (node (node (lf 10537361555) (lf 100067235512366) (lf 10537361555) (lf 10537361555)) (node (lf 58829979623499) (lf 1098979471933562936) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056427) (lf 7748515314347014651954) (lf 2056427) (lf 2056427)) (lf 3244397)) (node (node (lf 10847144907794660253702) (lf 927843784262795322) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14027440272) (lf 6789203534629336137736) (lf 14027440272) (lf 14027440272)) (node (lf 1135041812513980628) (lf 1098989367538319434) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 837748700628860944))) (node (node (node (lf 11208302727) (lf 102262634922008) (lf 11208302727) (lf 11208302727)) (node (lf 958521) (lf 131949449314380) (lf 958521) (lf 958521)) (node (lf 138003542139083) (lf 891794094777827348) (lf 138003542139083) (lf 138003542139083)) (lf 3326211)) (node (node (lf 936836693155233928) (lf 119857237147676) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1581247) (lf 801722103908155412) (lf 1581247) (lf 1581247)) (node (lf 7047258181) (lf 1044926380263669798) (lf 7047258181) (lf 7047258181)) (lf 3260743)) (node (node (lf 10537361557) (lf 138550143057966) (lf 10537361557) (lf 10537361557)) (node (lf 42336231399437) (lf 108864469827654) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194287) (lf 8560280139982768406578) (lf 16175194287) (lf 16175194287)) (lf 3424633)) (node (node (lf 3825541159) (lf 12885884992) (lf 3825541159) (lf 3825541159)) (node (lf 133605361377491) (lf 8560226073697495678984) (lf 133605361377491) (lf 133605361377491)) (lf 113643749955258445950943288) (lf 9664659472))) (node (node (node (lf 756683911430455428) (lf 786456) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 9076653869361651925142) (lf 117655798022230) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605901) (lf 7305739396888977145876) (lf 68725718605901) (lf 68725718605901)) (lf 3375389)) (node (node (lf 14161436819) (lf 963856088607408156) (lf 14161436819) (lf 14161436819)) (node (lf 680003) (lf 882796792805621798) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 909834881834975280) (lf 6912794663) (lf 6912794663)) (lf 3293521)) (node (node (lf 86441664369572614215221262) (lf 1080959576134516782) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 100949364644900102929432590) (lf 1044950569250971730) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 141303419314385) (lf 9002920936257845018680) (lf 141303419314385) (lf 141303419314385)) (lf 1597464)) (node (node (lf 128105521160329) (lf 1080969471202164800) (lf 128105521160329) (lf 128105521160329)) (node (lf 6241820693) (lf 91262686642188) (lf 6241820693) (lf 6241820693)) (lf 68727329366109) (lf 1080943083460100112)))) (node (node (node (node (lf 1106053) (lf 92364077334552) (lf 1106053) (lf 1106053)) (node (lf 26941189333009) (lf 14227865684) (lf 26941189333009) (lf 26941189333009)) (node (lf 1098999269653364884) (lf 945857082320945164) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2105583)) (node (node (lf 3154255887) (lf 1135026961187029016) (lf 3154255887) (lf 3154255887)) (node (lf 66524816023593) (lf 936823495659749384) (lf 66524816023593) (lf 66524816023593)) (node (lf 138553297895580) (lf 8117504222524730900500) (lf 138553297895580) (lf 138553297895580)) (lf 3309873)) (node (node (lf 12282159239) (lf 117659019165736) (lf 12282159239) (lf 12282159239)) (node (lf 12027736546106338197510) (lf 945860937054306354) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131957033582820) (lf 1099005860212703280) (lf 131957033582820) (lf 131957033582820)) (lf 3490145)) (node (node (lf 4362346513) (lf 1135007169977778230) (lf 4362346513) (lf 4362346513)) (node (lf 53331750412305) (lf 8559955857719852957704) (lf 53331750412305) (lf 53331750412305)) (node (lf 9224480056519836713138) (lf 936856481880997956) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 92368640737296))) (node (node (node (lf 4630683653) (lf 12214255640) (lf 4630683653) (lf 4630683653)) (node (lf 102816619585683) (lf 113257751363660) (lf 102816619585683) (lf 102816619585683)) (node (lf 8120885273) (lf 1044949469739221004) (lf 8120885273) (lf 8120885273)) (lf 8658034785)) (node (node (lf 26939175837705) (lf 8855220867485170778140) (lf 26939175837705) (lf 26939175837705)) (node (lf 12550824091) (lf 108858027065356) (lf 12550824091) (lf 12550824091)) (node (lf 13060808272824844976194) (lf 9002812839971183280166) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3506497)) (node (node (lf 12550627475) (lf 105564793733166) (lf 12550627475) (lf 12550627475)) (node (lf 99740291233316286277107722) (lf 936856481008582724) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727060930637) (lf 8117459203021131530290) (lf 68727060930637) (lf 68727060930637)) (lf 3408241)) (node (node (lf 127005338443943) (lf 963872582892437562) (lf 127005338443943) (lf 127005338443943)) (node (lf 1728595) (lf 7748434226463977652232) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 9003002014245277368400) (lf 16577880247) (lf 16577880247)) (lf 864770298393133072))) (node (node (node (lf 11208417415) (lf 954868679756480536) (lf 11208417415) (lf 11208417415)) (node (lf 31339772796967) (lf 963883576398102606) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855771) (lf 1098959680723877908) (lf 138003407855771) (lf 138003407855771)) (lf 3326217)) (node (node (lf 5570207763) (lf 138548935098396) (lf 5570207763) (lf 5570207763)) (node (lf 1581121) (lf 909832138022010900) (lf 1581121) (lf 1581121)) (node (lf 893029) (lf 936846584397054000) (lf 893029) (lf 893029)) (lf 3195211)) (node (node (lf 121506840682645) (lf 927837187193028654) (lf 121506840682645) (lf 121506840682645)) (node (lf 51132727140421) (lf 936859779543466058) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040911023) (lf 7305793459875714990136) (lf 16040911023) (lf 16040911023)) (lf 3219847)) (node (node (lf 57727649128487) (lf 1080969471202000960) (lf 57727649128487) (lf 57727649128487)) (node (lf 8929206034056095482002) (lf 9003056017858387312648) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8389615675) (lf 79172890886160))) (node (node (node (lf 92368641532038) (lf 113254932774936) (lf 92368641532038) (lf 92368641532038)) (node (lf 4362543159) (lf 119854821277786) (lf 4362543159) (lf 4362543159)) (node (lf 53332555767837) (lf 8117396136133673811988) (lf 53332555767837) (lf 53332555767837)) (lf 3522845)) (node (node (lf 5704458261) (lf 85769960816668) (lf 5704458261) (lf 5704458261)) (node (lf 1728707) (lf 107758515421232) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 1044942872669356080) (lf 15638257831) (lf 15638257831)) (lf 3227987)) (node (node (lf 1564833) (lf 105565330604086) (lf 1564833) (lf 1564833)) (node (lf 131405666967751) (lf 1098999263142862940) (lf 131405666967751) (lf 131405666967751)) (node (lf 140753663541456) (lf 936849884811231288) (lf 140753663541456) (lf 140753663541456)) (lf 756683904919994384)) (node (node (lf 1044936279962468488) (lf 1135012667536113728) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327672045637) (lf 107756703318028) (lf 64327672045637) (lf 64327672045637)) (lf 14020102025498824900700) (lf 819740897712504856)))) (node (node (node (node (lf 1204359) (lf 819750793317302296) (lf 1204359) (lf 1204359)) (node (lf 62125695688721) (lf 14362083414) (lf 62125695688721) (lf 62125695688721)) (node (lf 5839151175) (lf 1098979471933243404) (lf 5839151175) (lf 5839151175)) (lf 2056383)) (node (node (lf 9731956871) (lf 131949449314328) (lf 9731956871) (lf 9731956871)) (node (lf 12886417590) (lf 105012488142856) (lf 12886417590) (lf 12886417590)) (node (lf 778327) (lf 945837292856688660) (lf 778327) (lf 778327)) (lf 3408183)) (node (node (lf 1677893641) (lf 11275272232) (lf 1677893641) (lf 1677893641)) (node (lf 118211393151111) (lf 1098976173398417458) (lf 118211393151111) (lf 118211393151111)) (node (lf 131957033582760) (lf 7453313365971596410930) (lf 131957033582760) (lf 131957033582760)) (lf 3309923)) (node (node (lf 12953329821) (lf 864793389479493690) (lf 12953329821) (lf 12953329821)) (node (lf 62127843418129) (lf 6789149491433807593480) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389566549) (lf 1044942872938086468) (lf 8389566549) (lf 8389566549)) (lf 8855193839290336739344))) (node (node (node (lf 13221666949) (lf 100063611633688) (lf 13221666949) (lf 13221666949)) (node (lf 133053390676114) (lf 1135023662652096588) (lf 133053390676114) (lf 133053390676114)) (node (lf 8120967193) (lf 1098999263142838284) (lf 8120967193) (lf 8120967193)) (lf 8657838145)) (node (node (lf 82209907429036952849072140) (lf 819740902141902876) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1581213) (lf 120952655151116) (lf 1581213) (lf 1581213)) (node (lf 1876163) (lf 7674728331454972461094) (lf 1876163) (lf 1876163)) (lf 3195205)) (node (node (lf 14698373275) (lf 9298023799943902789678) (lf 14698373275) (lf 14698373275)) (node (lf 981897982089117834) (lf 1044942872669577284) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13429788193594314358860) (lf 9002920932959310135346) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3539313)) (node (node (lf 127005875364007) (lf 1135009369001033786) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438002440724053245970) (lf 7674674271766769500168) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1112522164304265398) (lf 1098993765584830546) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 864770301345923088))) (node (node (node (lf 22541666230281) (lf 1080969471201902616) (lf 22541666230281) (lf 22541666230281)) (node (lf 101717107957927) (lf 1080977168320561230) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 7453286327881157722132) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326221)) (node (node (lf 10134659219) (lf 85769960652828) (lf 10134659219) (lf 10134659219)) (node (lf 11806492703664705503264) (lf 945837291984273428) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16443580645) (lf 1098976173398310960) (lf 16443580645) (lf 16443580645)) (lf 3359055)) (node (node (lf 270359) (lf 9298113871936450363438) (lf 270359) (lf 270359)) (node (lf 51132727140365) (lf 111057922941002) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129856946281) (lf 8560172056890246201400) (lf 62129856946281) (lf 62129856946281)) (lf 3506557)) (node (node (lf 7046832169) (lf 954868680561950784) (lf 7046832169) (lf 7046832169)) (node (lf 7852433491) (lf 828743699054886924) (lf 7852433491) (lf 7852433491)) (lf 16980599003) (lf 954842293893496848))) (node (node (node (lf 1812045835) (lf 131948912148504) (lf 1812045835) (lf 1812045835)) (node (lf 35737953558569) (lf 107764958093380) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718556749) (lf 7453367392674450538516) (lf 68725718556749) (lf 68725718556749)) (lf 3178789)) (node (node (lf 117108525670533) (lf 783718700582027304) (lf 117108525670533) (lf 117108525670533)) (node (lf 11953940561512599404548) (lf 114355585286192) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577781927) (lf 936859778536783920) (lf 16577781927) (lf 16577781927)) (lf 3211609)) (node (node (lf 1826971) (lf 864791192066850870) (lf 1826971) (lf 1826971)) (node (lf 131405532717199) (lf 1099005860212703327) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679251) (lf 990893080339775544) (lf 7852679251) (lf 7852679251)) (lf 864770297587499024)) (node (node (lf 1925295) (lf 14630469708) (lf 1925295) (lf 1925295)) (node (lf 121510330785989) (lf 115454224236556) (lf 121510330785989) (lf 121510330785989)) (lf 17249050869) (lf 927827290380009496)))) (node (node (node (node (lf 872488965) (lf 95662612267032) (lf 872488965) (lf 872488965)) (node (lf 62126769446929) (lf 14630715482) (lf 62126769446929) (lf 62126769446929)) (node (lf 1108007568553951430) (lf 1044942872669356044) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1958079)) (node (node (lf 11745222791) (lf 7084306414808068325404) (lf 11745222791) (lf 11745222791)) (node (lf 1414197357364863026) (lf 105013292728332) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 1827023) (lf 9003001981259928535060) (lf 1827023) (lf 1827023)) (lf 3391803)) (node (node (lf 84626873552489231146975240) (lf 92367030419496) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1035945575395639430) (lf 882806688410271800) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742795) (lf 9002839868166017318962) (lf 7315742795) (lf 7315742795)) (lf 3309929)) (node (node (lf 1368103) (lf 12483231802) (lf 1368103) (lf 1368103)) (node (lf 12396716465226540220432) (lf 828737101985349640) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1135041812513980628) (lf 8560226109981379395658) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 783705508053106704))) (node (node (node (lf 4764803079) (lf 927843783054671896) (lf 4764803079) (lf 4764803079)) (node (lf 417813) (lf 1080983764853276748) (lf 417813) (lf 417813)) (node (lf 51133398278219) (lf 9002758786880050085908) (lf 51133398278219) (lf 51133398278219)) (lf 3162371)) (node (node (lf 87970662170760) (lf 8855301932278463594524) (lf 87970662170760) (lf 87970662170760)) (node (lf 532543) (lf 134148203995148) (lf 532543) (lf 532543)) (node (lf 1089999768121016514) (lf 8117504232420335550502) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3342661)) (node (node (lf 10477894764999764770828) (lf 119858445107246) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 59928820162635) (lf 909835982755938374) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449731119) (lf 9002947954557074407474) (lf 7449731119) (lf 7449731119)) (lf 3342709)) (node (node (lf 1035927981128999046) (lf 116561118134336) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 133605092925651) (lf 7674728314962298044424) (lf 133605092925651) (lf 133605092925651)) (lf 8121131113) (lf 117657408552976))) (node (node (node (lf 9740061028098951421958) (lf 13825064984) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 135802102669479) (lf 1080980466855444564) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555817037) (lf 8560090972305744085012) (lf 53332555817037) (lf 53332555817037)) (lf 3293461)) (node (node (lf 12013723795) (lf 954848889352650780) (lf 12013723795) (lf 12013723795)) (node (lf 1153027620231119008) (lf 81371108990996) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892455) (lf 990893079265738800) (lf 1892455) (lf 1892455)) (lf 3539279)) (node (node (lf 778267) (lf 981880382721572910) (lf 778267) (lf 778267)) (node (lf 59928551661581) (lf 1044949469739343952) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129454063665) (lf 9002902921859335503928) (lf 62129454063665) (lf 62129454063665)) (lf 3408255)) (node (node (lf 57727649128457) (lf 8855401031261475225664) (lf 57727649128457) (lf 57727649128457)) (node (lf 64327135158341) (lf 936830091722391564) (lf 64327135158341) (lf 64327135158341)) (lf 16846250171) (lf 981863890047156240))) (node (node (node (lf 13624369291) (lf 1080977167783411736) (lf 13624369291) (lf 13624369291)) (node (lf 66524279136281) (lf 666607518017028104) (lf 66524279136281) (lf 66524279136281)) (node (lf 105181121531399715726983244) (lf 7453376399873705295892) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 3309861)) (node (node (lf 954848892909928580) (lf 102265856147496) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125358554259650) (lf 7248535600) (lf 125358554259650) (lf 125358554259650)) (node (lf 13282196226605860044900) (lf 990906273405468720) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3490139)) (node (node (lf 8191210140627507527822) (lf 12214796342) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8781650092566125297806) (lf 1098953083653816328) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846332147) (lf 1098979471933669432) (lf 16846332147) (lf 16846332147)) (lf 963849490866044944)) (node (node (lf 128655344124042) (lf 16912449612) (lf 128655344124042) (lf 128655344124042)) (node (lf 117112149942421) (lf 134148203610124) (lf 117112149942421) (lf 117112149942421)) (lf 1056863) (lf 85768349646872))))) (node (node (node (node (node (lf 155655) (lf 837761893560287256) (lf 155655) (lf 155655)) (node (lf 16040452263) (lf 131955220676686) (lf 16040452263) (lf 16040452263)) (node (lf 134704470204565) (lf 882806686598234124) (lf 134704470204565) (lf 134704470204565)) (lf 115457138689183988937637950)) (node (node (lf 9887797105876965343236) (lf 1080981565829988376) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8120639529) (lf 891817738707189768) (lf 8120639529) (lf 8120639529)) (node (lf 139103053766813) (lf 909808495837659156) (lf 139103053766813) (lf 139103053766813)) (lf 3457327)) (node (node (lf 3691175955) (lf 11274911784) (lf 3691175955) (lf 3691175955)) (node (lf 1630279) (lf 891817741525762098) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860028456) (lf 1098993765584617520) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3408225)) (node (node (lf 2214797329) (lf 963870382258569270) (lf 2214797329) (lf 2214797329)) (node (lf 62127843434573) (lf 7305577260705321746440) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846315731) (lf 9002920942854914785348) (lf 16846315731) (lf 16846315731)) (lf 85771570872336))) (node (node (node (lf 106501) (lf 1135002771930857496) (lf 106501) (lf 106501)) (node (lf 3959873587) (lf 138554572243056) (lf 3959873587) (lf 3959873587)) (node (lf 8120885333) (lf 111057922768908) (lf 8120885333) (lf 8120885333)) (lf 8658067553)) (node (node (lf 9346855575561) (lf 9297915703657241051164) (lf 9346855575561) (lf 9346855575561)) (node (lf 16845856947) (lf 105015708942348) (lf 16845856947) (lf 16845856947)) (node (lf 876647) (lf 936839987327270950) (lf 876647) (lf 876647)) (lf 3375425)) (node (node (lf 10537361547) (lf 819750797746552878) (lf 10537361547) (lf 10537361547)) (node (lf 99740291233317385855918146) (lf 891820491177246788) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1925323) (lf 8117450195821876772914) (lf 1925323) (lf 1925323)) (lf 3342701)) (node (node (lf 10847144912192706764806) (lf 954865382027067450) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 131955422773392) (lf 7231925392399170682888) (lf 131955422773392) (lf 131955422773392)) (node (lf 138554908639444) (lf 8560235120479169036368) (lf 138554908639444) (lf 138554908639444)) (lf 837748701971038224))) (node (node (node (lf 13355786375) (lf 12885426200) (lf 13355786375) (lf 13355786375)) (node (lf 958485) (lf 1135039055815114828) (lf 958485) (lf 958485)) (node (lf 121510733373595) (lf 936830091722620948) (lf 121510733373595) (lf 121510733373595)) (lf 3178761)) (node (node (lf 114359947894920) (lf 10469769244) (lf 114359947894920) (lf 114359947894920)) (node (lf 1564859) (lf 882786897200971796) (lf 1564859) (lf 1564859)) (node (lf 860261) (lf 1098969576329019430) (lf 860261) (lf 860261)) (lf 3293511)) (node (node (lf 121506572230805) (lf 927837185985052718) (lf 121506572230805) (lf 121506572230805)) (node (lf 59929625469003) (lf 108858899685446) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943823) (lf 9003001997752602951730) (lf 16040943823) (lf 16040943823)) (lf 3449251)) (node (node (lf 2751782921) (lf 927847081589702720) (lf 2751782921) (lf 2751782921)) (node (lf 133605092909203) (lf 936823496532164616) (lf 133605092909203) (lf 133605092909203)) (lf 8389615731) (lf 138548129792016))) (node (node (node (lf 79174032212100) (lf 16107044888) (lf 79174032212100) (lf 79174032212100)) (node (lf 9076653869361651826838) (lf 1135024762163822678) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605853) (lf 7453313349478921994260) (lf 68725718605853) (lf 68725718605853)) (lf 3391773)) (node (node (lf 7748434236364146507923) (lf 963856090218020892) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1614019) (lf 1098969576328912934) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 936856480001851440) (lf 16040927463) (lf 16040927463)) (lf 3342673)) (node (node (lf 1319067) (lf 1135002771931463726) (lf 1319067) (lf 1319067)) (node (lf 114912858300615) (lf 115455969452114) (lf 114912858300615) (lf 114912858300615)) (node (lf 1153054011731804368) (lf 7748569360841078079544) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 1597536)) (node (node (lf 101166412513416) (lf 105561170116672) (lf 101166412513416) (lf 101166412513416)) (node (lf 7852433477) (lf 1044926379994693644) (lf 7852433477) (lf 7852433477)) (lf 14020102025499227619436) (lf 1134986279257047056)))) (node (node (node (node (lf 1138821) (lf 1080956277062172696) (lf 1138821) (lf 1138821)) (node (lf 62125695688745) (lf 131955623329876) (lf 62125695688745) (lf 62125695688745)) (node (lf 1098995421161226388) (lf 990893079265738764) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2105535)) (node (node (lf 5301739535) (lf 131948912312344) (lf 5301739535) (lf 5301739535)) (node (lf 66524816023577) (lf 945830694914506760) (lf 66524816023577) (lf 66524816023577)) (node (lf 1826911) (lf 8560226080294565445652) (lf 1826911) (lf 1826911)) (lf 3375413)) (node (node (lf 14429642887) (lf 119858042454056) (lf 14429642887) (lf 14429642887)) (node (lf 12027736550504384708614) (lf 990889780932476978) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1080992019110461608) (lf 134148204101680) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3514795)) (node (node (lf 6509830161) (lf 1080963974181027894) (lf 6509830161) (lf 6509830161)) (node (lf 62127843434513) (lf 666607518889443336) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007157) (lf 9002947964452679057476) (lf 2007157) (lf 2007157)) (lf 756683907336044560))) (node (node (node (lf 565253) (lf 100060658843672) (lf 565253) (lf 565253)) (node (lf 102266796662930) (lf 1135020364117164108) (lf 102266796662930) (lf 102266796662930)) (node (lf 8120967253) (lf 114356457701388) (lf 8120967253) (lf 8120967253)) (lf 8658034753)) (node (node (lf 44531361882121) (lf 783712105122873372) (lf 44531361882121) (lf 44531361882121)) (node (lf 1581243) (lf 111057050353676) (lf 1581243) (lf 1581243)) (node (lf 1892581) (lf 7231952430489609371686) (lf 1892581) (lf 1892581)) (lf 3522881)) (node (node (lf 14698111123) (lf 7896071250339426730030) (lf 14698111123) (lf 14698111123)) (node (lf 99740291233317385788735498) (lf 945863680263340100) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429734148749317144652) (lf 9002902918560800620594) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3457393)) (node (node (lf 100616656707719) (lf 981886979791339578) (lf 100616656707719) (lf 100616656707719)) (node (lf 50033618214931) (lf 8117369107938839773192) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781975) (lf 1044949470007853136) (lf 16577781975) (lf 16577781975)) (lf 7600923328666862616592))) (node (node (node (lf 13355901063) (lf 963875879145439256) (lf 13355901063) (lf 13355901063)) (node (lf 93696104730989123407855654) (lf 981897974907617358) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003407790235) (lf 6789203541226405904404) (lf 138003407790235) (lf 138003407790235)) (lf 3178765)) (node (node (lf 5570224147) (lf 954848888547278876) (lf 5570224147) (lf 5570224147)) (node (lf 11806208975238511067168) (lf 909808494965243924) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7852564549) (lf 945853783786012720) (lf 7852564549) (lf 7852564549)) (lf 3244363)) (node (node (lf 14832345237) (lf 927837188803641390) (lf 14832345237) (lf 14832345237)) (node (lf 59928820162629) (lf 945866978798223434) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040714415) (lf 7453367412465659838520) (lf 16040714415) (lf 16040714415)) (lf 3375485)) (node (node (lf 57727112241161) (lf 105561169952832) (lf 57727112241161) (lf 57727112241161)) (node (lf 1744981) (lf 1098953083654602760) (lf 1744981) (lf 1744981)) (lf 8255135803) (lf 927820694518611984))) (node (node (node (lf 92368641532036) (lf 116553870311448) (lf 92368641532036) (lf 92368641532036)) (node (lf 3825655849) (lf 1135026961187274842) (lf 3825655849) (lf 3825655849)) (node (lf 68725987057741) (lf 8560117993903508357140) (lf 68725987057741) (lf 68725987057741)) (lf 3359007)) (node (node (lf 5704491029) (lf 1134992876326617116) (lf 5704491029) (lf 5704491029)) (node (lf 1613893) (lf 108864469516336) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 107759387836464) (lf 16040911047) (lf 16040911047)) (lf 3277139)) (node (node (lf 1269911) (lf 864791189114060854) (lf 1269911) (lf 1269911)) (node (lf 114912858267791) (lf 127556167499880) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153054011731804368) (lf 9002947957855609290808) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 783705503086870544)) (node (node (lf 127555698237576) (lf 13825065036) (lf 127555698237576) (lf 127555698237576)) (node (lf 51132995510293) (lf 108856349163532) (lf 51132995510293) (lf 51132995510293)) (lf 16980599029) (lf 864776894657298456)))) (node (node (node (node (lf 1204363) (lf 837765192095219736) (lf 1204363) (lf 1204363)) (node (lf 35737416572945) (lf 131955757547606) (lf 35737416572945) (lf 35737416572945)) (node (lf 135804116164807) (lf 909834881834975244) (lf 135804116164807) (lf 135804116164807)) (lf 2023663)) (node (node (lf 11745239183) (lf 1135039055815114776) (lf 11745239183) (lf 11745239183)) (node (lf 12416630952) (lf 74774039224328) (lf 12416630952) (lf 12416630952)) (node (lf 778319) (lf 9002956945263654748180) (lf 778319) (lf 778319)) (lf 3424567)) (node (node (lf 3825410069) (lf 138549740404776) (lf 3825410069) (lf 3825410069)) (node (lf 1035945575865442498) (lf 1098983324385181746) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 131957033566376) (lf 7674674294856513683506) (lf 131957033566376) (lf 131957033566376)) (lf 3178857)) (node (node (lf 12953329809) (lf 12482871354) (lf 12953329809) (lf 12953329809)) (node (lf 62128917192721) (lf 7674593206973476683784) (lf 62128917192721) (lf 62128917192721)) (node (lf 112434676557187077582389332) (lf 1098986069003436100) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 95667175669776))) (node (node (node (lf 107762072748165) (lf 864793387331960856) (lf 107762072748165) (lf 107762072748165)) (node (lf 1089973376620322962) (lf 117654187327564) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1549304248956272724) (lf 127550597431308) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 17249050865)) (node (node (lf 82209907429036952849072136) (lf 105563585773596) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 2072769) (lf 127556167467020) (lf 2072769) (lf 2072769)) (node (lf 1925351) (lf 8560172046994641551398) (lf 1925351) (lf 1925351)) (lf 3227973)) (node (node (lf 8043618171440365453450) (lf 11677564974) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1053955576127045770) (lf 107759388057668) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1957999) (lf 8117504239017405317170) (lf 1957999) (lf 1957999)) (lf 3178869)) (node (node (lf 819750800968704134) (lf 1135009369001230394) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 102158438020455122562727954) (lf 8560117987306438590472) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147509) (lf 1098999263142969436) (lf 8121147509) (lf 8121147509)) (lf 9664299024))) (node (node (node (lf 9739988966106397196292) (lf 105561169854488) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101717107957911) (lf 1135020364117508174) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029609626) (lf 7674647256766074994708) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3375377)) (node (node (lf 10403094675) (lf 1134992876326453276) (lf 10403094675) (lf 10403094675)) (node (lf 96718788228421268019740704) (lf 990873288258060308) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15638241477) (lf 882806686598234160) (lf 15638241477) (lf 15638241477)) (lf 3408207)) (node (node (lf 778273) (lf 963865984212058158) (lf 778273) (lf 778273)) (node (lf 59928820162573) (lf 1098989367538212938) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722695761) (lf 882806689282687032) (lf 62129722695761) (lf 62129722695761)) (lf 3539325)) (node (node (lf 3825541129) (lf 954868682172563520) (lf 3825541129) (lf 3825541129)) (node (lf 5704933397) (lf 882786895388639244) (lf 5704933397) (lf 5704933397)) (lf 16846315739) (lf 963849491537641488))) (node (node (node (lf 5033271307) (lf 8053686296) (lf 5033271307) (lf 5033271307)) (node (lf 35737953558553) (lf 12818677855) (lf 35737953558553) (lf 35737953558553)) (node (lf 51132995575837) (lf 7674728321559367811092) (lf 51132995575837) (lf 51132995575837)) (lf 3195173)) (node (node (lf 85771907383428) (lf 9297942731852075089960) (lf 85771907383428) (lf 85771907383428)) (node (lf 11953940565910645915652) (lf 120952655151152) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15503777959) (lf 1044946171204288560) (lf 15503777959) (lf 15503777959)) (lf 3227993)) (node (node (lf 1237135) (lf 12214435894) (lf 1237135) (lf 1237135)) (node (lf 131405532684431) (lf 134148204101727) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986896979) (lf 9003002001051137835064) (lf 7986896979) (lf 7986896979)) (lf 9663873040)) (node (node (lf 1532043) (lf 786508) (lf 1532043) (lf 1532043)) (node (lf 134705007206611) (lf 120952453464076) (lf 134705007206611) (lf 134705007206611)) (lf 17249050845) (lf 954848888546885656)))) (node (node (node (node (lf 1409359877) (lf 927837185984806936) (lf 1409359877) (lf 1409359877)) (node (lf 11216124835161333678120) (lf 16107044960) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 999917328870719638) (lf 107759387836428) (lf 999917328870719638) (lf 999917328870719638)) (lf 9445859000902036996286)) (node (node (lf 13892706439) (lf 92369446043676) (lf 13892706439) (lf 13892706439)) (node (lf 11585104751532957909018) (lf 81370235961356) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8657838173) (lf 1044916484659019796) (lf 8657838173) (lf 8657838173)) (lf 3440955)) (node (node (lf 3959660571) (lf 1134999473396219944) (lf 3959660571) (lf 3959660571)) (node (lf 1663051) (lf 891817741928415288) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 7305793456577180106802) (lf 16040943819) (lf 16040943819)) (lf 3342697)) (node (node (lf 30239724216359) (lf 927843783054819386) (lf 30239724216359) (lf 30239724216359)) (node (lf 12396716473473078771728) (lf 936823494652854280) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 138554908754148) (lf 936859780415881290) (lf 138554908754148) (lf 138554908754148)) (lf 7084369458605781860368))) (node (node (node (lf 4765048839) (lf 981886979388424216) (lf 4765048839) (lf 4765048839)) (node (lf 958515) (lf 1135026961187029068) (lf 958515) (lf 958515)) (node (lf 67626072694859) (lf 801722100888240148) (lf 67626072694859) (lf 67626072694859)) (lf 3187075)) (node (node (lf 936836693155233928) (lf 864776898415689756) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 516155) (lf 81370236190740) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 8560226090190170095654) (lf 1876069) (lf 1876069)) (lf 3162439)) (node (node (lf 10478164982626875818004) (lf 11677728814) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 44535388921869) (lf 945864779774967878) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194347) (lf 8117513246216660074546) (lf 16175194347) (lf 16175194347)) (lf 3252619)) (node (node (lf 1035927981531652230) (lf 117660629778496) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 118211795902611) (lf 9002902895471056437256) (lf 118211795902611) (lf 118211795902611)) (lf 8121131065) (lf 119856431841296))) (node (node (node (lf 9740061028098951421956) (lf 14227767320) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 100617327796375) (lf 9298239993616737894484) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057755) (lf 801722104780570644) (lf 68725987057755) (lf 68725987057755)) (lf 3326229)) (node (node (lf 14161207443) (lf 8855392004271011168284) (lf 14161207443) (lf 14161207443)) (node (lf 565315) (lf 1098983322371915796) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 1044936275599491120) (lf 7047274567) (lf 7047274567)) (lf 3178833)) (node (node (lf 188431) (lf 1080959575597514798) (lf 188431) (lf 188431)) (node (lf 59929625468941) (lf 114356457824336) (lf 59929625468941) (lf 59929625468941)) (node (lf 111225898279995991999184976) (lf 7674755362948341383224) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3473791)) (node (node (lf 101716168335497) (lf 963875881427320896) (lf 101716168335497) (lf 101716168335497)) (node (lf 46734814781461) (lf 990873288056143884) (lf 46734814781461) (lf 46734814781461)) (lf 16846119099) (lf 981863891657768976))) (node (node (node (lf 1663115) (lf 1135020364117164056) (lf 1663115) (lf 1663115)) (node (lf 4362543145) (lf 860285394489851912) (lf 4362543145) (lf 4362543145)) (node (lf 105180088500219139439820828) (lf 7674737328758622568468) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 3326245)) (node (node (lf 116558702747780) (lf 105564391079976) (lf 116558702747780) (lf 116558702747780)) (node (lf 116561454579844) (lf 134148203995184) (lf 116561454579844) (lf 116561454579844)) (node (lf 108807751488355205487820840) (lf 1044949469739221040) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3244381)) (node (node (lf 2214830105) (lf 100062001201206) (lf 2214830105) (lf 2214830105)) (node (lf 8781650092566125265038) (lf 6124985639985762959368) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662547) (lf 7674737355146901635140) (lf 16443662547) (lf 16443662547)) (lf 79171279847440)) (node (node (lf 1433647) (lf 116562057658446) (lf 1433647) (lf 1433647)) (node (lf 134704470319253) (lf 828760191729549324) (lf 134704470319253) (lf 134704470319253)) (lf 1007735) (lf 1080949679992307736))))))
set_option maxRecDepth 524288 in
private def p22099 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc36170830c86230b8418843b185ca0ec21dcc2e507710ece17283b28883124c2204363892e0d8a0b2c6b102c91abe35886ae8d471ac435146998d621a62335c70f0cd51b6e38786da8d4b1c3c37e465b8e1e196a005c6a5001519fe352867e8cab1a9432a464d8d4a1932372c7030dc9194e38186528e5f1cc439746d98e621b62343c7310d0d1ca63a987508df71d4c37d469d8ea61a72339c75b0ce519163ad86448dab1d6c36a469b8eb61a6a349c75b0d251c56394873a8e031ca438046f98e521be237fc73f0dfd1b8e39f86e28d9f1cfc367468b8e7e1a2a328c73f0ca11bd63a686f48dc31d3437046898e9a1a22338c74b0ce118f63a5863c8dd31d2c37446078ebe181a389c7610c0d1c463ae86068ce71d6430344ad8e2612b2338c711095919be38a84ac82cb19cc0b246678ce20592322c66f02c9002e322800a8c7b18f40054241830a124425087070ea6199c08f813f0ea217342f487050eb61a6c120829e9ce300d4201830485370afc14d429f857e0a7a150c2bf05410d9624b836486530b8c194432d85c60cb2193c2e3064d0ede17283b686070b9c1814e5585da3952719c1971c65385e1708e1686030b9c1804dab893236aa07cc2cb01f10e0624e838088a3126422842ff85ce0bfa182c2e706090bf617382fc866b0bac19a437b893a0dea1bcc49d06f10dfe24e837e84cf0b241334269859209a21e6c2ed07990c76174831c884b126c21244238936108a210c49b0841098e164826284cb0b24132431b85d20c6a18bc2e9062d0c661748318866f0bac19b433985d60ce21e5c2ed0795107624d841c883f126c20f44598932116222ac49908a9114e24c845288af126422b4ded893637b26fbc2c91bed1bbe01a86ee8e8f13542cf46638e8e198a07ec0db01f939be01682f69cdb12e42cf46978e8e1a5a735c04902f939a62a285689c9301545ce409b813a026c00c42f785be0bda13dc27b1c92202c13b88f89c930a2c724427b908e25b413d88fe9ccf0b2c04b80f89ccb047c09f4e63812605f2336c6b10cd90c0e01983029cc313b42894e5f8a8214fc25e47458e121d1c3a24e5d89da143a614c34306ba30a272dc60b0c2217ea72cc86900aa1f1272bc2eb0a4e12f272ac0db0795394e00a80649ca301140de4e4f89ea13c430f4e4d842a24ca1e4c2ed01b60f22725c2ed079139264168275108d391e38e864b8e06192a722c4ed0371390e31185910bd115360c980c284130b2c10445498a9a152425e4e41885a10ac5104c25984a390460d8343186539066128e410682307a720c347184b309c6128359182d38fe4a189c504221f1271ece3d173a02bc5f54e3d816202cc5bd4a47988204545ce4a3d947a291c22f8a409c7718942f44e3986920d146c94e378b4215fc2054e3589960be235dc7030d751976381865c8cbf1a9432f45e1896212cc2f04dd789ee375a396c7510ea61cb2719c097018538c631482d2818f0b7c1a784cb05e90306063816b018138be7178d8d099e36ca717c4c90996363a128c2c104a138b632486b49c57008c17a4e298936377400c812502f91a163ad86849c4f05b40bd80be9c4b1c1c2e9c7530ccd17462e985d10979367e65381c7173d3606680834319e9308e6118d8d1c4a3602611cc23068a0d0c6174c239b3e0d7461142dd858a0b72712c34b068630621bec49d01420df26d5c5d7078211526c4cd891b1a0d6c6174d8986b20d7c60c4c2b985636ac1ae8d889c4312440c88e210942388e356870d8e1e1c32710c19105ad177616385dd0a7e187a70fc499058e177c30f4301806a0c0270ec58b01ca08ca70dc0971c33065c05e4e1789ca00fc1874e15838e384e0cd8e1180b2383e33b86498e9a1922706c5450ad9382e31b85fa9c0f0d5c7034e098e4a19e2703c0af0aae0e72702c1db0335380e2f2835f0a65380600e8357015e021a6ffc63f0d6537f60ea819a9bf714742974df985ea14cc35b87258e7e1c926fbc5b302220992365c6cb0e961aca6fac553074d37ce009800f00cd37c6365874b0ce937be01484d3033537b62d98111084137ae365874b0c9d37a62a1856c81ff05ac0b482090c2e099a07cc545041101be07f801101f101b6037800d00d9379e1758de68a6b13b40f0825b0a6301340de44a58a6a1294298457181ae03da2b5c56b0c1a15c26f3c52700fe0cda06bc0d701aa05f21bec54f06f9001624e854f0701000e00280031bcd378624e837c8d8f1c0c363472b8c0e15843ac875b0e551afe3a586ca8c7f18fc35f46ef85ce3782321c6430ddd1c6626f830c8c83190438c46c18c821b026f3c51d0655379629986cb0e961c82341c74d0d05378626c8de09bc70b9c26b83009bc3101c1814ddf85ce0c02340c74b0d01196638587310cb13776085810f0031376e0868109003137660468211016d375e02881bc85ab0af416a497581b208ca2d3c06100c600622d0c5a709661682415cdd512ea0a24139882a92eb37544ba827110ad3756141826d050220d26e9c55d0ab635e26e8c0d91b9f16041194dcd90ee290c2158a389b97372c6b1835d1a9d372e1a583451aad372612a82949b8b37146e08dc793ee0e5c3db4dc593f2370e50f83930f8537061c88387140936fe024804d02f936f6109821d0f390bce16f83e905e52de6010802b004e2de26ddc19105a5) (q (ReplayFast.packedGroup 6 0x10a42168872961312dc19b4ad984ee09f44e74a39819618645718f2d02f2108c4388a390c322b8c7968179084610d451b40cb95c6389c17e80cb1bbd2b4632186c4959310b421a87d68fb71f6c3c1842b0fc12a760568e1294f7383c0cd42378ee209e43ba40cb9e5a0b1c16482cb001a003c008801b006a00cc0db81bf038212dc25c84dd09da08dc54e80cb159208f458340cb81962b645688a7b098e00f40cd86750cfa19dc31f864b0c820c3402c8501159b0d840528df481970b1c1648237019608f453f40cb858e0b2411b8f2f06722b3403b803d05c20b1c1648237161218fc31e82c1019a032c20983cd16193cbe797823d16222c5c08a85bd10d12c2633a819b047a131c5884acd959a08f45844a9d953a08f45514e27870605ec30e8f2d06fe377c0198e270f731ee450283890f813cbe30a817307f6100422a4f2d85920b2c795c4f700a206fa794c4d706010e3e33a867d0cf21afc32987250656021c1c7852e9e4f135c7384f2580ee19f432980889e470d9c6f34f2189be0c2278fc04706393c7603b80889e3703942c582369e33135c7804f17898215642974f158b0208c2789c01701f5194632886789e230f3c6154f0f8afe13542d14f0d858a0b2414a4f0b89be00f41604f0989d60c72783c57901a60ed2782c2c9058a20aa781c3ff01b603ea571c2c9058a0a544158ae29e0300cc6ef4eff89b20c0a77ec57f1ca93bee16482cb1df301140db475987421d6277bc2bf0b9a19ca77ac02f05e2173e2e7819a9d1312e418d83c7084916262c48e889de716a41138273049d3bc60f980188283020c0c08140835b08240fa81ad09793bbe0b784589ddb182c30b85689d73117c2e58627030a3ae473f45df826a177c22a4eeb8126025400c4e219c420b5a774c11f0b9a0a7a773c5b104d13b96313845f061d1d7626982f68bdb1d742f64ee39dc6076c0e98cde9dc72e740ea8bb69dc3377421142538b52094a720ce411af216fc6dc4e418b7a170c6be4da390ca390450a48e391c621a250cc1110849200e22f880290c3368c50c843510c1368e214842b10d1360e612873b1b060d746d14edf886a3732071c0e301be05f2475c46f08e211744754edd806601aa76dc3bb08393b6676c846f08e61fca76cc87908e2200a508c4311421238e217885e88d311bc238846911c518a60c4862905020b4a76bced70fc20e143e84ed787260e245284129858e04a40be4ed58f6a0e344e94ed38fce0e3452b46678cce29c2768c54f01420dfa767c69d0d510b560c882d494ab28844fd87b9870a0e4c3dc46698cd229c46e08a428cd31994333ca45070a2952332c39113f5196632c87e10fca0e443e646598cb20e4c1cb8a448cb329c41ca8a428a2b145425785168c8b020c0c083931cfe196405a40ab87761082054c11f057e0604055813d015202b43338663023902ae33486650cc61914055811c9d873b0c097822e9d9b0f0c2054eaf8a9e3aba761ce1d1d8608c2765c13f1d93056408e46618d3a1982763cea9027d3b1676288ed08f6290a762c47308de2352761c58908a93b06018806684c70424131470b86c61b6636c870a9d7f049407981509d7b03641174ebb8222108a75cc75d0bd13ade12886990e253ad6047808d129d1d7e313875e9d671d7418741b3841206ac0d982969d63026c1044eaf8142082236ec01501ed05960b286dc9d5b04bc0be4eab82e23782751c29105ba182c3068ea29d5319ac350424188e60902753c2bf0d36191414f8101044a0992752c64109593a8e0d4820902ee099a750c3bb1bd93a7e32086b49d3b00c402180189d3700cc17f4e9989e60c7270ac1911c293a5e06c80fa9b033604673422d83ee08b232bc65706c53a5633586ac9d27173c17b4e918c6e3832116c22d0031049e09281270b4d0a8608f82a09d1f049409380188df71bec36b4e8d8caa1c9a745c34519dd14f62d5861e86430c8429e83629d13161430f4e878a063a1632086769d07011c0334e818a4a07f232bc657016939fe2398627061d0a862e682a08adf18e42b74e7d8e521aa273dc0990a9939ce24d8e728b9f19fc35e44418b9e0c842204e799bb6099a3abc5df08b11a9622c8457077612322f5c52d0c4a11ec09085cb064217ac35284408cdb19b43ab4e778246173c1504e75812e15323afc75f061d39ce2d9861e9c7313b40dd4e358256115a718c4f706391a9635287549c5738242994e238c2e108a710c65b0d590b5631a82d49c2b18d416a8e039c460c3a6fecceb06a22fda6fcc34f17d91cd60a08e25061d1abe35787349bb3020c0a14dbb808601a2399c70d0e65195e36a86569b1313ac2894c2b89ae0bf23b0c6430d711d7e2f5875d8e521c1a021c041008605f23adcddb04c91d662a1837e8ea703942c582348ea30b7c6fc474d804238523a5c4c91c050af615e8e208e7f3624615473b869638e2398c2bd1c611c6616f8e348e1f0b7c71547038c7215b207fc16d01fd1bf61708718865f131c6fe42d7857a0b5a171c2e3065d12860c68dd8861f1244250430985c20c22160c2e1061d094e160825284030b0c100432b85c60caa127c2c1049d0a7615f829c84070b0c10146b1857a36ea169c2bd05a50b4615e82d0859f0af416742f585be0bd2179c02d05e50bc616f82f085f30b7c17c43b585ca0ed2185c2e10615) (ReplayFast.packedGroup 6 0x19d40cd852b179a07047308b9b03862e8a1c7c033006a2e440668683079e0e3c5e08011001e1ba411e8bb10a4e0ce421d83b70ae62be21c7c033179e00cc01a8b910112006c008800d099a10f421f834b0cea19e41c786bf0e4a0c945e4443f80ee0d2c26680cd0a3a0b94295819b179a070428b85530a5e1c8431e851309da13ac5cd803f177d10f61a5851d099a01dc54c8a9b05ca193c32a86530d7e1c9c33e832b065a14bc299852b033610f421f85530c4a14e471d8bcd038214443a784dd0ce615dc337438f80ee14741c74a0b89d60c6a42fc2a304aa08ba37ec415170d1a0e04482fc8ce316f421b452b898e066c11e8243038207245d88bbb1736095457184b90379122e2cb852d09f9118e293833887733a140cd4089806600d400d800f001a136417d84d706460f5c04443258a3a0d2c19580d1159a14ba068c0770696021a044c089158501d617280d100ea18f2044c08907aa2e42044c4b1097e12bc192808907720f5464481db066e066c1b086750cfa18fc3728b07190a0d9c7038c928773328c643857503b6381419c83370cea19f421d83610c7e1ba43258b0719060c741b3841319220ee4057800700b1022604483d5194502261a5851d00ee076c0cd86750cfa19e435f86530e4a0cac1968e01010e0224297853306c210ec23180a50272154c2f183a709163232192c3d517c50c8e25884bf095e006c008800f001a0b941d6885f0d062c441918be117c615d419286750c7e1ba42958bdb0a3a19c426f8bd9063a08fc5e984b300222c7a295c339066e10ec1b083b1160e104c18e8bd8864b076c25f819a864712cc25884bf095e0b942958ca30aea076c1928c8313e20c8c33a819a8647137c31f8671160e0c8c1b08337190d0c960ed8575063a104c11f8c5f03360c9433a8c870dd22c4c19c432583b615d4172819b0cea1ba44f883b1064a19c42708c3b048a08cc12a8c708a5712cc25884bf095e2c6c50581db033619d431f852b19262bbc644833706ce0d845838c848a57076c0cd86770c8219d417285750dfa2bbc29583ad18fa0c7458fcded04651bf62ba81db033619f432586750dd218fc19c833708760d841db83b1000e104c18e86fd00b202b46224b1b897e2c6c33a8e0496371ba42588b1b18c215e4577843b0672322258dc4bf03b6066c33b86410d7e282c1728575047e315c58d8c530a57137c33889f10a56140258dc4af06362adc1b08c55065701dc28e832a962710ec1d84b11972212cc11f8af917051a0e1238682960f137c01e830c95e309540de4683896612fc00d801115e22df4341823d18092c0e26f85028d07090c60a81db0466092c12a8be909c200ec0d3868303352bc6259801115e208f45d88af9854608d2571c243046609545dd430995c60c22578c0cd097e006c0ed819b0cfa1974325811513e2017c04180f095df0d2c4f84ae98dfa2b8e56883b294170d5c4f8432b86960caa42fc4b3095e0044006885f1942282c209831d082a3202505ca0b075a37b411f823318b9217e42f8115048e2f32561c3d707aa328250cc5b314312ade25884af06ce0c6c0098336954f01dc28e834b1bca0caa551c4d3005e066a54ec1c303351a0e3418676952b110c72a4a93805e1d722bcc0d30af20eda544c4b109761672543ce090a5d2a0e2ae850094ff137c2804657842a14ba114c215043a2062065cae3019608a432b8a87005e0b2416584ed037e00e472281c103c6134c11c8a8314fe2ba454e8aa2950f2a24543865705922ce46e8823916052a2632b824304722a0c5614a87848a195a540c02f1d26066a32bc2c9059639140e081e103c63cb458d8a8109a600bc0cd867d0c962c7c5758aa7007a195a114c0cb0452131c2698b328453032c1148ae29473190427f4969807a016a32bc0ad00b10b7e25d859e845715fc06d83ff1c9508a61148a83045628e45418f2d05920b2c11f802f160e195c589422b847e2c0a114c22904563cb416482cb05be25a45418b13005e195e32b81b70382066c0e084df0cee1904280855915d1195e017804514fe076c32b819a95070b1c16482cb046208bc25c8015037d0b7e16382c905bd25a616382c916723c5458142df960e3c545a4422b858e0b245b98f15162108a61148b3304562a4c7968b43007a00bc57c81d3033619f43258059015a2ada115c02f16de3bec0e0819b0cfa1aec17a835d156d08a6577822915063bec0ef8239163508a61148a951df6077c11c8b20845308a4707802f12d22a2477d81c115e108a601782df12d20d0c28e8229045619ba4b4cf2d05920b2c26e84df037e0114543422b8d760bd2114c2c7059208ac114896895df076c7968dcd164e2bbc5a245cf8b9e0bd2577c02f1e5a066c33e86770c961aec32082f71dbe15645774edf85920b2c280850709ba06fc01c843300b5389e25b81be8caf008c33e86bb0e1e031c1ae83430cad373626f803d0042373232bc4df007a19d433e86770c7e192c32086fd00b601642808187011e15642aa86569c1f0b1c1658df58a4e01fc0fe4af1833619dc57886410ab214026e6c19b0cea19f433b863f0c961904160805b085a140a065cae301960b2c16484af037e12c400982c7059607f2586ce850a0128e611f8b1090e32c3451b8edf10e1032e0658b0d147121de43b8ad995b22602586c4131b9a))) (q (ReplayFast.packedGroup 6 0x1cbc2e24f958b3217ea7c9c7531bd93bde77b85cd0e9e17a2763cee9023e3b1a7c8c4e70a193e3e1488e889673152c59c4c95992a0f4c63c43c187822f3a7c6c3bd1f17108420e810f06350bb617682e90839162e176858b09793a8e1488ea301ff06a407f4f89877a10727c3c46f1c061cc237dc54307491ac60c886b08247048c37d83209f0b11640b78424914703b44514f83888228342198a209f0310d45144f7f8bd219b409f4f7d90b60e1442e49bb870a26ea7bdc43512393de65e989e09eef07540e18b989eeb3ab470381ea9ee707540e18cbe9c6b18d40c4846f1c0618a2243c4871c693b5e76b87cc928f251c4a483891299251e1c68393128d3dc61d2856a9c4b03ac7124f6f802e00540514eb388de3acc7214511892e173411381030a213db634d829c9ed704441344919872624627b4c1d51b6117b6316859108e617b464648df81d603b446f48e191da10c44704f67886a1f027b2c433141d3d8e4718a1e9ec3064c24e4f5f852a07a27aec30718753d660ea8f589eb7040c5ec4f5983a62f12358c4710d613d5e31a86b19c061ac23a1c7290e853d5631882409ea707ac0d48f51852a07ba7a7c10f037d391e7238a7e855b0ab40be4f4d886a271229cc0210a713d2e070817c9b97372c6098c07068630227a4c1eb1e8f06a414a4f4589ca0c42708c02115c600f47084f438222099a7a0c01500cd173e01785ce834b13940d24427884e385a1dbc3b7172208f45d84df19be20cb2765c02b03351d162c88c8d0e8a1712384c18108e6323471287090e0e02b433185d31d9538962398c8d1c4a050a79fc62704813cf679680510a9e2e3a534ca71112a10ac5344f3b90b626e414789fa825b04b42d34f399e720a2413987709e731e8c1388782931f263c14482731065263e4c7827111293cde6e98d6d0ab235aa79acf35176e07345ca4f3583ba072c6594f338066019a798c80b01d6227a797c43113ad3cb602881ba8b2716442c94f07854a08d2471c4351449110622088e29dfb289450f843510cd3bee2ac8d8c9dbf10d43d94c9f9dbe15742ad8c9e9dbf32442ac8c8e9d77003c009806a9d6f14d40be4ead86da014418d4e9f8c7e0b023a4c14f00dd1cbe39787489d2705dc05e4e479c8e0162744c19705b93a1e32980d09cff008c73f4e85808e282a73fc0591c5a1c3a397c72f0abd39f673e82830502225273ec9eb05122152737c2070aa138ee0b38171017938c66cb8da5068a30e2703c047063510fe21f82f49c0b064c05e41ad8a9206b20d9c09d03651d46265875094bf132452f4ac380522b0a2b9c1d30ae538061f38c5e96e703845b94de5804e066a401c029100528462628e6e888310d4508432181220c82091c123088132062698c809b9b18e416e4b89821a2e22571c02115c50c0e26c8302991b061473f46b18c6a1ac2641c3ff1df91d6604c8758990300bc17a499f82ce05c406147a58f4a268c1c6899e98fb0744771491992320e3448d4c5f899e0bda622c443067130ee2d98eba97d3139c274861e97a712145e94bd98b52094236cc30f0db20d925e9c3bb179f04ac22a4bcd8c2e184c2c68e5e978305bc0b48150977f00540858e88973707940364b8f89de0c6a5c6c04b02f92e260d78266970f064c04a817c96fb2df411e8b7f848e34f25becc93047e315a5b9c17502e62dbe2c48234893b127404c817c9693060c0c681890ed522e637f86ec909b22e407780eb109922e63f780ed11712d161138248968732341238dac9673151c25e44478c26378215ec635057901f603e844706712cce30686130bf5126624c8eac964f09e413b8890964310547834b1f8afe0f3258dc04500cd1b1e363867c834707fc0d14a83898e07545414b138b7a165a537c45d14dd14a629484fc94bf17942cb45938b26297a588c01701ed1d3601d874c960f036407b432f804e0cba578ce8703352bbe35f832a95c7131c7024acd898e066a561c34505e916962fc85a482cb05941b14a998db60d8a53dc04500d527662c0895581b208d2445c58115f121f626c8f00861b00fc272830c8a67126c24e853290070d1417c47db93b2297c10989548e67160411a46fd870a0e2c43a467390da0e4443e466f9126164444844dd89ba19bc4458473111919be23084671125193e2c0859e8b0b1614187463d8dea1ad22c2c7330ac115de0c886350b96117c3988e7d0bd115ce00e80ad0a7329ec02f4533808e0c62295c0511c6113763fd88030ff90c0e1fd8302887f3a7c28043ad95921f6a1c7c38f048e0eb20d2c03f03490eb61c78033006a0edc1c78033006a0eb41228b84875b00d401983ad071e13442ba8683079e006c008800d087e066c33a86e9076a104c20a8b87063a12e457c443f83821374578843e89bb12e41198255087f13745bf43ad871e00cc01a801b001a034c0668b83075a19d42688245170a066c0e08b81065e070c5c68b7f075f13b457843ad801e00d4019843f019a034c5c18009071e1a0c008800d075a1afc3748b8f15f212e42c2852b06722e2428e834b06560cb41b083af063610744f9452b8aea0f3c0198035001a10ec1d88413063a1bf228bc2db057514462d48eb689bb070c5c0443f871e12ec019803500222be41db443d8d3a0a7a1dbc23f048e2e0a1c7c089006600d400d8011001a2e445e784cd071e) (q (ReplayFast.packedGroup 6 0x4c40c886350e621ab43868ed7061d211615a88010c4e090415788449933187430d8fdb1cd606fa4f1c18b0c4e38d4237893313a60c3c38286d50642278c0958457090a3cba4e7c393071a28b24dbc18b092203ac7128991020602a415789b68d6318d4358494b939e08444a549ed917e0844457496792ce08444f6485790ae3d325efc92f023a2efe3e287c113d710d43bb4799885a1e624eec289108d275e4eb87b505121dd24ebc28105061e0a3d1c7b90f6d1e7e01f8f44846f1e8c11b828f04fa1e7a3d1c7b50f0609dc3d14959831a0b4a497ca25042a250a44ac81b0fb3084442347b18b2222523ccc7d90f621e623ecc7d9042a08444ee47d9925e08744ac47b18f62084c3ec496590a6084441048578422250a3f2c9610422279a3c0c857042220923b7c76f0f0227ac10889648f0336f4726476f93ae1f92114c78104521dd4109876e8f0321543c0821110452e26410888f042a1dfa537c77710ce085440d49d79b7a1ed24c4c40f08220eec244495b92ae2584215895a92af10d421689569167036c204475b927e08443e0458b8c2618347ca45118c3a186c0f781eb052a096c28841318fc21f9c239878a823b04c415a89d700c204742a18b8f10c2162c7d688b3056a158c7af458b80c2150c5c7853f0a8204443ad858a91673e5c71148978c26185c7c247ed9efa21923adc4b5017602e430e861b0a2305f41548fb28263275c08e85110c1a3e3c0308543171e14fc2a08131096a21842c5c6170b162e2225ac50b0ad504c63068f8f0262158c7d38860826302ec05c80630c2e12d43f6875b1fc604c23f6c4b303be3f8c44b45119e0e1442337c7ef04f21fb2288c11d0a2221a42a1853711660adc157866f0c5a3df43f8886b048220e2337c7fd106221ec439866f112621042d484970c463bda459c11d0a2221a42a188650fe2211c42d862d1efa1ac2288c9d700c204742a1855300c602940e086130c1a14dc5df82cd032e3a2415b82af044609ac0f286890ad619dc05c8fd71bce3f547d98131002e044c11786a514de10d451186230a211986459898d0cc22622537c489119629bc0758c9919362f7c2608de4977f275c08e8bbf1e9601847d68f5e9eab188c4f44f4b8a1619b25dfc9d7023a1da40308fad1ebe018c2b1850b177e2182783c60d1cc709ac48cce891055225e30e861b0c2e09a40be88431e0d225607585cd1ed9210e30e861b01ba3d2a08ec9d700c601843068919056a065c7448f8f055e07940988fb31bea3f540bb8f97002e3f5c1c1822f0226047415782b7056a398c3ff8895112e210c44786230481398e15782b7056a184c7318f550d4a122426e8c989eab1564432886b0bda1fc264ccc99047a3512731c891100222647aa8844823b065c15781311faa005c0898f630c1a0abc0cb81311f2e0e0c0808df51f663a2413582b7056a014c08e84350c261a9451188c7143619860bf8f98823b398c47689b314e605fc07582a10cc20472731c6311452267412088ca8263187430d8fd51f66398a096c1310259246677e8f9f12311d6e0fb82a30eb53ece03d8fd492333f0c48c8f629f3f3ee421a8fca92333f0c48c8fb31e9929be5378f9e9fcb10844304fe382222182169c62f05a53e7e7628a7294df3b145248ec514dd29a67cf89b8910f29a47f18887111d3bde23d8ef69fc710d42168a629fc310ac4738e2514d53f7e1a28c788ebf14b43af4bcb979615742ac8bc697972f142ad8bca86f702641bd4fdd807a384e0108e129fb701347d64fd9832206140c587ee9faf187430d85709fab14840fe4fd3893a0e8a7e4ca210b22288a4ebc9d701813e9622089191f921e447d24f9189aa3e427e7cc3b10c1275e4eb836d1f9d3f4620e88609f9f185c7498da29f9b13bc18b4e9382d23a4a7e1cfcd1129275e7e183a292a7275c10989529f9b215c10988249f97211c109881a9f93223c429821310413f1e4308ee185da3b82062c16901893f0e30b8fc3017a05dc2a185410096368a7e2c2b103f922ee429817f11753f0e06085630a82150c30b81691eea368e211886190c2368a7e0c847138a3efe21a89c09f7b11046d14fbb899a14e27dcc9c10f231e4450f4f9f93f2084c49b493b885224ea0a1cf9f1d2a050a7dbc9c313820e2c1c889c69f6b250c1098a249f67084c4a149b18242047c4d84fb188f6119c51d4faf8b362cca09ec1831f3e3a5409e4fad8c3a184c30d860d1f59147e28f833694e302641d1491994e2279c10989608f23084c49f478f92321e441c2878e8097012c18d4fad9c9e06fa7d5c4e709e207b27d4c0ef0ff926ee4e089bb13712efe2a085430182381c30b8e5f177e108c775816901853e9e29f85410a86185c0308e070b1607a45c481be8b170a540ef8a190222162c1344fa5886a3e827ccc0eb0b953e5e0b48f968ec715042a18617086610b43b187bb1f321ef2336c4350a82150c30b84331b463e2c3b38a0d077a397a2e5c5cb08ce04843364fa3886628ca7d0c43313a914464cc8a2312f2281415f8510910f10a444343c1890a0f025c4c617171237dc0888b8f0b1610925cbc1d3172d3ab62778eac9f3f060c1694f9d878a16327b6cb45044e3db43474f9b9bce11627cccf8d1cbd19b609f866d1c8503160bb80c49f2f05dc0614f7f877a1082397c4791efd18ae31585910a5a) (ReplayFast.packedGroup 6 0x1e6c3e787c90c52024418f8a990d590b0e3da8f4484930ac40474241928e08444dd41819e8a273c08089e31295023e04782b70301089604184710e6906061208895023a06645c4824903020892124c241023a215c7a24241823a1ddc08e8b891e5e1d8c7978b89023a150c2a0850b096a3dd45648e22844b19b45c4811d0a163f5403c8df30a210606159808e827b20dc10888168263302c0568bb4820b1f444a7821113a504064b387e6811f2e242a1811d027a023c08088910efe1ff443d88211e96060424b82c3055e224c3fe86130c1a14dc30b8841023e1734082883105220b74753816702d21d3c1328e430ea6116c22a84dc820b173431185a9044e1c4434e8ee88203023c09e8b890a8609047a58431020a0404144813111b20e244694131971204041c184b5048202c409e808f0862150c7a58105023a04c41c48591085a0abc51b8225052230543278df6844b1e9434a897e8203023c4638b89027a023c12085431e9610c40828289171204f404782410862150c7a581050c1a14dc30b813101d61644216810105220b74157816904ca08943a982490d221a3c36d869b06ca3ba41838a19135504065c4813d011e090421885431e96041409880eb085a125c30b82af093e19844c3896b0152040421083bb0866261224fc18701d6172c21686130c2e10cc34a849f134e26ac4d7816f0776115440f845b0dae268c2e98dd8893f061c07585cb085a10cc34a89a7135602ac4d74131830e183430980eb085a172c5268a4f093e260c14882dd1bee0abc0b382250ea604c44d2449f8d2a0abc4d24105830e150c4768a51093e04141c48a42893f03ac309860d0c2e09ac13882dd13160abc0b381691366099411287531d8e116c233845514d904162a18a51092e183407581870c2e127c14882dd055e05a44d98265023e173405482250ea60a7c0828ec70d42299423386db103e29b224fc54314a2125c075898b020602a415789b28863150c53988ef14a60a2424b843101d60a244c6810301520abc4da443194a6125c477860d01d6185c14882dd055e05a44da826501521d4c0828ded14cd0906047813d023a1f843f18789051203ac0bf85cb085a1f743eb82410f420abc3d8424182fe03ac306861305220b746fb82af02ce08943a98bdf02633b1c22d8454811f04f45c485430262127c2188663011e0e4c1c6886c811f189c0c785430aa609043fa87eb011e150c3fa85370c2e10a421787f90fee3b643f9830f0db21c1418386d51db60c843fd42418c4e063c30681c10c2614dc30b8473191a1c1436a859104823ae4384808f0db20d8c18f85c704d609cc16e82af02ce05a441f882904ca1d4c22c45c785c211cc64687070e52390c2e485c70bfe17b4313874509be13047528a7e8e130abc41e46639712150c4e788448863127c0c78b890a8622644138431011a18b42a1887f0a6e185c214842f1112221476c88790db20c3c18387051db61b54190888c893f2e242a1811d0ed61e0c3c2877b0c5a38d412082af0ee504c621a813088630e4c1c68a2e826304c409e8b890a863ad424f89cf086222bc2a188db0c4e062c29b8617085623844738ec511aa0c3c36c8705060e1b5476d832111d110c607584730c4e062c306861704823234384870704d6174c16e842b086204fc1578169135a26a405589b0893f150c75a860d023a185c769849f04d609c416e8991055e05a41328753085637b4535449f91e2198c2158431093e29ac5308a49010626dc1488ea10912303a331c8f10a86295c0c585371492020c23889b70db23d747f04131886a04c20a1c753143104c65c4811d0f161e743f381310a861f440488627031614dc30b84310faa0eb43e68ed7191a1b6438283070daa3b6c19087de827b2e242a1811d0c261f4c0a18965023a2e242a186130fa6050c3f28f5512c6270414481871e96084472686291156253435586ad086603ac33186db12a2172c4ae83bb103e02c40598ec90279207e29b836506c60c1c18f88968287184c08e8b890a861f4c29b81430c5a277c42c881f10961fbc047838d0b2209046468eb9106e1c1442886d5026a0d8c18f884e92b300fc0d3484f88521a94427481f850608444ac87eb103e1ab41c6870d1919277e29b811d1712150c30987d3086a050e7ec878113da259c75a80eb0c4e11cc0a189d31daa1b643848307105610ac61d89de828711cc31380eb0502050c05887088fa7275c4f487b30fc21dfc3f1878916920b4c21680eb08661a9c3eb85cb0fa61a6c3ee83bb05421e9c09a8f9a93d3275c7ec89e90eea1dac3c2877b0e621ab43868e35191927a621a8c9a92c727a4108896297bf10d43d3469581d6040c13e8227023e02a47ad8603087b10f434a47b18fc61e9c3d88788971304747128b8917be047421a8a6e9c4b04743e08e2517bd24be49787c490eb10d443a4859904e084442c4e4d8422255a3e4c7b30f361f3c3f187c90c5210cc35687d30db60c8472687dc9ebf197c38f4f558c5e3d527a5c08f011a25327a2c7e50fc1050e0758142959330ec5644f2f823a1f12783c55d0ab636e277bc7c117132e247b18215127d388e14a8e229cd735ac2de8d6e9c9b04ac24284569c6b0e143bc4e25823a27aa711c1ef03d201147d647b58f6a1f9c3e68ed7032218d47c34dbd88de380a64dc7b50fce)))) (q (q (ReplayFast.packedGroup 6 0x7c5bb835715790bce37c86c4803f007c592883704862b8200fc2f3003d1b9e24b84930a3a0c9a00fc01f10a22dd2179c01f16ea20fc54d881d0dcd007e41b8ae1107e2a6c00f849709220bcc0e081e115fe2b9c059803b0736016432686e685e720fc54d849709220bcc36186e310620e6a179c2f31676135c24a87d50a262b9c2758e17169520fe1798b3b006620fc6f18b74907f213c36f863f107e1b9438e86e10e460bcc59d803316ee155c260886d0a020704035486d96ee1304253852e90b3125c24a8f20909f125c248839b014a21445cd8b7485e720dc5708497092a12441f482f30d7a1ae435a867f0df21b8421c839b022e04540528b2515362e6c5ba884f15790ca603b832888ff04ec23f48578926125406683b290a3125c24883990aba2bfa427c32f15fd20de41b884b892227da420c03d061520de420883716762116201815490832db41a98b76907b125c248883c907f125c24a8039008e0c2c5a5483d99021f7c1cd483795fe134c24b8491106e32043f686b50dc20e6c10d85ce906f0d3c5bb439f873e1b8c33c47ed892e12443f6483181662bfa414c4d31539209e00e8058903f1b2440ec67f15c51ee60c88f568f471e8c3dc89f7071a27ba40bcdf51bc1118e03f8462901f0e8404b80f91003014440048099b7e06fa402c23f1805200627b831a8ffb16bc21147fb896e12c428942a18b1208c20a0c11f05423aa40a047f99d6e03e22c3c5870b06187a3fbc5ab0c3e161c21247f58c7239a210fc32f03aa19e4345821e8fdb32043ef83988fd7282c275804b00a203e23f2c4ed03791f7e37186b68fbb15f42bd861e8fab078473047d381a237ac1954763831a015410b8e21016d017e20c804f0639017602f800100b906060c081d90ec51f465f4850c87df0fbc28a47cf8a5608242a78fcc8137006404d804504111d0e0e181d119651cee2088b1f081502d671080b487e71d0c2f343ef83ce13b4286425187de33ac68583f31891060639d8cde82ab00d417f415382aa054c0c041058d561a9c34b869b020a09423e6c6130c1215a23e4cf931bed1ed666b8cdd06b233823d8c6130c1215b22e8c5090a1617423d2c03314f51e760e987788c6300f42ac84c103ba391a2c2c51d1e2d061631881850b09172e44d88a5042622722e4c5cb0b911e6e2628ac28d33148434c47898b563dfa3c0c27d1eb51dee0118e008ef313346f243c18bae0f02243c5d5090d1dd62d98f428ed713dc7964165892e05923b1c1c519511d162788f3c86db0db45c7473b8392329239ac357067a3022388cce119ae0d745f547078e222912336cc230e0e0d3c1ab833d182d13be277866c8e531ca439a834f06ae301a39acc0b06ba3542394cd6d1aae0d446094713867a353a388c87514811c2e2df85c31a191c26008801500d51c1e383833f06a23612383cc1f0676309a382c91312220e4448346d59ee61b5236dc047171d171e2e386db1282082c4e146db841e08644964661808a198236cc16f08a91b5e37f86b687e30d541ad8ce687df0fbc62683ed18850fbe1f883ef19e11b5667f81c9194d073e66f8b9d194a073c25a46a98ac60302351c097017919be27881b88b97172c105821912bd17b633785ec8d43030471d8e931fa517262e489028d3b203c404821310091a662788e6e8d232e7466f81cf19490b7616e89f88cdf074c7bb466d901a247414789008ccb075c5c94663898e36e2314c6630c5207640e28b988c5318a45db466383ae076c0e38cb28cc313c40dd462983922e522f6c6290bda2e82314c1db038e32a230dc1d9174117b60ed81c91725174e10788188b97279410789308b93248c10988f48b8f23cc47f8213122515064838913070e2422190c32113ed144648a891108522432277c9b90516216a26ec385140d0afe15f89fa896b245448884351015127e24f8d9707aa364224fc3d307ce36d2232ca251eca219a220c55713f110f619e834f19c90926124843c84f3289413c897a8863304c19f8d62848310c412044338866290a21ecfd9117510ce7d1887288630a3c33743658cca28921b1c61709de3e2c7e643219b82287a0c7cb27031e0a3c418431f88823e0c432430f8c660b5a183c4d30b9d0b761c589ee858709e4147882e857f10d442d429f886a1fc2124cfd90312060c3fe40e581ca103a120c8b504ee2002112c0ab0911063e593898a830f2eec0568c14830310f45ec41598c3a186c29081fd1f6601e40be413d857e16a413982270e261a64351811d97b204160ac829e8203063c1124091984a360c39d835f06b63612047c08f0572023c15a8b890a8604741248091020221643c0813d0b9a1fb4311810510a621240c78eb2820b188c1418211031a0b4c4108dbd103904063c289d70eea1de43bf87830f46188c23781911c060b4a048c08f056a2e242a180910482023c0488101056a04144b185911eaa2e2412485430c2614dc0c089951262272c2e6842d13b6061c36b87290bd211d42328f7913a9061e2a182b513a2184c19089e117a63e820c0c5911e960844314892b1292253435686a90b9a1b6c3948e430bce0d1c1b14105812210d4080c187011e0ad45c48543023a184c29b8f45139e04040828eb512960604313846f063e1c2c1874091811e0ad45c48543023a275c16187a31dbe184c29b84350fc6) (q (ReplayFast.packedGroup 6 0xe0c175845107762832175c7df00ca007c247849105d605c40bd837506e61f7443a861108aa0eec2e78a3285d70cc43ef801f0706152c29786110c2615f4175801f092212f426c857b13ed14be247801f0fbe1b8c1c1854b06620bac25e84d90a5d1b8e2bf845502de05cc37187dc8a5f12442b389f688cb175c25e833108ad0e662be857f179d019603283cf0b42007a032c06507310f7e56e8357153d0e662488495003e17e451b83990a5e2daa1bbcb6707be2cda062c4eb1e3d0196436806502f6123c00f83770fba0e0c43a888d06f20bac23280c48b9f0bac00f83830b9e0312449c9f70f820e5450f488d8c22105c442487582f605dc24783830c3e2234174831306e612442eb887513ed2236212844b06f10dde03281770c2e0ddc21145cf89b2159e2b385ce8af7123c2b3857b0c3e11142e7cb31069e2daa2bdca75069e29da2b3c34d06a62cda2a5c54b06260dfa032c06510d9155e26c82fc80cb01941c18de108ca0e0c1bf83131bc20cc4175801f091e155c25e88930af605e4210455785d615fc25e4465879e007c1c184d909aa159c1cf85cf166a155c23245cf803e13641cf834f10950e7e59b83d307c22d9c2218b6a80cb007c24883830a8601941cf84d909aa0c9c2218a1f13ee1fb42e78b368fdb0d3c2ab8b34873f007c1c180650afe185c1768b38864f007c26c84d510ea0c9c3f68b2b166a155c1cf47ed911a1b9c5a985570fd9223635f86b319010c9e43a801f09aa2d545b8832715f921d600f84d9111a2d5419d8b3680cb185c43a842106e20192449c5d70c3e37842d58888911b0cf41a78b2a8e1f12e418980c4888f0fac56d439b825e006218ac3e30e1d0bc60078b10803f125c248801f1409031659c837906fe0cc40bb87fd0979007e430801f10da0eec18f401f803e2182032c16f02ee111c22c401f90da0e0c43a801f0c2e184c1b88eef0841007e1c1887506260ba443680650bae21b41c1888d02ee3784199810b10ea0c5417482f100ca007c4498b65073620dc32186b9018a0bc400f8b35099e0bdc00d801891270e0c43a888d0836123c0bc861f0626019400f84910a1a18dc7e440c5892227dc43282fd06023c045e980c5118e1f040418a9f022a29e2446c38310ea0c4c174886d00ca108430885ab110a3784444c331097922160b8837308b121d620f841d02ee185c1bf486d8926124450d439b879e0e6a3abc17108b1114622884530c263aaa09ac1350ead175e2eb85db0979214601a8304909f2b441854761899e1d823efc49509222852371c61706e21092370c4e90b5612f227ec6370ad90e6e5b282fd07ba2cd21ccc35306ae2ad2178c01f07360bc42ab8497092a124442787df09fa1b841a985bd07c60e6437184368fbf12542488b2f0b7a0f543ef843689fb213c032801f09fa0fac1ea8e7115a913f600f806509fa1bcc37488371ce2091c56a46e196c60f54370484f90960e6c00f82f106ae2aac1cd835706a6019455a883d87ea0bf2178c4c305e12076180840c8dc71b8c37b46e18dc22d8a3efc81d106d1c8e1f58a7c8e1f0fac56b452f86aa2aea1cdc01f092a12442978b6b07c616f421b839b0de61ba441b8b6700ca1c3c1fe88748e1f0c1401a88748a5f0e6c032801f092a12447388add0b7a0fac21b86f30dd214bc17e439b803e130c387839b15751b8641b86eb0dea13f2366c02906521b2c17a4671865e2bf21cfc49709220cf437383990dc21b32032c01f00ca0e7c3ef44fd892a1244338439f873e13f417f80350e3b091c54f44fd9576124c24a83cf09fa1ba441b8ab307ea2ad41a989f3077627d227ec3cf092a12443798670873f12fc1cf84fd15f914be1e783f5106e2d9a27ec4970922155c1ab83990dc21b94391871d0a5e1294253859109f91f7e03284d71572135c5b8835716e212441c18afb0ad6156c520470f95562bb41cfc4970922157419780b1073d1b7e1978aec80cb019400f84b3048e08fc5638b0501b22be235ac595154d18f63638858864f125c24984910aba0e6436f86e50d7e1c7419384a715050bc61a782f08b9f0d345b5439b86a20bc624a849107ce16f4178863d086d0ca624b84930651019600f84b300ca1c3c35987df0d7e0e6c54b834f0dce00bc38c8a8b151e110c442824714f90e6e35a86e1092e124441e834f073612fc35c86f9109e01542e7484f87ce125424884388e1f12fc42780230e1e031c428484f952e00bc06347df8d721c043ef8a9715220d3c1f6883e8fbf0f9c35c8701097e20f41a7883f0fbe02cc57b483d90a220f40598afc80cb007c032834f096612fc24b8495109e00e402383e705e21acc35c863f0d7e1ba4380830b0dce20dc41f8b3f167a2d0443f886c910b0fe472a484f909e3b04436487f87f22a5241fc493092220fa436c065069e1fb42ad8247157d0196427885119021acc35e867f0c7e21b40328875848e2b72032c031157637bc0e0806490db125c24a8039008e21b23b0c3dd0ec121b61858b46909f0f9c427485186a22aea427c0a5097e1f7c1a8834f15751d8617b8761106f124c24a857507611f7e24b849107361f7c178447d892612542ba83db08fa22e41d8447d892612442f283db08f91c66249849507ba15d441b8718907f179423e48378ec20ec2418c495092204541eb843910ae207637486f2803f) (ReplayFast.packedGroup 6 0x3361ae80250696379c6904081897212cc286407586ba0d5c0128d2306be349c1a58d21079e10141fc8d2b1a4a15d403a8ba7073e347c20a8081011232aa040c34b06ba0094690808106c2379a044c031008a078c035408186960d740128d2109ca00fc18886c50c860ec421d846280eb0d7401283571a460d2c69080751e46347a03ac3cf06be0d740128d2707f210146958d250aea0d740128b0100ea074c665402586be020401280cd02a900961af834b004a020404480f11582317462d8c2b08020fd41e78c6118b215d403a81d3187d022604480cd18ba3c645c140cd8602100c26b8d44810303c4012834b06be020404481190982316c20083f518c2001c62c408186be0d2c01280cd01e20464067808118b1046626086ef02aa100c1fe8d47000e34fa067c02506be316c053c44308c501d620a803d004e0d5c1a587790cea19f431f86e900ea192c160830b076a25a402c84e3019e046405381648103207c08e4007882a137c17085bd07aa15d4040800705821b1431f86c10e2a1c5c25685290b2d03c6012835706960d7c06680f1019234dc4228c5681e3314c4228d2c819b34c44228c5481932adc1b38ddf001a003c584831a810315d426f84c9082a16f41da86eb0dd2190439b848a804b091c1918081080200941a5807f1a690206012800f06be091c6a3805789b2377a012c32306be00941fa83fb048e351a012c29d06120094191835f0ae634fa012c29d019212c425b8323079e0d2c1af82471bbe0034005865d06360d9c69884011a69002e08a80cd05ca009401e84150a7212a416086c90cbe193400580f10102015a32ecd2d080234ba29cc115019a009401e8415076a14e4378438f86ce0c6a184c32306ae0d7c69b840116fd0a76191835f019212c414e83f508023c045d6838f1bbd0a767808bae81930c8c1af80c9053a3c041848baf07ea2eb2184c29d06460c241fa85738802350c26481150ae6333a184c35f06960a741918d3f07f6091c32e429d81920c8c1e7835706960d7c066829d1a6234dc19c83371e0210ec1b08367175e34b4173c03d082a0b9a14ec323080203a41ab8b7d06460f3c20080c91bbe0e3c184834b048e34d414e8d2e861303341a58247007a34d419c8337082a10ec1b082e7909e0eca064c323079e0b9c1ab834b06be136426b82fb0192006401c82471a6a34f46a4865d06720cdc55b8d4308760d8469780cd082a2ba2064c32309ae136425783cf06960d7c38780c9048e34d2064c015019203a419c83370876041c1b0810b063a091c6a18d491a5e137c20a83088e1f0fd41e183391a61197669a8c451a8d0c8e191801105fd0c8e398865d064514e632f864d01e2020c02b43238e1e014c0748c2b05fa155c17f83231a82045429c465d8e821cc432e870f06961b8c08a8c2b0a7234ca3a0c35f048e1d02398c65d06960d7c1f583d70e621d0437185571a691d062ab8d468e63155c6a1465d89660bf229cc4c1004a2b8c0ed867d0a721974325808300b6001c078470f86960d7c04446fd8afe1b8e22183ca81130bf474d82ff09622ebc5d4800f011231145d6469f89aa135c6954693835208220c2c3910309050e0a18df68d1f003c0fe467383b63842332ce370b3d19462218c828a7b126c29e4631897212cc289429b8742379a08fc11f053517ce08885b31bee09a42f4c1a90531173e2e7888f10e60e1c43d45cf8dfa19ca2d4c29904cd04061c981008b3b18e4744457d838a071c5ce457b8cca32922b3c567187230841a78c3086ab0d541a98c1e8acf159c1a8835d1b65159e6cb83571b1d15562aa835106ba36ba2aacd9506ae362a0a9c20b02a51096308842484eb0d3c13a454b89a6131c6aa452f8ca20212287c4b70962143a247c4b709621432228cc3b0ed61dd21efc4d71b110e7e1b38e8487371334543877886f33a1c33e437589c2140214ec367066d09d6177873f06a20d34619424f806203ea0cfcc9507d20f5c6c84161831206343bf415384ea067c652413d919e28d42398a32825f02b4318411d882a3c2a083c12f01cd041611385cd020a1a7c14e41058b221734311822704e604743a785e70bd216a43a085c5098213e43478b45005604140a987310d2e093c3c08bd9039213840b08107027a14dc2aa837510a60c9c447437587ca11cc0788f5f0a010c9e31c856882a709cc1138152823b1a4c34d811c85db1dac050880085d715fc1fd859c826710042ab406582660e6a00fc491092e281400f838305d613542b582eb003e135426c80650fbe21b43048491143e0bb44fb85670fda0e7c5068bd3080a0dd2176c32705d7019430587df05da0e0c43682eb0c1a12443878379097a0cc46f0809911250de61c180650c161f7c176886d0e1e0bac3068609003e0f7c1dd888906f10f7e31b859c85d71244175849314350bae00f857f00ca1824305849509220bac2ef8455179e05bc1ef845108422964472847716c60f5c1e98ad70dde2cc2228c0650c12007c2bf82eb08aa05bc30584950922108451b43df803e16642c0860b092a12443c48a67146e23944d5847b161e089c15d898705b60992175c01f09220f7c175437589220dd21bcc379110a3782175c065003e17cc2d04065803e21b41758065092228341efc9f7080a12141bac3df06e7231c075886485d721b43ef80650922))) (q (q (ReplayFast.packedGroup 6 0x31f430d446191d61182495c04503c638e2493ce091bf5248e4df842b108d248625c85a28ebb071c3a0405b80421d74716805a923b0d74183490d88023bfa24dc49b10c11dfe1e9874080b7008401d81c700b50ebe0f083ae8efb1dfc3be84290f051b7600686dc920707e415d427f92060a1413f88469207202c14088fe920300c407b48d1882a385a230c46111ae117c468446188c211cc51f48fd88de0af247ac8890ad923ce16286390b0d23be3b58c3a91db2804215885c91d3135432748e786be33ba470cc1511b708fc5ff48d9848e313a46acccd047e340a469cce3047e3322467c3bb083d22ee626823f187d22e60278b8c911b22340a848b591360542457c76b06fa20021bcc0ad00420de43ce48ab87fe3c3a452c14310021dd21e4c3f90791227601a80db07fa03ea283c5250979141628384a30a0904fe09f8eb088cb04fc23245d7827e175a370c13f0dc1019609f8064813704fc04d489b827e3a3a2e8c13f0ba1226609f8e78845b04fc116412d827e04b2093c13f024d225e09f8b38912b04fc5e64893827e3bc2447c13f1dd506b609f81ac8a9304fc2a4488d827e3a72444c13f1cbd221609f8e2890f704fc6ed45a7827e377229dc13f0b4d006609f8018897b04fc25e44a58bca12920bac2b101ed05ce0b98174830714ec0c14275870609d22bec1c30af91b361a286cc905300bc41446938a8a1a4a43ac6391c1905860c88160909f007c5694833803e2bd240fc01f1659201600f8a8c8fff007c5ae47ed803e2d6a3b4c01f16151d9e00f8ab08ecb007c5af4763803e2d323a8c01f16b11d1600f8b60839f07b40e74241859a0902278c4f119311cbe14587628ccf290c516838b0ccd1c3e27681e31ca11a0e5118fb1118d18ce27084c70392140a2cacd030af7091c6234069806601a2011c0230ea115865f88ce506ba33e22a6c57d0af514ce7188c291b0e0d2c61045178a8615a2272c1930d4504fe09f876489530e8c1d5848b81320e02226c2af03f9060e31982130ac104fe3b384350ed104d609a84888243060c090813e82eb05d430f444b89a63bd21e2c40f0bf2102a176c4e512b10606191818085d309740de42ad900a30d2112c0ef0b2a1cba002c0a1000904a62458129044a0bb436d81f100da203c2a68e910e060aea112c12909163abc7338e851ee104a628a8129096905267578b8f041104a6245853309520bb42958dd70ffe04440368421025205240cb85f303e21d4a0a4c2cb02920adc2f94149855a1d4a094c4a90a56375c400806d008e01ac01980310e123aec245874505da052410c8129018637847198c9f032621347508462825314ac08887ff084213dc165853305d202ec0be812903e207d409b844d078a187c25e84db0a2e1c3a094c111025204442108753056a17ca0a4c4a90a56375c08887ff100201b4023806b00661d14176848b059614cc2258683019a02ec0be8a410122052411246839bc2118c055831e889712a42958dd702221ffc210880100da011c03580330e12122c3a282ed059614cc43386831bc238cc23180ab0c76112a341c52b02221ffc2998383019a02ec341852b02220b2c0be812b02920ad404889cd147a0a2c3dc4683844a02444fc444b8c3e112c341474388220c7a112c22509191c3e29582cb0a6637dc2c0870f01760ab411a44a989160b2c29980471d5e2e3c104817102d6025c6dd80330e8612a41d387ec8917122c0364797841e1e5a3f6c6d501620d443db46838b0e0f2a2b9c913042a23ca245c76b008e0294341806b00361fb40cb881f06c202640618367096a1d0c24587d30ae5207e3f6804700d60c6c25b82af0d1d20361d0856a8fff13cc2d98f1e8fdb12d4341876b05320c8a3efc89f1e7e23f2341c76b008e14541ef8e850ff61b6c1d0856d0c1618e40358f970d1e0a8c14c826904f61ca44dc87df0d06082c49b47df9292082c48d479985660ac415486a509111e0629282ab03f91d3e0238edc8e87070c0ea8be68db7150c36d474189a62a02156c25f05591cc646f80ef0ffd0b7e25882de8cbf0d0c6af426d8cbe09c4136470f83a23cda2aec70f0aba3bea387cd8b0ab63652114c76f0f3208a2136c26d10a91bf613889268d833abc6f3469f92361a0e7bd880c8cbf20cc14089728cbb0fa41f38ca28c9b0d4401482f48aab155461b8555185a15541a78c1c849f036c127457383aa070c662453988861222294c48d0912148e221840e89c710143a444ad80ee021a254c1d5038632da245c1d5038632e21c4c38913a10ed61c48920864707543a143118a8a023a184cd0307ce339a17fc09704110b9634182fe85c302642a183a11bc10a766ff8c80839b18dc73441658b663daa097ccd5047a3132005c3d7001504766fb81be80eb0fdc37e4025804a0d74665811d195601d41978075039a156427084c11619047603a84c106960d740128d2106ae348c665855919960cbc0ea80cd1a3e046626f8b0c81e3007409740cf8a46111419c40cd86ce200203ac02506ba0334655807518a234a406781e104863442067c35d004a34a403a80cd195613b46288513048e1a7a066c35d004a033c68f803f019a0d2c690835f1a4e149c03f8c451a4a0d842728ccb03861de433a863f082a0c42067c02506ba0d5c691834b1a420d9c066407586ba00946948075063d) (ReplayFast.packedGroup 6 0x203408988490ad63bb40a98063053607cc4078fc68537054c030811305360afe780898b03d10a6e089859d02a615ac05d80b910560a6c43089f7024627ec2d3882e831f063c20d41538226167413d82bf0226054c7338e6109ae19be14d89cc82a70afc0a988788a7f0acc0fe4153857e3c640a942bf857e18dc73485690cde044c34882bf1dda18dc2b4853f1cd21b6c159868f13bd1c3e1a18d608d4b35d46a9834f1ad10386070817c857f1a9438780c102da159415f84d71bbe3984289800f1cce1e0449642bf8226167438780c104f60e841c18e3b132e13946f3829b057e27da4cbc6a50e1e21e60898e4510e7153425a483b90e620ec43c8f3f0fe503460688e8d1bf51c3e089859d04f61c3a421cf9702b215b2387c6a51e321a940a9c1130b3a0a6c3878e6702a50a6e394829b1b951a964cb86a503e23be442146918d2212d2352c6a5132f044c441c61b09691a96089859d04f620346f384b5030239442578f011b961a9242ecbb306ba2ee20a9c15313711a4679a86909087044c0c084b48d4b27ec4cb89fd020a25da2dac47708f6296a089c5b50225188e3c484bc88d704b4235411382260a54307c2af02f5171631185910b8905ee0bd8a228227044c2dac2b70529169e03182c703ee220a278c4bb0a4a217430f44618b4e108215fc861063e0afc22d84610776114a15fc7b91f81048e21a89fa82270a5c08981e501820e846f385650d5238ec0b681e11cce142414a82b5055e386446b80930c3e07f425d85b50d4a118406083a10706048c15f411382260a5c14a81971c3613c41934113852e077c73380630ad620343e6860f017202ec6f38295056a0abc1938571011e210c0ac8fb31faa044c352848908c2312411e8cd089e338ec27881ea9403232c5148f3f133911ae03d81fc88d311a4235473b8816038c39d48d79c3211b6049878088d704f4235846d11ad27d62e8861e93e706a4733495d900213ac3ba8316818b24ac3ba80c4924f02ec05c817c8a7b14f430f412f81d204ba421c843045d15f61a189268a9b15342be81d303a22e520e2c95d03a207124f7c94f037527b6153894685a318bc16849eb982a0d7c6bb458b9f5e162a475c0cb11d5162e2c5888893d305943b58a1891df23bc0b249e5859221ec00c817d01c209a230dc61b1dc51fde3fb87fd097917762d585dc92af042c4ab46618a8a19820a9c937120e054c4bb41c5994e071466d49e399e208fc66549e181ae038c20749df9d763f1a39ac5a710f6217219bc3370cd910c639a843090ef21847e7880102c9218e0488f3a90bb13a42da412390ba21dc21a8a05127e26640918a1a90bb218c41c881b02462172341c4610d050a7e14f88ca905f21e441d8105105d25f621a897c90ef26744a18a1d02462822424ce9303da0b0e4008da284ef21dc13b82c3109109de13b8ad893bb045c08d8b8093b7090c1228c928b5b16b413249d582ee14d410449d38fd63f3a4e8cfcf052926fe0ca8dcc8dfb16cc430427384e60a2437e427384e620924b0c9bf03cd255e1df841e904320844ab8960939f1c0c14c49cd857e27da350c197058a1a823e8c4d50bde1f424e3c4d50fba167a4dfc4ed101126c63ee8587081d1d0e10381e68bbb0b1c30f85d98bba1762332c6650e852056370886084e709cc40a48df8eea2182441c12d0b4e05f2089c013022505ee4cc89b112f105b60b6817b01791cc646f8731110526ee47588088b6317c42d8409b8026026a4dbc4b91c95269e4d38c70936b16cc28841bd91d606f24d9c25d0c3d039e07380188bb3176425e409b801a026a4b8ca2312e228a229ec53d0b5e12f24b8c43510d50e361c689c6883725c420d89e69363041451049af9072041441649ad982630241a38c0e9357175c7ce45b18bee187a13bc2770b6125be7ef8c868efb2f5c5f0834317b516c613e896e8b5b16c42d684bc875b0eb43be49a980ca115a4d3c23d1a35269629e8e568227005c08949a3847e3002491c9231381106e13e8852809f013c20d461d80f2028a21fc029087d183e307861d0ad126566f3866c85d313d41744991833a032c0be887b1011026e00a809a898b03644ac443f898a10fa4c6c9eb0f89262e25781be930f065c061498584aa3caa4c1c9dd1389260647581be85d71364175497f82da05ec06149738c16185c2b646578a3a195a4b5c13702f904be123812e92d313342688ca292cf169c20f44ad804e12b2179c2f3086d259637c843692c714746f849358432083c49a495f9ade35a42f28d6c92bb336c0e18cb092b3162411949518bae115a447c5130ff624b416381fc8eaf0b1431c892c8e731ce4121823918ad1ce6634823d1a2d155e39c86410a09106e20d8e98851f0fec2ab427784ee0a3c4c0443d9b0210f467c833b19dd042608480e6817f223c05f45db8662176c3ab838091730a8c3a9436d8c3e22e41b6494f809a01240be494d806215c24a5c07b02f9252668681db174523ce1038fd48937126c47948b9893622e2446c49b11190a8624d82a08fef126c3fb494789362dba3e8c49b0fa11fe624d87f88b0f126c2c347dd89361f72404c49b101124c624d8b86925b126c5f4458989361622071c49b01c5010e24d804291d7126c72745dd893617722b8c49b0ae1035e24d80d68c3f126c30f417d893605f230dc26b03ae)) (q (ReplayFast.packedGroup 6 0xd561aa8d9306ae306a2e9cd8f0b8f08fc69145b581de03b43f942a59d9e39da12bc257054a05f222ac5d708a9098e16480dd04c5082e2578e6c81c31a742da88230416215206ec0dd01c116d610c85d28087010c18f41819d5e0e8a021c04310c105b6144880a8087010c09485b5030205b403680b90b8e3a24305860d1db60e8c23183808b8f0604021816d025230ec1d185c71d5e001472884630b5e3b6a2dac0430252151e7e78296867f1df44b7834b06ba31d2170c4c715e1010e75d833f0e12010c480814f05c1010e2a3833f0e1224040c0806d017600c4035816d0a2a09fc5758beb19be010c0a38cdd0bb60d7c6704547867e1c24480818100da02ec018806b05320b14283c14500850e8662284bb0dc50496164887b093205f40928488867f0c7c19f887d02da1454384833f0a0e373c1d0450782da060428a833f0e12141c2da85da8a0f222c283433f867e0a5c1c3433f8a8e0cfc2078e1d025d0cfe0c0816d0a2a0cfc2dac1bd0d223f3a19fc5db067d0e8614b83a10a0e170c2da88110d5309bc41a45b5850a09c447d4561858a0b64157896a841f083c5f688e719d5083e107835906b62fea107cd0906ba2fda0dec20f0ac106060c081bc85bb05b428a41bd85ba05b42e3806d05963e5c0de42dd84fe0b7414c8cda89bb075448942e1858a24040ca85b485bb0b740c0c1810a8201b216ec16d03020b740948ed10b8d0b76036897f1f2e267c0c0849d03260b7413f870912020e844458386837b04a428a82e1008a06f21d0cc41047a33221c3c387074106066f3818085bb0b740b6806d12fe267c7cb8299032e12746e084dd0641148e291841085bb01b414c82c51f2e267c0cb849d02da0b72333c2af1be916d60a2888c8a8302644c3438784860914626437b8c660c8e26383b8838b07c415d41818a8207140c081291e320b820e2c06d030204a40b6854106f63e5c33688710d3e1c1c61d842304320a5c30581c51d123eda170c4b51f9e0a5c1914181830216d435485b500da06043a7837b1e323e5c0b683871876108c14b860b05c23a2413d45b58f4a0602072c0d901c915060368f9712fe011445781bd9b463f3c3058611037906060b68515087a01b47cb899f12fe05b42a085b50302065c24e866683030a640c0869e8ccf05b434f82dd0da916d63b58fcf1df11506719837d053213bc66d8cdf0a8216d433346a99e32151c34f829703010cfe62582471a1904be09788ba867b1aa419e833f17f50cf61ab833d17e11aa65f98cf5069634021c5cbeb06ae338219fc33f19f10e1e28888870daa1aa41c5838709f62942354cbf9067e33da352c47111991a461b38b091c0d172e0b58380841f083c7458bfa841f0d0c348410b8216083c10c85ca8d230d2c5f645a9941e242c10c89bc821716a445e407588461074085807485bb0b744fb468f8c76387a337c905042623da1c5c38b11d919863858cdf0b7a338a32fc4b9079915262a482088bb7241c4fd85b589f627e22d4c5cb041622b2107c5cb041e22a22d3c0111ca5151e3a78fce8a0f312c11e8cd2828311ec0a044698a8e176a1e5c44307ea12c419c801709660f2a21fc19d11d5001e2618006878f0b2c3fc418588e206121d0cc41048e338a1c6c7ad071a272a1a7c78f12350cee23485b511b90b861e38cda84cb09941a7865e84cb358c19d8d6c82e70b84352416d80f601b2089c5630aca05ca086c87b04c901ee089807b021a05b4060407b821a044c0b6807b02263e5c086897304d219844e7826483f70a8c0fe410d80f6044c0fd83a10eb2150c40689730e0610fc086876b03e2141a2cec59d17f637e45f9459d8b3a339c1ae8d008b3b0d5c1a88cee8a0f07ec1d08e7b0a861c0c27e82ba821b13ac1338775021a0c7221fc25504ae16a214dc29b19b50d4e0e98bb485c30b841a683531aad07ee089843f03f6237a21fc07b02260b2412c825504ae0a647338639032e0abc421843f0ac6187c5b9892711ad10fe08982551cce01ec14c8639032e0abc12b81590ad1106e3a08d50879307546b543c799b20cfc5f543c582ca2182161cded10c105b61d0887680f7044c0b682c9058615ac776880d078a077c0308063017602e44f2807b02fa095c43b43c58586044c0b68291078a37240f543c58586203443b81128587044c0b682c90a12142c0f280c10d520e842b2887704b21624283861e845b11641e4895083f720047e7416d82da018c030811313e621846fb87751256203411688a482db03041d08e9302da07b477682c282db03041d0811312ba3f3a0a9c2b30ea60f12091c28110d1044e0fd80c10226054c0918e93078e158c0b686370ba2187c285841b087e377c006898103ea205221fc1130b3a20ac337441b8226054c0fd81e6878f18dc2b48eed03da0afe7568da283f7054c03081230c6e044c2ce882b03f607042a98e690ad20afc1888fad19c2329466f8cd717d613841ae843e85c335b46a883591ad10a6e670834f19ad048e17080c107420a6c6f381530226079c400856507063a4c0b68e3b0d52142c430831f1b46233c3fb861103ea07e44c0800d1262377c244809113ee048c41d42e1853607ee0a9850b0a120b847038861063e255c29d81fb097a1b847c442e180c60184285850905c21d641d08e5700fe0c744b9853b078e118214dceed02a6) (ReplayFast.packedGroup 6 0xac4443415982b20bc414a81b103c2060403d848f03f60f120c0c0c100f606020d8c0c102b209a403782b5052a38ec7498193093a38140f5825d03621e12134ce931c76056413489311c0a024c079426983d6056403d82f104d20adc159829511e60fc412e888b03fa16c425883010d4302444e6426980f61dc40f58e930d420a5415d825d05560afc30f41598fa20adc3e882b302b2030474981e100f61e0c1d18eaf00f60204247829503fa004c00b8af902ca09a4784861709151f460ac807b0fa2065c70d80bd091e210a3e8c15900f61f4470284e50562024c443c48f03f91f460ac807b1d26078415d82a3052a3b9c28684d70f230c7c4c48860872301ec433839110c905660ac80c08f0b012c2118fbc82b30564148819703d638ec70d80bd129e11b416d8980835f1564110415983d60a5412e888702b209ac3e881eb036206bc1f8808f070601ec445888d063a3a8403d8fc10f221e14534488d80f6122c1d1488b9bea118c159868e910f07ac14a83f1110e1f420acce931c7607ac03d81931c0a0ae427282b1012611b40ac8fc5096e202412e87710c3d221e03d8fa490f3148c23141a789c2069a439c1930bd51fc615187f090ab16444a9485383862e5a424c9871087024c226481782e23ecc40b483b899a38ac3bc483592c207ba417c4d910a1048674a8120905b12bc49046998d32187a411cbc9047e2eaa27dc91109f628823bec77d1b9517ae03d85eb0181130e2618b128bd729c405e44fb89f6287a230c9091226227c2f58906877f005c1df8460904306a475747d19b9204ba3d7cc31048e2f72163c2c712b10f661f683d91a0d1b6e67383e9188d0f2636d835383a20d4a0ecc1d903a20f220ecccff03b2336a238cec508e229223cccbc9186202b4681461d887e06fa073c89b01cd11c676288f108e229ca309cd0507ba342a27ac2050c39075e27a81d703b22f1207ac60901e908b62eb822c8a430aac3cc44f18a4213c2164c5f50fa103d630989ec81e703d4079801884e70b24739421584e6263c10a8f38822f045c08d8b8a872706a43ba423784ee063c1c982368837106c3d78d6e8c33182c30c44758bba275c1c98f3a827b11d409e45c38b8639aa40cc61b1cba15322e1c5bf0b8636c23f8c0dd045d04d609a82ba8857231c461842b0fe120566d685bd1b512046015802717b9203e1618294835706ac449480d90020df43fc47e7912606fa3f1c0db12cd1f860f280428a0f052c28347df82b20e023e7c0111e811ea63a08cec858f0b1c11747a18f420eb410a88868f4f077c021477185b618ea18cc1e11cb902763e7809d01420c62323cf471d5d128e2518e9f0c8d15462a887710fc11e86410895b127620923c5c8b308211e1622e87b88f071b046fa4773922e1f7c488434782f60d1c21a8a008ee31e2c3f38f3f0f5115463b884350ee50ab605682ac872b15446e1839507221f023b9c7e30f4204143d347718ee21e0c3b981050f091ff64b38fbc87b733a467883db19d51fce75782ff074d1eae3fe87f30f8608643d5478f88c60012334cf490531173e07a878e86430c8433484350b9d1ff63c688ff043a244a3fcc52b1bda3caa22ec45d08e223123fbc25d05291fce10d821713851fbe3a08bec87e306a40f5434d869a37f467e434d87e22fb41a68bf28d3b3d6467f81db173d102e6e88e1d081511de23b861e8aa3371c4fc407d80fa1a72210c6190841053669a83451809051e0a6814702f911e60078f1288ef10fc2a8447588ea11e423b891e88eb229c23a88a08677182c3f7413d867604f23f7c6110c2e14f230cc6110c2e186429e428992660a2440c45178a2e15aa3d9c5d708b1145e28b83a48f5f35441ee8d668f27338466b891d17d51c3e03c894a8df7174470542118f6e26e410889368d3b0dac0be412393060a0c091427d8ad61bec1934241848222c43f7827d117d177634e85dd10a51a76144828113cd0a16142869d06b60d746ba469d98260d6460745dd85062242143c5dd050e0d6438745dd9aae35d41a08d628a6337d42ee8e56876b383c4d2435586aa1a721a7c3b5069d0e360f380ca868f1fc44b88f3f1071032e0658882850f354c1a38d4e850b355c6a9835f180d09be3c0888e82c3344411f8d58819709bc318807b10e6067473084ed0196135418f84b510c2043c2288545077e07c411a8df71bae14c43058287071a3f040b08e59050a0b4c41c882d0d561a5c779438d90c237dc15b8e59050a26bc4b84385870a0e323c7c0f3112514c661d85308e27005c44943b58f1e0ed43c9426584ca355c3898d508f5b0d2c6af477d848a14ca3acc9dd148d17ae48b85eb121d1d3e21f89ee8e7f01ec28a470b809e0e02384c5f909191c1e03d83a48dc72dec0ed8c108dc31f942a6409f86fe027c71c46db973e075c66d41319c7a04c466d46d589ae3972354c9070f1a0e4c488469d901623e413e89148d231ae42de89648a6314c421144f59ad6076c5da44c59afa091c11f8c7112ea346a143cbbb047e091c5d284c517090a1672c80551ecd05b60b68285050e21a2228cded1bae107420f84f50a61043e22881b70ed606e408787fc82db05b448a426f90c212d4142826f050e20d42edcdf7117237b21c4c0dd04690d5614282870d5109d639f827506a90e161c48393070a1eba1c4c3890f65))))) (q (q (q (ReplayFast.packedGroup 6 0x3222042c0a5010909361ab8ca28387075462640c78382010a039c0431946078c78c8c7b189a30f4414867d0d7600bc03980c7192501ce0398f1918f501ce03980c505ba07040f181e5189a30f463988290cea1a040e18c85034a0bb40ff824b0429070e16e8c4d03c630f441486750d7e0e7c7428c8906c22f8c1958ca280e7031403981e300d901ce2b28563189a328c78c8c7b0afa321461e8073189a070c55186750c7e2454213874080e7154c56f81c103ca14242858c73154601cc33a8c890d020bb4126805d0b12395a2becca3189a154c094839f03c632240398c3c8adf03241928c888ab708e402e454b990a12b6275850c893b127423d846f118d12763528a2289330c442b744318b5626aa210ce2703f90e7604e8ed087372dec0e98bea870b152c3a08bb30e9a32ba1a8c15905310d3e5dd823f174905e621081790a7905d606c81751d790cee2188d6d0f5a302a191c0eb11450c663058259058d0c3640e8408851b0cec20e420394aa0e14146834e829b11b4276854c8167074c70940878a2a39841c6405d80ba009c602405d80ba32b40598d4909c207240438d3d19aa0c8c54140b380ba32b41868bb10076071c0438d3d029a34ac26982031cfe02cc66a430d893a0174656820319021af433f882919a9080e04382031a7905367888cd5010e34f402e8cad03860534695844b04070d44602414d9e3201746568bb10076021c69e80b30386352c2668e12810f335402e8cad0386352c04386750ef23012043c14d1a6a021c02e8cad03861a040d28f231a5d05366028d4b099a017465681c3004e1de433a867d0cf21afc32987250649021e6a584cd00ba32b40e18c05004a1de433e86790ca61c940438d350cae12b2043cd4b00ba32b40e18c050ef219d431f8f231bce34bc1b0830c80e713342be882880bb05346a48cd500ba15646a5405d9a9601cc0a68d49010e34bc29b8bb1006601740528b1a810f017466a8087176202b4602408780e6014402e80a51e6501ce66a814d1a920754695891d1809017666a814d1a920754263805d1762352c2ac80731a562a8c33b864114fe34bc18c812880e705346a48cd51a9601745d88045033a2c6458a803300d6077c68e8c050ab207542638027065e009424c839b0cfa19e42e085b90a32146c329868b0c0e021c0d7868700e6080a18cc05d1762077c0a68d4919aa352c2ac804503aa13dc18e8df71e5607fc11086890cee0cbc602405d962e014c18c814d03de05646a48cd515c619dc320867d0c96075402e8d4b0ab23d9c2824319829a352466a86731a5e2b8c33c868b03aa1dac0ff81af1a9505363098bb1180a33540e9839d0d1a053469584d7015a378c180800d18c2090c68e81e1063238e42a981ff04410e7666a8c050c262ec405681d30c960e743518d2e873b1b9466a8c050c262ec4056880106c2193469e8d4b004a156c1ce464d829a34ac66a8c050c262ec40648d3506f2352a0a6ccd5180a184c5d880ad03a6134c551867d0c96194c35d814d0c9a34f43518d2f071f01441c746a3807a209a0a6cc051a6a0534256461383c6010a251c415007a384c25180588a6f131c0ed811915c5143e26381191d95127678c8d2a89331de41cd8677094e28e2144c7750ed6050a0f4c99103d10a061448283050220921edcc67047a345217cc6d705f10f661ed83d90c25123e0f480428917009c7928de488db0704021861a88c305dc385437f9c3a177c76142d59d5e1faa14dcf9302c909de4298d9e84db1c1c1d1426583c63aba100c19d040108b60d88297056a065c16280f70ae22c1c06d809713d214420d8c265056a0b140188e3b032e3a4c24e80bd1c36003c03d82b7089a11b414b82db055e37d47ea84b7096212ec28781b10c3e17b42d9822d08c1099616280311c36003c0ac82b705be11320c1c21303061abc16a424189a2134c6ac41f780f60c820c7c1f7057506162258cd6818b031402181e300f606141d18eaf017602e478c808100c2018c0f2818f04ca0da403f84631c1e006424c8735048109961b080a50916023c136418f8086078c03d818507463abc06283611e32079405284eb073e14346e584d504ca063c136cce119ae2fac66c802f0fa5099605d80b90086018c13b40c58086078c03d818507463abc05d80b91e32018403181e504ca09b427580c50a1a13544158277858a0adc15a85710f2109b6757848b0c1a023c74481bd1e750996333807f08c6383c00c882b10f61262120c6671115061678c804303ca070403d818504820c846a88de704ca0c1a120c1851e3201ec247804303c607940e08eaf05361ca4424818f80f629a20c2c04303c6079427c86a31d5e026473d878506fe185c29b860d011e3a240c28f9704cd061603d818f04ee09b40c282408f0b1a8c02181e31d5e01ec24781e5018a212441546a39e3201ec247804303c6018c0f286a31092265479d46a383e60bfc30b860d1132246234cccd719ba338c1f6844a8537335c14d83068b6301ec3c6438f89d60e3a212c5650a29108e30f82590541028e2c3853d0799010602080a2808f011c76043f18626108a1e2c81b0fb21dda134c005070205c40b58177084a26ea0d8c25d0d310606757854f136505660d88e3b1d2605640cb817d0126386c03d848f089905660d881591c0a024c0c986a300f6) (q (ReplayFast.packedGroup 6 0x2daa281c3171e022cda23fc317166e01dc0e3849709261254248847f097e135c5b885bd03b610dc37986f90d7e1c6c17184a70a0511fe24a84910b7e2d9c3638add022a10e437b86ff08fe20f45b546c787fa21422dfc83106022b7218bc1c7099e00a41f386cd0d8e2dc45aa85bf168e0c5c3b08b668b7f071c3668b7107ce12542488c5f0d661ae431f86f90e1e10dc54b85bf0fc22c8a18bc497092613ac1b3831714060eec4ff46d986be20fa366c3e7053b1254248829c88ff124c248834908fd1b2e19788328d8f0d1419486cb10051a461ea8b2e83a307446f2438f9bfe216214ec69118bd071e5bb86d90d8e2cec55e835d038e2d2c14e870e838f2af43638b3b0db213343a2891d0d9a071c0ed8b5715ce0e3c5ba470f892e1254420470b86861b9a383c1d303351b1e55e86d9092e12543838b4b007a1b1c36c879d15fd1c1e36c874501922d5c1bc8afe8db32a6c55e86d916761b961ae89cc8db32af43a28f1916ea1b645ab80c916962bfc31e832e8db32af41a589cc8d8f1b1c1854269943209a236bcbb9176a0d5c5bd424d8f2609346e582850dae301c3a0877f07ce0fa46068c150ca22f5236bc85d015a1b64269891d1fba356a126c24d0dae02b418386d99aae353426680688daf0c1c5d940b5831a02d235ec4d703dd1abe0028536845308a409746a5862215b2351c88101d62372346c07b0d19164e2c98a5c8d1b03140ac851488c31184001823d00b9118611f88d88863118460a42c5858a10c2344c2c51ec10d4616283508a0f0b142834687858a1c3a146c2c505190566162815881470b140514423858a108a12bc2c504ad0606162818084d30b141344673858a1fc2337c2c5106911de1628476828f0b140a3407d858a01f232cc2c50e9d0e2616283888caf0b144f040dd858a0372326c2c50e7513c616284f08c970b14493453d858a14f2164c2c50591192616289b08c6b0b144e3462f858a26ea1b6c2c506d918b6162894c85430b14150461f858a251a2c3c2c50b0d185616287dc8c0f0b1440445fb858a24b22c4c2c50b11038e16280e28bb30b144424571858a15c206bc2c501ad1706162861e82fb0b140be45b9858a18dc2ea892c815702ac1dd86d88b6b091400145b1858a1c3c0fe451f801e147a2d3c9350cdd0ee61dc84fe864318442ec41c983920c8204bc2c5012e381473a8063024e0a5449381f310f50bfe16285450c6e15842e885fb0a161f742d3826c84c7025c0d4826303e60bfc29d87428b5f10d432c45a7814206b22d2c1a903e622622c2c54b057504fe0d5813e8afb135c730456f827203ac2da886e8ac33bb42a5c2c50c6e27d42b44549858a24b421f81ec8a6f37d43ef40678382019c10d879689eb070402185ec813f150c768809e89832bbc33a44a3818a0302233c02109450dee01a8b0681df03bc3f442cb8042071c1bd42c585960b140ad8f051e1a2baa230c247047e2f544ba8bfe888336cc5e48db11b32156429b443d86220c9a218c5650ac6271a213c5b10f290f2e6d08db3069630c204dc09b00d50e862c085a4860b0f2c1fa8305001e00441d040fb81b200d407d4415880601ba059c4cd01650efe00883be84270b3410943198c2e0c621f8c61708c10f162d783f08093012427a40f58c2a03d21cfc2ef08790496008812486c30ad42b042f583822062176c4b9086109361838c0682b7084c0ad884700f63d347dc421382b601ec1098fb5086a3ee2109c81b0426219a0adcfc1049a1d6a080c15b0201093671f8435078908465e987be81fb00d41fe80fc841b169c16341c980f61e8a0e1c0970a91046604b81ac81e321943bb839710cd02be057862d0c5e2702057ca210c6a2712039c4c709a6362a033c7c3128208344894003800631ec65184cb00ce31340398ca117c60d7417a86bd0cfe0cba039c07317223134651800318f6074c48e8be280cf000c0178c7a80b336ac232400380ce01cc5c880af09ae000c02c803d0a9502be03380731722135c00181c1038e397461e405980ce01cc5c88be3015e2de402c86490cee1de465140af8006029405783ab1925019e0338be281a300cc741406780ce324c650800319460d5c2204067804e32842638ca300ce1de433a867d0cf219dc35f86530e4a19042b78c85194632842638a7f0ab23132033c067018e2e42059c34b00ee1de44b1851d0696122c233883a80cf31345f18ca1194603c4642806706ae0d2c1768c9280cf03c46428559098202b400e80530006034464480c901821f2a001c003172231345f18ca300ce31ec0e9891c80cf31345f18003172225a40568067190a01a601e80b280cf31346518be300062e441bc8c890aa6074c056879d0cf21a2c11081ff04460b3403d80c919260d5c10840399bda1f9a001c0731942000c0228c3d0aa6072426383750e3e19fc6f28be28007000c642839f006601ec0334003989a01a40398ca10072046463d8ca30ad603241368c8906c2161439087270d7e19fc0018acc82330c1c034c0730386328201cc03918f6109c5f1403980e63284263807b0aa63c046518be3049a0d2c1af8c931912327406483cb190a325c20a803900d2070408c8778807301cc65084df098e00e402282c1187a18fc0e4871706e9109e1ae8ca2873f31ec0398ca10aa6313401784c703aa046456642ed8192) (ReplayFast.packedGroup 6 0x12542488865005e00a450a402f8012006c1a2808901d62b3a014c03d0112007c00d82ef0052110c1988367168e2b740cf828d01ea13545b8402d805e1244069802d13ed034e248886d090a10cc044801b05de0024248834506ba2d5456e844306ee2832044c147007b212c016c01b00120d741ad8b6a803f002400d86e50ec9006e24a8491142a006c01e8ac70012007c0168b3102760224460402d803e006c01e8ac70926125424888c7143600b41e783bb165e215c37586f501d610e2016c7090051007e00d803d158e00242498491003e286c4fb8485141a0f5c59784430a062cda00fc03d005a002424b84911662007c502836716560d244fb408986be2cda00fc03d1652006c5e080090052007c24b849302c617f42488a1b140a0e64095868902a221943e0819513821cbc04484d5166e2cd431e877881130f14232403d805a006c01484970926125424884d9011200f422d80d31436281450a83990256119444b81510626172a069c0c90112116c5e0802909b2124c24a849105fa286c4678a14807b006c014813315ae00a426c8f0115220a3c01e4089801200a426c8f010926125409982fd1bbe0a3c1e78011005e022453e8ad715aa034c56285810e6608cc2ef8ded1425034e24b849301a615e417386ed15961b3c0648acf06920ca2044c13b152200f64188b62805f1244463402d80360024248881f109e00b401787ed0276231a016c84f001200a42498491005a1fb401e880510621d4418282eb0ec61d94243834b147500f64868028805b213c00483e5005a201478c87ff007a19d4365403d80521ba442b83030ea100b642783e50052124408a88310ea20fec440401b805200b4004803d0036125c2488a04803700a4202801b0dde0d9c5958b37004e180c24b815d02ae17f426685030dce2a9c4f886d30caa089478e403d80521bbc0048b31166e0d7c4e6401b8052006c3778b28805b1bbc40f401b803600b404486c90cfe00f459b40898b7e1c3c5728613150900f600d803d150a1f8458e84cd03a22bb201ec01b0f3a2bb2016c01b166a2164364867f0dbe2cd200dc6ef00510026014802d153e00243778aaa801305540448aad038e006c559803d05de00b454f87670052125c249849515261acc35f86e90af20ec41d98aa5095600244ec840b05c6177c6f68aaf06ce292a0aac089155a071c55a803d02a9071e0168a9f028f138c014401b805200b454f83ff007a124c2488f0300de006c09c84d305ee1acc35c86bf0e020a7455a84810bc6168201ec089155a00b454f87670052125c24883cf07c20f4c55a8ab3045615fc20c887f155e01bc55d803d028d02260168a9f0052022436186cf05ca0f841e98ab5038e2aca172c0890c7e1acc5494089805a2a7c2df870f10b22a8453c808915710a760168a9f0052071e2bf887f155e1c2c55d403d86860dbc515402d838e2aac01e83cf005a2ad414e86b30dd2215c5598abb06b20c5a14ec1c7155600f41e78a92805b071c555802d007a0f3c01483f71566215c32186b91576132c17b41c7807a00a41fd84d915663c044188a7882ab1d9c24b89f113fe0d041b38aae807b055455a83e500790556014815502662aaa0aac3e9007903d61c78a10807b1244506402f826600a6014802f05e62a7a017c029157600bc0e3803d156615d407a83cf080620dc55a86e90bca1cdc2618f29157103d60aa802e807b2274017c0291556071c01e8029156a0fb401781c7099e00a455d8ab506b20be441f403d8052071c555871d005200f455983f90e9100f60178029038e0f7441b8643048a1ae4554877b053a29e43f08ab8805300f40e3876500521d4411f88b90ed100a6014881f01ea1fb41728403048e213a172c0f50fda091c3a4884e81eb0d7c23e4029805219c201ec03d0dca0b9407a81c7113a0bcc11f88b915890bce12381c685cb03d418a830b007a071c1728b4f106e1bb437f86d916a221141238ace85cb03d4185803d038e125424880c9065621b4172826d06660bec51b835f06322d040e3840d1e520bca18cc49509221214241831885f709b423482e5051a0bec4b342e5892a30ac74d82e516ca11fc54742f385e62da2195c6c50c861c0441b86d916c6091c4228ad48633299c472852d0106298c03d87d681eb071c01e830b062a2cac4e680f5165e0d7c0538b3081eb20dc12386f10dd62b1c33f86f5047e09143bc8b05163a070406c80f506320cac2de8b35084a14542b185c0865712542488436862b0c2c0e3831500790c5e2498495092228dc1dd8a3a862b125c19586d10df2132424a8491154e164421b430b838e0f3c185831707ce0c540aa8b30862f0f3c01e81c7062e0f9c223884509822cac43f84bb08f23112260c49709921ad2223c3cf07ce0fac24b8ac718560c1474d8447159e1c8c2608ae2862f0c5c1f386908ce30d7438c4317879e21141f583168b7f125c24a879e8a070d2c1ae8b2a88ff3c2c59f431785ca2b52185c3e3038d00f618b8b37038e16fc23f8b47007a2a5c1798b7109ae140a179c495092216f41798858807b0c5c59b85bf08fe2d1c0e38497092a124401e830b0d8a1be421b84390b7a04545b88f2915b916fe0e383eb07c62b744228b6a88ff0c5c59b80c916aa071c23f8a970a06135c5b886710cea1afc3748329106e0d245b38e9b07ea))) (q (ReplayFast.packedGroup 6 0xd4021807b1bce021c098833b0f6d021e021807b027613bc101811707920502009c08700261c4a043c0431dc20eb413f81308093010400a86390aca273413f8728802b01042a28087002a00c404d401580f600540508049071900560438015008203e42be804101a6218418f89cd08a20fe414240d386aa37dc4304087802a021c0f8804110c21f241aa8460810f010416e84d50082021a00ac0410a8a034c0ca82c7002a1f941c641958082151403d820c81a7010416e838d00821514730857d09aa07c43e480d30c3d05063f4876d10260504403417983aa131c1dc4171800a09b20b5c3f51d350326064887d00150326123816280573f3c0f981be801735f400589eb1399002e0b1800b1afa05ac5dd8179182a35ec263802b0ef219d433e86790d7e194c3928171064a03220bcc1c10f4a13d20b8cd7b09be00ac02181c10a1e0b842ac866082d7002c6bd81db00a6058c08a81ef1015002e0b18c2b07ea35c46be8f191776305467189cd06f2002c064cd65019235720b1cc71099a31040b88c6302d62e140b18bd482d731c40b88c631e3205ac5ea417198e21b945ea416b98de3c0426c8003139a0d2c1ae835706be319c6318c6918da0c140648c6b000e31920b3c56b1449058e056837900d2319c63280c9139a0d5c6344155866e27320a9c66d139905464ca89cc827709ac4df8122826f01042b5413581b2217a099c04103d504ae3a384d50c6e23d207ac0f50c2e031403d8e930d1a145415f81e6823b081c04740f580f63e42072c36904d9033e4308fcf1e9e368a044c93f01121f02020c0411399028e158814f1bea1a8202cc2a30575010628585090082016409d83010b3a06f405180cf0aca3abc2988860819f01041368de70679028e02085630a86167419e851f1bc501662858509063e218407a8861063e03940f080410a1614240678de3001e016430586090aca0cf43608e570a4e118c0fd80ab02660bb202cc31f01ca033c6f18011001e07840f2856d04da3abc3c080a301ca078443081650082016414a40e5863e142c284886101ca03d630b88890a863e32072c861063e01042858509019e3c646f181e7001a03942b280f5097a07d42928273037d03d630a838681cb1d64430807b12e61ec419e870308c63a8405584010b2a08dc0988776819f010428585090b3a06f42b286491cad016609782b70589010602080e500b2078406780a70d82199c40740cf90c2078418880cf0a420b540ad82910e060adc1c18346819f0c44285850910c20c7c067815b13aa07d431140cf8c721c0c15b80cf04da12241f888ce81cb01040f082b502b60b544e840d381ca3ef2067c54b0b82175c244404180b20c4428585090082378c615813307ea003c0698e5708c6033c1e0848301ea15941da886081eb25cc38181c502a5034e0208f1903ce016461583f501a625cc4068fd081a701046f180110a160c0478c81e700b230ac1fa8133062214242b2815501a603d44df8fc110c237dc6ea846081eb04d42448dcd02ce1eca069c26d0aca0c4428585d101ea09a4430404180b20104336877d0bf20b12020c05908c60104242831e8083142428584630bae395c020831101a615941da86491f79034e27e8703057602d60f8815a80830164285850900f604ec271814f071a1df43c1807f0d820acc15582af016a14e40a9804112e502d60cc862c8147170405a82c680b3034c78c850b0602058c0f38de300220034615807b023a016430586090c6e159443080ab08c60cec23a87390c9e276a02cc0d31856378c006801102c63c640f3811d001e0c44352815504da05ac02c816f02e20aa4051812b05761bec17f83fb0ff214da051c17102de142c284813708c60ae435782c50a560c346fb83bd02f101660698c2b1bc600340b18f1903ce142c1808011023a0c440aa816b0d4a09b4284805902a2028c2e886fb05fe18bc1fd82c28147142c28482c505760c3419081f9014505ae352826d0622142c284807b02ce05ac0cc80590572118c1628381061a14ac2c38df702f306b40df411d8622142c28486391b9a1c0c15b815502ce05ac13682c500b20c3424d81ad023a0f320b1c0d318560c44285850902c607d44ea84bd0f1221820b1c0d31bc600440078c2b0a160c0478c831100f6056c31c82910e06113415b82af056a0b1c1c184f1058a0c341dd8683076e0ab42a840d381a6142c284827501221594188831f061a161c72b415d83fe056a0abcbc90bca2f1a0aac58915f1054e72b852703f61632020c36b0081051e12185b482770c7c0a9850b0faa078c0e0813b0602093209dc52b028e04ea0a9c50b0faa054c09141478bb626fc6e682af02d205ac17886dd028d054e4df8dcd055e21840b4816b05e21b742ed81478f1206b4210413b8a56200402885430bb63cac2e781f503e218642c240f58a561fe40fa817881a7142426a820f04ea024418885650c2a395a061c285139902d612c826103cd015e02b82b31e29015e05a80570b363ef202bc0570b02168c15989d902a502d66f682b30ea502a6314838480af160415982350022015a04cc43f0375022604680b480130024395403d801202a2017c5f50bde1702016c1ef0fee07aa014c0c3013207da00fcd77047e346200dc4d5095900262498491143612444fb801f04da0024016801b06ba) (q (ReplayFast.packedGroup 6 0xb240ac81aa82fb06e4018866882ab02640dc80fd0bd2013a07ec09902b502d625d81fa813306e4027800f001a0a4407e851505b60abc05a878101323f5421184f502ca144205ac1b9006a03f416c82db009e06c405a8011001e0e9c0c080a11d5e096c0aa817c838f06d42eb836081fb06e40278291016a00d4008800f055e03f42b187fb089a071c16a8fce838f0abc07e89d505b218e412e82050b820f1c0aac361089e112435040fd8c7215a43fa8fd4816b00c406081b9009e00d400780d701fa053c05a82db089a01bc706815507f2096c12e8fe4816b02d407e80d7057607f40a885f10bee06020dcc04f0bb6218207ec52702a5013e0dc81c70622013c07e8294838f013c0e38295055e0adc15a834701e216bc0bd415583ea3abc1d48154838f06c414a404f837200c401a800d03ce07bc27681bf038e386c415804e838f06e401881ef00820eac01881b903de01041ca8031037207bc0f384ed006a035c00681bf008202044ba805b028207040e3837d10fe026c20d41c7801e05520dcc00d052e00c40dc84b480d302b403441b98dc231f200ec031056a071c0dc801c838f0ad40e881c7001e003407980350e92028c06b882107510746018803509ca028a0e3c0310f5606e6272815a803b1eac01a814f01461a8436081b9006a028c0a58145003906e60188f50803b08140be882b003906ae1d3815082ff197463c83eb1b2d007e04d801e82e705cc4e6414796f621744e640d784ea273205ec0d70a7602f207ec639008215a2022c0fd008a0adc0a382910c1d051e0a3817f008a01ec1358a2109f606ac4fb417f808a0adc5114147828e0adc03d8a26828f0ad41578147037205fc03d89f8837301ec464417f80f611ec4cd80eb02fe01ec2e68e650cd61d547218a24835714b43128591037218ac2af85ff035506e62c886050c020fcc2e241ab8e5a179a0a3c865008b011415a829e808b0114157812b81f620e207ec19700530e0c01440fb886a2672022c2b700f601147c0843506ca3cfa022c86b008a3cfa03ecde70a4e01f202dc4d5010d002607d8d0300b613640048c47047a3334074c0570c9d016e02d800901d2311a02dc0090356339c36d805b0f4e13d43a0405b8012339c36d805b0d3a1d0202dc009188e2e7c08a86db19ce03ec681805b047a329c66681ab0b0213540f0812b1cb903ee004857a804706e443a82928013051c46a800919fe051c68185bd1a0203f403b802301f60ff42018cfb19fa15d452f873d0cfe1de45f940fb81f603f20a3c6ef01fb002403b80230e82339a03bc1c100861a72011c02319ce0c241f083d319fa01dc67d402380462e7c07e8cfb07a20f5467e890d1a0503f60118b9f079e093a011c00919fe076c0118d0307c60f5467e8cfb060a33d40048cff098e03f45f9833d0272122a011c3cf105d00260e38cfb00120f4c1e8802319cd00260048cfd028e336c12282391a06333426a84050741051e0048cfd028e1354202882d010d051e3f0814719ce2e7c46a875d026a329a0ddc051075d051e00480239e4e33f2004c0091e52339c0e38cfb15261acc37484d5035e3334590814719e5002668181bb0fc2340c0e38cfb1e52339c5cf877b0d721c5435b87250aea116c27c8af3069a34042f28a5f004612942db85bb0a36146400441c79156340c11f88b9199906ee1228cda80ef194467a8d010a3a0e7c641843b19021acc35f832d00ee2fca074c0e9037616520d5c1ab188d06ee11e8ccd035f015c47441ab8486336a0c3c3cf04a239541ec416f8f1e056a0b4c7c5144a08744e240c980de21340b140458722216a019c09110e100ae01980450192010c78084af113a3ccc05d80b901ae14ec01581ab0ff103562768086809f2734024c7111b961ca4791824d0736074c42e401d835e078c29a817702d205bc00e825f01ba08bc0f8866e803b012429a81af03c6234c0c3834f09da007446984610382013c6ae8069097e090423386c71ae1013e06a81c100be20043fc8d710a9e1dfc09f803502c1007629a81af03c60d3c470801d11a6061c23084d1047e1c1c33e86bb00d2344c3bd816109ae1b1c01a81bb009e16943fc41bb8a6a06bc47081e302d205bc3378207047e118406a81c1027e00d40b0891d1a35061e1a78187015a236a024c1af09da135402441af809a38e429a819f802614520a0c4b70962021a07fc0ff04c500160a085650082001426b8ddf001e004c1374141828200160cf84d7000a021c25b84b909ce1f543f9859f0d1a377c00781fb089a0c0414a81650451067e26b80870aca17ec03d87d51bbe003c3c08eaf0749001626b814709ae0014043819989ce13a4017400589ae021c346819909ae377c0078087096e0ce413680050a7d06662dc83aa832b135c0a3c4eb010d050626b8f0107dd002e0a3800a8277010c0ef8be517de3c645fc887d17fa091c2de8bd10c661c5c44e863f11a22fd2098c2570711045e2e082a70c3d034e2ef8df5102e114a04dc2450ab5021e28980498082143200acdb31862009c6d88f69159a156433c868b139a0f2c2b3835f1b5a00543cc80c1088206bc21381ff03de07ac6fa8985056210545be40159862009c6d88acd0cee19042b58db3099a36c448983750a0a330c0ef85c28027010400a86370c721594305807b00920f7c768801303e2) (ReplayFast.packedGroup 6 0x2466ef84b1095e17647e28f1f02e1006605d80b90086018c030801901c6037405e8033101e0172027c097009d023e02180b90176023c05e862d03e6028a047c04f139a00ac019804300c2018c05c80bb011e14cc19f83eb0122037c00c80e301fd037e34381f301be103c20c886081bf01ec2c988550fb5024602780330086018403180b90176024404bc1f302b5024600c80e30cae1ff2047c03310f20c7a027c033008602e405d89cd009e06f403f8463017a148c18f404f8066010c03180b90176377c259808f070e013c158862c811f010c0318ddf096612c425f84af038202e405d80a50f4e017c14a81390562025c09881fd02ca01c478f813b1bca009c297405f8056010c031829502e60aea015c0b901760ae4021862d00660184031805f03e6006407180ff0086017c15b826d1d5e2084323882b0055017e15980b901760ae4021862d0066018c03d8df50212038c3a9853b0d0e017c04880df011d024620884830122023e254808f025d017e6ef816b095e2ccc02f84a882130acc6fa80b901760ae4021862d0066018c07f8ddf1d3612c4206846b0b6209b42f885f707e20db47e840ff881e0c7a048c05f0832197a03ac67300b900ce08480330f4e01d40ae82df041621f40218063017202ec061882b1e7603fc048846b00fe2642084c07510fa1a8405c80bb02ba21f403a82b50c5a055c2d04033818a123c022829500ea05742d0887d0086018403180bb0212049c45a864b01e6044403f8032821302e405d862d018a123c022829502ba0b7c021806100c6063c0e28059003211ac071810880eb05742d083f70416010c0308063017202ec0b087a704da049415a8e890912182c304806500ea1162092c12500fe1a1c0f983f10ff23f42092c019024a06fc0e285d910c105ce0c7812d10f6192a0b0c15d0b420fdc062848f008a203a03ac8611e4601d20aec043056e02e405d82b90c5a0184031831f0b32166c0ae87a700ae0a540e181650bde17e41598df51352377c326415d863e166c2cc8043056e02e40318ddf035a17e415980c31bea218a0abc26d00860184031846306663b3400c414991921e1c10e88b681db03b47d4408789aa06040434141801a15c208ac06f0e62058a068ced102b503364d18c3081631aa403d8704813f055c5e1407980f201fc1c0404f870e255402740259802009469d401d803a3a5a035c04100d6027c3f58546813f01ac1ce8eaf1da206ec43a814080d7010414c80410c6201ec31c82d91bd201ac15783891ede08d2035c04105320a5c31c8de910ed011e020876b013d00c6018806b0a0e1b7201fc7cf1d82141c4804015802a0022005cd0f00163c6401f800b018a365c3a0830702fe127c1f085331be636dc62284bb10fd00fe00581c105b9002e61c8db903aa0cbc33c868b007e02940058db31e0e0042005cc391b720cbc33b864103aa04540238e41091e2c0c6cd80cd139a36942998349063e36dc201800a808f00fc0218c391b720cbc33a868103aa077c0228cc7008e366c0ae81a4808f00fc022804303be02e4030814902b500fe61c803f1b6615ac78380b10f8500fe61c8db9065e19f435d803f09c2137c6638d9b019a36943cd80d11b2d00fe61c8db9065e19dc32081d5022a009c17085011c82154c0ea8c39004e0b84197867d0d7619d4340863f0f4e331c01f8d9b008e03440bf8a931b2d00fe01f81a5058207fc2168a6e822b133433140e180f60384075810a81df0c8c07740e981d217e40cc80e9139a21842d585b3022a100c4ba84c502c20d74218411580ba0acc11840e9833213cc72d859b00b603a408a807b139a0e8c1b382870dde26b44d3834b07b504560cc8e5b0b3603a405289cd02e61bbc78081630dae269c0c381151f75066643085b30c16398a0c4c07b1df90176230824500b9061e0eb86e30dae0d5c0ed8d788203189c080864483030664105417d82b208b414c41558f4200220a0c5f30529005e00b87e2813f010404f40df81be0502010c0210e0d049600b8124828b38cc4244117858e098408b405d8006017411d8460828310644db805e826b11bc3af40b5808a3a22040c8c100de020204cc3ab001102062b7816280fb056c0044011844608840ff8212801f011414a400d816a007401a800f001a050400881c10a2a0a6416c844d0a8a275403e89cc8023003405a8011096a010409a808100de2be415a8099052a17cc7de4135801a0554008804101022be41e7801d006a1d044f1400d816a007401a815500620044007800d09b605140be806f079e06043f787a90b7a232c48a815903d61f1409a80830896278a0c0c1c10bda0a6414b82e9055e0b6c12d88f30b823a0410281c680fb01f4107417d9a1e33c45fe89491239051605a8031056a19a404cc0b504d6007401a800f001a03cc0a2814f0131055600e803509c6083c4e640fd805a0a6205ac0fd0062026c0f38011001e0a8c1178af9035202d207ec031013607bc0f384ed003a016c027409b8062003404d861b0a9a067c71c409b803a00d40b687928133083c15882b505723f143c08df509762a2422b8187139226844378a3103120a94167407d8b3a01f40de404f8136234a00ec09902b606e400e804f013217a200ec01d006204cc04c82990371007604c81b9006200d400e80fd038a0554757817d0a2a)))) (q (q (ReplayFast.packedGroup 6 0x43c0ad81ce805f007c00c803306a200ac71d80170b061844305800f03da152426d84bd0dfa006c1c1860703f2064c1a3402b8066005c27c838300f600ac41585dd050239f42d98183124500ae00f801900660d4439f81c1002e003c00c8049049a105c438401f802e160c00d8747003200cc00b80fd003e07bc13f401f803616841fb800f0185005e00c8873002e006c019807b003e039424484450c76170200fc033003e056c00d80330389007e00781bd1399005e01c802f0032005c70284e501263f1200bc01f002e006c019800f00f6136c07a82bb0d1e118a00bc01f005e006c019801900f613540e2802b05761e04231801703d618ec01d8e1e802f007c231803300360aec2ef84d50532006c01981c5001e01ec236803504fe244c7818285002e058c09e80e1079e061200fc03f003e12e400d859e803f118c03f803f097200bc00c801b006601ec00f811902b207f47d5868e803f118c03f803f003200cc1a884b90032006c019800f00f601341bf827b050a013c0e1814d12261a642e48031003d013e019801b038a06dc36e805c809b00bc00c8e930b5a099c0da81fa807f00bc00c8e3b097a00fc2bf845508c500fe01784bd003238ec01f8dab08c500fe00c801b006601bc02c835100b900ee1b484768073003c350402f803600cc00c88731205006e01d803f005e00cc00d86fd0529006e430804f00f600cc00d803900760ae413f80510b36186430b80e904da12a4198816e8073006c019827f057200ec01c859b00b6013400c807b05ea1a7a02dc2b9003600cc13f803900760e0c22d840502c60dcc15e8fc0807300cc1c180390192020415e845b00990146019807b00de045406485a902c60864077404f807600fc017404d801e1ed201fc03b063e166c01d831f0b32225c136401b807e00ec03d804d0036012c6d1404d803207ba025c0191d2500fe01d860b003218442a4805b03dd00ee01d8033024500ee18f82b900663f0401d800f07061ee422d84110f16003407b403b93ee00ec15c8372807700ec01982b90492003c03d803f02c60bc46e5828508b6120c19a8367143e27044638a1b02de0484187403f806600641a8403b857200cc00c8351007301bc0b180ed0d4500d60078019013600da019c019032e17aa018c5a708e6042a015c0931c32063a00bcd7319ba15646ba400f802e011400c8351001e0a3c161400f801e005e00c800503de11b425a40018042008c000801700561bbc00e85c280572274430880f1bda0abc013c2b7056a0d1a00ec4d701a9005e44e8035002e0074015831f080e2114018837b02fa06542b58009004e00cc15b8470806719a43b74031806a0074015889d063e101c422814b1d7e02fc27b8051122a06542b5800905721dc408e8117104603340568039075900ae00e802b122a1af4428402b922a00ac27b805107fa100c203801d006a20343fc831d063621a41b880311452396c1df813e8063027c08d895e80570ff401a8017922a3f3c4308017083a107c30586110c2e013409f861c804f012c6d6401d803a00c40f186ef002900763d3858f1e3200ac78c8009003a15640b3401d8f4e09146b64001804600847948001197e1bbc66185bd113a32ec1ea889d197615d46608f29197e211465e800914be15642ab4001806600ec2de84c71e5200d41658009009e00042ac805f003a2c1c09c850701e630bc0388027065e19f43298085007d017e11f8d3a8003138427f81790e2e00040138681034e092c11f81751801013e2b581eb1796244a025c23f1a6d00ee3778f29002900ce79486ef1b6200cc11f8d38806736c46d78009185a1de433d8715113a369c1ea8575006619e439286750d02036400e82a3080608bc40a824b01661d2c6ce84a7034637d2019c23f14be34e46d48403003900ae6d882451ad5008e010802b00ee3c6413b8033113a01dc04384d7038213b436a802304aa22544e740338012076478c835280570704021800903a61a745c58087048e2f22010c009005600840948bbd03a612d2010c04f00be35440f08033005613ac757804b041207c465a8061177a00ec0ff81c10012021c71780210cea1a040d0824b1b1e0d8c78d85c680c30994742405f809e091411c8d8f035e348a027c56b001215740198d8b00be00240a9804f038230640ff832f0cf21a2c11080ad177a077c360405f806600ac6c58c19013a013c0ff80091aa20e4c13c821e809f00ac0048129122607745de403381ae054c6fa82a31a4608f42e984e318ed00ae004804f0056362c2b5855d09b900ae027803300560024030806700bd0186019800902b625cc3d8804f006600243ab8043177a12d40e580cf1969017e2b9878c809f00cc004804f008212640ad404f809e00cc03e404f809e07040198d7f0056002402f8d5103ca077c2ae8d8b00e632d453f87170c7e385c20987a080bf00cc0158009055e08541358033028600ac0aa404f9b1a35fc5de8009099a01a460c40339da20542015c009018203142ae8188803300ac019804300c602e405d80c50032011405a82b5055e182c3068571139a013c26d877d0a521992027c043017202ec031857104da00cc6ef84af096601d41c48df7021a3c7c03c4019809e01fc00c404f811e010c0318ddf095e00ac03080b90176031402780910576017c0e2812d03d1) (q (ReplayFast.packedGroup 5 0x1c005800905b20adc043806d056a050400182970c6204c400b4003800e002c00482b5122e3cc400185911229005e0e983b68023001c005800900da18e415a82af00221fd470682b705b20a5c00b80a113a5005e2a281b301f20f1c0a08e61003a0974089803700ca1782008c00700160024157806d0c720ad415b87f51c1a0e0c002877302da2efc0a380ad07350026004898d000e002c25a82171f810026003800b0f82244410b89c0800f004400481691f7e001a004c009096a3bf410d8bbe8023084c0f882cd177e084c3d58011035208740b48007085a0a6c50b4011977e08740c682cd02d20a0c4bd80170022089c08282d3144e1a9c15c869b023e052200bc1f1042500464c9821d1335002e004815b008215ac005882104d9002e004815b0a8a01042b08eed0f9a15ac1c1815b12e207c4008800b02f500464d78868801720ac43089710256002c3dc843508b6117c18f80ab1439002e4b68105138900260048041087900261578019001600243e089791442266400b8010803300247518ef680172194004c0091d460abc0058869135e005615b886a80170024751897d0016371415780fb0316040c1388435144a1f1400a88cb057225c42e6813513990056075803c8017002c00481f11042005c00a8864802f0ae40bd40158f8225e44cc8a2100231a54463400b801207c4410800b01e2009a005c00b086a1f12005c009104207c44718397004d002677b8a6f086a24ba003c84710ce08743bb4001939a003c00480010042005c74d8f0109b2001c1fa800b16860d7c3d7400b801e00040108f0109b2002c1238c90800f003c0108f010962051426c84bf095e3a6c1e78f1900022044011819b0cf61c540088c91191e000c64585bd000e15d411f8c7f0b2e009470385e31cf60162008c00f048e0052004c017139a0bbc00780090086004402281df132a3abc0ad4011801e00241778011132a15040684011818a003c1778555018a123c00788011cf6031c00c800905de029406b8aa3014e19e43458741079e123400885f90ab2127a00cc00f05de19b200bc0c1001f218400c8033002e185c00d860b005618d41a8802d003e003c2d9804b083e0c7c0f3840f08123cac0a781c4805b1cfc015c01700660064016801b006600bc00c8017005603f423685a1079e007c00780a504fe144422880a8805f007c00b86170c22182c0078019032638142728e931c76024c04a8659056237d427a8039029e00dc07389b5054100ae019800f09b6005c30b86110c16006c00c807b05320bd4481853d0a21007e00d80330032007c27281c4803f00cc00c801f00560d44017827f10c2) (ReplayFast.packedGroup 4 0x674129897911fa25da00ec0170036002c31082cd0246000c0c682d70d5a196c020856b070602dc0298f528037006c00e40118f82164421480110aee08443de401d803a01ec00b82cd0246007c356870d0082000c15882b90f9a00940c8802700460eb400887c717a63b943df40278322250c49d8945125210bc7728105127224f4750892480471a9c34286ad0cb6008a012c017059a01ec091801f0d4e1a14356865b00061f0449f8023811a128402982010265007609b8383002e0b34091804100f6000c05785170c6e273424e8e15003a1f0404188c6804311744e6401f80060b44167818d0f8900760018088802f3f0403d8016803701041c1856a80330e5404c40078006003c4e6859d067a010c003807f0a76077c0078f970f061b042318e9b1bce0a8c1e180d3108a041a003c0010006001c1c589cc800f001c0914017808209f2008c7c50f8210bc3dd400b808239a2004c0410399000e001800f0012056c00580110f4e0302005ceaf001500460018009001e128c00180010246374c0c4400b83920002004c003000f065c014800080070044003800b001201b415a8003056e0abc00b80190a9a21841448e44803302c43b940178ad611b41c187728007001c001827d0011000e0088009000e002c15782d9000605dc3fd85b08007))) (q (q (ReplayFast.packedGroup 3 0x5c00d800310b6040400a401b802e0024000806d000610d448a805501d62e0400680f701b60b0a00bc001177d002e7e0800b059a00460048298801700240058003000201b448887c110ca0a2c724400b8006005c15e845b0022002400582b900361514599858b00ae23bc7de401b8c6e17042ea80208017005c00885b310e21ac40054017859a002413f401192e20b34004800304fe23f44e6400b857210aa004c017059a006c00481c5003600244b880410ad60e0c00b82cd0246000c0058a2111fa27ea005c01b0016182431080410ad60e0c00b82cd024601ec0018011031a0b5c3558697003a022c0af80f90d26) (ReplayFast.packedGroup 2 0x61c18000801b379c007800d0021003e007806a802b002402140078006001a007c3830017154c000800b052d001e0038018801b150c1934007801e001c060400b80123bf2000c001056a002a000c0090006000400a89110f822884036886500aa10b450a85b306e62e0418f800d077e03da00ac29f0016)) (q (ReplayFast.packedGroup 1 0x273400080028013002400a80ca8007000c0de400d80060cf2000c00f001a379c00480130022011c0008e4480230054006838c801f005400680091105) (ReplayFast.packedGroup 0 0xe00042b5838300160022000c9cd0002000c002800c8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22099 : (runProg 6 (evenMask 217) (s22099,get4 s22099 0) p22099).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h44 h70 h76 h82 h86 h88 h90 h100 h102 h108 h112 h118 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R (R (R u86 (R (R Z1125 u70 70) u82 82) 86) u88 88) u118 118)
  have u94 := (R (R (R u86 (R (R Z1128 u70 70) u82 82) 86) u88 88) u118 118)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u81 := (R u113 (R u85 (R u65 Z856 65) 85) 113)
  have u21 := (R u85 Z1023 85)
  have good : Claims4 f s22099 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4919 u76 76) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1150 u21 21),(R (R Z5762 u36 36) u100 100),(R Z1150 u21 21),(R Z1150 u21 21)⟩,⟨Z2179,(R Z6964 u70 70),Z2179,Z2179⟩,(R u63 Z3238 63)⟩,⟨⟨Z249,(R (R Z5038 u76 76) u112 112),Z249,Z249⟩,⟨(R u26 Z1406 26),Z5982,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2371,Z7142,Z2371,Z2371⟩,Z3498⟩,⟨⟨Z512,(R Z5259 u102 102),Z512,Z512⟩,⟨(R (R Z1761 u100 100) u102 102),Z6409,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2670 u36 36),(R (R Z7550 u88 88) u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3746⟩,⟨⟨(R u15 Z760 15),(R (R Z5623 u102 102) u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2029,(R Z6734 u88 88),Z2029,Z2029⟩,⟨(R u113 Z2947 113),Z7741,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z4962 u76 76) u112 112),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1205 u22 22),(R (R (R (R Z5784 u36 36) u100 100) u112 112) u124 124),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2238 u108 108),(R Z7000 u70 70),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3264⟩,⟨⟨(R u79 Z346 79),(R Z5064 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1471 u21 21) u30 30),(R Z6039 u70 70),(R (R Z1471 u21 21) u30 30),(R (R Z1471 u21 21) u30 30)⟩,⟨Z2478,Z7171,Z2478,Z2478⟩,Z3595⟩,⟨⟨(R u15 Z622 15),(R Z5288 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1873,(R Z6486 u118 118),Z1873,Z1873⟩,⟨(R u113 (R u85 Z2739 85) 113),Z7589,(R u113 (R u85 Z2739 85) 113),(R u113 (R u85 Z2739 85) 113)⟩,Z3810⟩,⟨⟨(R Z938 u17 17),(R Z5673 u102 102),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z2066,(R Z6803 u88 88),Z2066,Z2066⟩,⟨(R (R Z3014 u90 90) u124 124),Z7802,(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩,(R Z4834 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4998 u76 76) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1298 26),(R (R Z5811 u102 102) u112 112),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2319,(R Z7083 u88 88),Z2319,Z2319⟩,Z3320⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R (R Z5148 u36 36) u100 100) u102 102),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6117,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2542 49),(R Z7381 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3644⟩,⟨⟨(R Z695 u30 30),(R (R Z5470 u36 36) u100 100),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1929,Z6587,Z1929,Z1929⟩,⟨(R u127 Z2837 127),Z7620,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3858⟩,⟨⟨Z970,(R (R (R Z5713 u36 36) u100 100) u112 112),Z970,Z970⟩,⟨Z2115,Z6862,Z2115,Z2115⟩,Z3089,(R (R (R Z4864 u36 36) u100 100) u112 112)⟩⟩,⟨⟨⟨Z173,(R (R (R Z5015 u36 36) u76 76) u100 100),Z173,Z173⟩,⟨Z1382,(R Z5852 u124 124),Z1382,Z1382⟩,⟨Z2352,Z7106,Z2352,Z2352⟩,Z3433⟩,⟨⟨(R u65 Z449 65),(R Z5176 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6167,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),(R (R Z7510 u88 88) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3690⟩,⟨⟨(R u15 Z737 15),(R (R Z5504 u112 112) u124 124),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1977,Z6651,Z1977,Z1977⟩,⟨Z2884,Z7663,Z2884,Z2884⟩,Z3886⟩,⟨⟨Z1005,(R Z5743 u112 112),Z1005,Z1005⟩,⟨(R u44 Z2147 44),(R (R Z6899 u70 70) u118 118),(R u44 Z2147 44),(R u44 Z2147 44)⟩,Z3175,(R (R Z4899 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4926 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1180 u88 88),(R (R (R Z5766 u36 36) u100 100) u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2183 u108 108),(R Z6974 u70 70),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z272 u22 22),(R Z5046 u76 76),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u26 Z1410 26),Z5998,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R (R Z2398 u102 102) u112 112),Z7151,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3546⟩,⟨⟨(R u79 Z550 79),(R (R Z5269 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1786 u36 36),Z6418,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2680,(R (R Z7562 u88 88) u118 118),Z2680,Z2680⟩,Z3760⟩,⟨⟨(R u15 Z764 15),(R Z5643 u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2034,Z6740,Z2034,Z2034⟩,⟨(R u113 Z2956 113),Z7750,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4764 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4979 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1239 26),(R (R (R Z5788 u36 36) u100 100) u124 124),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u44 Z2248 44),(R Z7015 u70 70),(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u63 Z3268 63)⟩,⟨⟨Z356,Z5091,Z356,Z356⟩,⟨(R u94 (R u85 Z1481 85) 94),(R Z6055 u70 70),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨(R u49 Z2515 49),(R Z7317 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3615⟩,⟨⟨(R u79 Z647 79),(R (R Z5444 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1893,Z6535,Z1893,Z1893⟩,⟨Z2755,Z7594,Z2755,Z2755⟩,Z3823⟩,⟨⟨Z948,(R Z5691 u124 124),Z948,Z948⟩,⟨(R (R Z2081 u100 100) u112 112),Z6810,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u63 Z3025 63),Z7827,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4847 u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5003 u76 76) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u26 Z1311 26) u30 30),(R (R Z5816 u102 102) u124 124),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨Z2331,(R Z7091 u88 88),Z2331,Z2331⟩,Z3352⟩,⟨⟨Z406,(R (R Z5154 u36 36) u100 100),Z406,Z406⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6134,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),(R Z7489 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3651⟩,⟨⟨(R u94 Z707 94),(R (R Z5477 u102 102) u112 112),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1933,Z6598,Z1933,Z1933⟩,⟨(R u127 Z2847 127),Z7631,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3862⟩,⟨⟨(R u18 Z974 18),(R Z5718 u102 102),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2133,Z6868,Z2133,Z2133⟩,(R u63 Z3126 63),(R (R Z4872 u102 102) u112 112)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1393,(R Z5860 u124 124),Z1393,Z1393⟩,⟨Z2359,Z7111,Z2359,Z2359⟩,Z3454⟩,⟨⟨Z459,(R Z5185 u124 124),Z459,Z459⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6350 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),(R Z7525 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3697⟩,⟨⟨(R u79 Z743 79),(R Z5589 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2006,Z6691,Z2006,Z2006⟩,⟨(R (R Z2907 u88 88) u118 118),Z7669,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,(R (R (R Z4584 u36 36) u100 100) u124 124)⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R Z5749 u112 112),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u44 Z2151 44),(R Z6931 u70 70),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R Z3200 u30 30),(R Z4904 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4935 u76 76) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1190,(R (R (R Z5772 u36 36) u100 100) u124 124),Z1190,Z1190⟩,⟨(R Z2188 u108 108),(R Z6979 u70 70),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1425,Z6015,Z1425,Z1425⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7156 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3569⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5273 u36 36) u100 100) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1791,Z6438,Z1791,Z1791⟩,⟨(R Z2696 u100 100),Z7568,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3765⟩,⟨⟨(R u15 Z768 15),(R Z5652 u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2044,Z6747,Z2044,Z2044⟩,⟨(R u26 Z2978 26),(R Z7757 u118 118),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z4776⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4987 u76 76) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5797 u102 102),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u44 Z2255 44),(R Z7021 u70 70),(R u44 Z2255 44),(R u44 Z2255 44)⟩,(R u63 Z3272 63)⟩,⟨⟨Z369,Z5116,Z369,Z369⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z6075 u70 70),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u113 Z2526 113),Z7336,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3620⟩,⟨⟨(R u79 Z658 79),(R Z5460 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1911,Z6555,Z1911,Z1911⟩,⟨(R Z2777 u22 22),Z7608,(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3830⟩,⟨⟨Z952,(R Z5700 u124 124),Z952,Z952⟩,⟨Z2104,Z6817,Z2104,Z2104⟩,⟨(R u127 Z3062 127),Z7831,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4853⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5007 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1364,(R (R Z5833 u112 112) u124 124),Z1364,Z1364⟩,⟨Z2342,Z7097,Z2342,Z2342⟩,Z3375⟩,⟨⟨(R u1 Z424 1),(R Z5160 u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1628 u30 30),Z6142,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z7497 u88 88),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3666⟩,⟨⟨(R Z719 u70 70),(R Z5490 u112 112),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1937,Z6615,Z1937,Z1937⟩,⟨Z2855,Z7645,Z2855,Z2855⟩,Z3874⟩,⟨⟨(R u18 Z981 18),(R Z5728 u112 112),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R u44 Z2137 44),(R (R Z6887 u70 70) u88 88),(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R u127 Z3151 127),(R Z4881 u124 124)⟩⟩,⟨⟨⟨Z194,(R (R Z5023 u76 76) u102 102),Z194,Z194⟩,⟨(R u26 Z1397 26),(R (R Z5869 u112 112) u124 124),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2363,(R Z7116 u118 118),Z2363,Z2363⟩,Z3463⟩,⟨⟨Z481,(R Z5192 u124 124),Z481,Z481⟩,⟨(R Z1733 u36 36),(R Z6370 u88 88),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2633 113),(R Z7530 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3706⟩,⟨⟨(R u79 Z748 79),(R Z5604 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2015,(R Z6703 u118 118),Z2015,Z2015⟩,⟨(R (R Z2911 u88 88) u118 118),Z7677,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,(R Z4738 u76 76)⟩,⟨⟨(R u86 (R u85 Z1051 85) 86),(R (R (R Z5754 u36 36) u100 100) u102 102),(R u86 (R u85 Z1051 85) 86),(R u86 (R u85 Z1051 85) 86)⟩,⟨Z2155,(R (R Z6951 u70 70) u88 88),Z2155,Z2155⟩,(R u94 Z3213 94),(R (R (R Z4911 u36 36) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4955 u76 76),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1200,(R (R (R Z5777 u36 36) u100 100) u124 124),Z1200,Z1200⟩,⟨Z2230,(R Z6994 u70 70),Z2230,Z2230⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z335 79),(R (R Z5056 u76 76) u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),Z6025,(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7167,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3579⟩,⟨⟨(R u44 Z583 44),(R Z5277 u102 102),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1813 u100 100),Z6447,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2701 49),Z7574,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3794⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R (R Z5668 u36 36) u100 100) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z2051 u36 36),Z6776,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2997,Z7781,Z2997,Z2997⟩,Z4807⟩⟩,⟨⟨⟨Z88,(R (R (R Z4992 u36 36) u76 76) u100 100),Z88,Z88⟩,⟨(R u26 (R u18 Z1290 18) 26),(R (R Z5805 u102 102) u124 124),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨(R u44 (R Z2264 u36 36) 44),(R (R Z7036 u70 70) u118 118),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,(R u127 Z3299 127)⟩,⟨⟨Z386,Z5141,Z386,Z386⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z6091 u70 70),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2531 113),Z7374,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3637⟩,⟨⟨Z671,(R (R Z5466 u36 36) u100 100),Z671,Z671⟩,⟨(R Z1922 u102 102),Z6566,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2814 63),Z7615,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3843⟩,⟨⟨(R Z965 u81 81),(R (R (R Z5708 u36 36) u100 100) u102 102),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2109,(R Z6827 u118 118),Z2109,Z2109⟩,⟨Z3080,(R Z7852 u118 118),Z3080,Z3080⟩,(R (R Z4860 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5011 u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1371,(R Z5839 u112 112),Z1371,Z1371⟩,⟨Z2347,Z7101,Z2347,Z2347⟩,Z3395⟩,⟨⟨(R u65 Z440 65),(R Z5168 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1644 94),Z6158,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2575 113),(R Z7504 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3684⟩,⟨⟨(R u15 Z731 15),Z5496,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1941,Z6631,Z1941,Z1941⟩,⟨Z2872,Z7651,Z2872,Z2872⟩,Z3880⟩,⟨⟨(R u18 Z985 18),Z5737,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2141,(R Z6892 u70 70),Z2141,Z2141⟩,(R u127 Z3163 127),Z4891⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),(R (R Z5028 u76 76) u102 102),(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨Z1401,(R Z5955 u70 70),Z1401,Z1401⟩,⟨Z2367,(R Z7135 u118 118),Z2367,Z2367⟩,Z3491⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5237 u36 36) u100 100),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1737,(R Z6390 u88 88),Z1737,Z1737⟩,⟨Z2647,(R (R Z7544 u88 88) u118 118),Z2647,Z2647⟩,Z3729⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5613 u36 36) u100 100) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2024,(R Z6713 u70 70),Z2024,Z2024⟩,⟨(R u49 Z2932 49),(R Z7685 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z4742 u76 76) u102 102)⟩,⟨⟨(R u86 (R u85 Z1058 85) 86),(R (R (R Z5758 u36 36) u100 100) u102 102),(R u86 (R u85 Z1058 85) 86),(R u86 (R u85 Z1058 85) 86)⟩,⟨Z2169,(R (R Z6956 u70 70) u88 88),Z2169,Z2169⟩,(R u94 Z3222 94),(R Z4915 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4920 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1155 u21 21),(R (R Z5763 u36 36) u100 100),(R Z1155 u21 21),(R Z1155 u21 21)⟩,⟨Z2180,(R Z6967 u70 70),Z2180,Z2180⟩,(R u63 Z3239 63)⟩,⟨⟨Z262,(R Z5039 u76 76),Z262,Z262⟩,⟨(R u26 Z1407 26),Z5990,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2380,(R Z7143 u118 118),Z2380,Z2380⟩,Z3500⟩,⟨⟨(R u15 Z518 15),(R Z5264 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1762 u100 100),Z6410,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2671 u36 36),(R Z7551 u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3756⟩,⟨⟨(R u15 Z761 15),(R Z5628 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2030,Z6735,Z2030,Z2030⟩,⟨(R u113 Z2952 113),Z7744,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R Z4749 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4963 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1208 u22 22),(R (R (R Z5785 u36 36) u100 100) u112 112),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R Z2240 u108 108),(R Z7009 u70 70),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3265 63)⟩,⟨⟨Z349,Z5066,Z349,Z349⟩,⟨(R u94 (R u85 Z1478 85) 94),(R Z6050 u70 70),(R u94 (R u85 Z1478 85) 94),(R u94 (R u85 Z1478 85) 94)⟩,⟨(R u49 Z2509 49),(R Z7172 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3596⟩,⟨⟨(R u15 Z634 15),(R Z5307 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1874,(R Z6487 u118 118),Z1874,Z1874⟩,⟨(R u113 Z2743 113),Z7590,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3811⟩,⟨⟨(R Z939 u17 17),(R (R Z5676 u102 102) u112 112),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z6805 u88 88),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z7813 u118 118),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩,(R Z4836 u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4999 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 (R u18 Z1302 18) 26),(R (R (R Z5812 u102 102) u112 112) u124 124),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2326,(R Z7085 u88 88),Z2326,Z2326⟩,Z3324⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z5151 u36 36) u100 100),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6118,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2543 49),Z7382,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3645⟩,⟨⟨(R Z697 u30 30),(R (R (R Z5471 u36 36) u100 100) u124 124),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1930,Z6590,Z1930,Z1930⟩,⟨(R u127 Z2840 127),Z7622,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3859⟩,⟨⟨(R u18 Z971 18),(R (R Z5714 u36 36) u100 100),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z2116,Z6865,Z2116,Z2116⟩,(R u44 Z3091 44),(R (R Z4865 u36 36) u100 100)⟩⟩,⟨⟨⟨Z179,(R (R (R Z5016 u36 36) u76 76) u100 100),Z179,Z179⟩,⟨Z1388,(R Z5857 u112 112),Z1388,Z1388⟩,⟨Z2354,Z7108,Z2354,Z2354⟩,Z3434⟩,⟨⟨(R u65 Z450 65),Z5177,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6246,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2606 49),(R Z7511 u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3691⟩,⟨⟨(R u15 Z739 15),(R Z5505 u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2001,Z6659,Z2001,Z2001⟩,⟨Z2891,(R Z7665 u118 118),Z2891,Z2891⟩,(R (R Z4012 u36 36) u100 100)⟩,⟨⟨Z1006,(R Z5745 u124 124),Z1006,Z1006⟩,⟨(R u44 Z2148 44),(R Z6900 u70 70),(R u44 Z2148 44),(R u44 Z2148 44)⟩,Z3177,(R Z4900 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R (R (R Z4927 u36 36) u76 76) u100 100),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z1187,(R (R Z5768 u36 36) u100 100),Z1187,Z1187⟩,⟨(R Z2184 u108 108),(R Z6975 u70 70),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u127 Z3249 127)⟩,⟨⟨Z300,(R (R Z5047 u76 76) u112 112),Z300,Z300⟩,⟨Z1411,Z5999,Z1411,Z1411⟩,⟨(R Z2399 u102 102),Z7152,(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3547⟩,⟨⟨(R u79 Z551 79),(R (R Z5270 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1787 u36 36),Z6423,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2686,(R Z7563 u88 88),Z2686,Z2686⟩,Z3761⟩,⟨⟨(R u15 Z765 15),(R (R Z5648 u112 112) u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2038,Z6741,Z2038,Z2038⟩,⟨(R u113 Z2958 113),Z7751,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4766 u124 124)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4980 u76 76),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u26 Z1242 26),(R (R Z5792 u102 102) u112 112),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u44 Z2249 44),(R Z7018 u70 70),(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u63 Z3269 63)⟩,⟨⟨Z359,(R Z5098 u112 112),Z359,Z359⟩,⟨(R u94 (R u85 Z1482 85) 94),(R Z6063 u70 70),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨(R u49 Z2518 49),Z7322,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3616⟩,⟨⟨(R u79 Z648 79),(R Z5450 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1894,Z6539,Z1894,Z1894⟩,⟨Z2756,Z7596,Z2756,Z2756⟩,Z3826⟩,⟨⟨Z949,(R Z5694 u112 112),Z949,Z949⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z6811,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u127 Z3056 127),(R Z7828 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4849 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5004 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1341,Z5823,Z1341,Z1341⟩,⟨Z2338,(R Z7092 u88 88),Z2338,Z2338⟩,Z3357⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5155 u36 36) u100 100) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6135,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),(R Z7491 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3661⟩,⟨⟨(R u94 Z709 94),(R (R Z5479 u102 102) u124 124),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1934,Z6599,Z1934,Z1934⟩,⟨(R u127 Z2849 127),(R Z7632 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3866⟩,⟨⟨Z976,(R (R Z5721 u102 102) u112 112),Z976,Z976⟩,⟨Z2134,(R Z6881 u118 118),Z2134,Z2134⟩,(R u63 Z3127 63),(R Z4873 u102 102)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z5020 u36 36) u76 76) u100 100),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1394,(R Z5862 u124 124),Z1394,Z1394⟩,⟨Z2360,Z7112,Z2360,Z2360⟩,Z3456⟩,⟨⟨(R u26 Z471 26),Z5186,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6354 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),(R Z7527 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3699⟩,⟨⟨(R u79 Z744 79),(R Z5594 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2007,(R Z6695 u118 118),Z2007,Z2007⟩,⟨(R (R Z2908 u88 88) u118 118),Z7670,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,(R Z4733 u76 76)⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R Z5750 u124 124),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u44 Z2152 44),(R (R Z6947 u70 70) u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R Z3201 u30 30),(R Z4906 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4936 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1191,(R (R Z5774 u36 36) u100 100),Z1191,Z1191⟩,⟨Z2189,(R (R Z6980 u70 70) u118 118),Z2189,Z2189⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z328 79),(R (R Z5053 u76 76) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1442 u90 90) u124 124),Z6018,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7157,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3572⟩,⟨⟨(R Z562 u76 76),(R (R Z5274 u36 36) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1808,(R Z6442 u118 118),Z1808,Z1808⟩,⟨(R (R Z2697 u100 100) u124 124),Z7569,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z3767⟩,⟨⟨(R u79 Z786 79),(R (R Z5653 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2045,(R Z6765 u88 88),Z2045,Z2045⟩,⟨(R u26 Z2981 26),(R Z7764 u118 118),(R u26 Z2981 26),(R u26 Z2981 26)⟩,(R Z4780 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4988 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5798 u102 102) u112 112),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u44 Z2258 44),(R (R Z7032 u70 70) u118 118),(R u44 Z2258 44),(R u44 Z2258 44)⟩,(R u63 Z3273 63)⟩,⟨⟨Z372,(R Z5123 u112 112),Z372,Z372⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z6079 u70 70),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2527 113),Z7340,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3632⟩,⟨⟨(R u79 Z659 79),(R Z5462 u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1912,Z6558,Z1912,Z1912⟩,⟨(R Z2778 u22 22),Z7609,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3831⟩,⟨⟨Z960,(R (R Z5703 u112 112) u124 124),Z960,Z960⟩,⟨Z2105,Z6819,Z2105,Z2105⟩,⟨(R u127 Z3063 127),(R Z7832 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4855 u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z5008 u76 76) u112 112),Z141,Z141⟩,⟨Z1366,(R Z5834 u112 112),Z1366,Z1366⟩,⟨Z2343,Z7098,Z2343,Z2343⟩,Z3378⟩,⟨⟨(R u1 Z426 1),(R (R Z5161 u102 102) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1629 u30 30),Z6143,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z7498 u88 88),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3670⟩,⟨⟨(R u15 Z726 15),(R Z5492 u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1938,Z6619,Z1938,Z1938⟩,⟨Z2859,Z7648,Z2859,Z2859⟩,Z3875⟩,⟨⟨(R u18 Z982 18),(R Z5730 u124 124),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨(R u44 Z2138 44),(R Z6888 u70 70),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u127 Z3152 127),(R Z4885 u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z5025 u76 76) u102 102) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1398 26),(R (R Z5871 u112 112) u124 124),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2364,Z7117,Z2364,Z2364⟩,Z3467⟩,⟨⟨Z492,(R (R Z5212 u36 36) u100 100),Z492,Z492⟩,⟨(R Z1734 u36 36),(R Z6373 u88 88),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2634 113),(R Z7532 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3725⟩,⟨⟨(R u79 Z749 79),Z5605,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2016,Z6706,Z2016,Z2016⟩,⟨Z2912,Z7682,Z2912,Z2912⟩,(R Z4739 u76 76)⟩,⟨⟨(R u86 (R u85 Z1052 85) 86),(R (R (R Z5755 u36 36) u100 100) u102 102),(R u86 (R u85 Z1052 85) 86),(R u86 (R u85 Z1052 85) 86)⟩,⟨Z2156,(R (R Z6952 u70 70) u88 88),Z2156,Z2156⟩,Z3215,(R (R Z4912 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z4956 u36 36) u76 76) u100 100),Z35,Z35⟩,⟨Z1201,(R (R (R Z5779 u36 36) u100 100) u112 112),Z1201,Z1201⟩,⟨Z2235,(R Z6997 u70 70),Z2235,Z2235⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z340 79),Z5058,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1468 u21 21) u30 30),Z6027,(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7168 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3589⟩,⟨⟨(R u44 Z585 44),(R (R Z5281 u102 102) u112 112),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1814 u100 100),Z6454,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2705 49),(R Z7576 u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3797⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R Z5669 u36 36) u100 100),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R Z2052 u36 36),Z6778,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3008,(R Z7796 u118 118),Z3008,Z3008⟩,(R Z4809 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4993 u76 76) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1291 26),(R (R Z5807 u102 102) u112 112),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2295,(R Z7066 u118 118),Z2295,Z2295⟩,(R (R Z3316 u112 112) u124 124)⟩,⟨⟨Z397,(R Z5144 u112 112),Z397,Z397⟩,⟨(R u94 (R Z1549 u90 90) 94),(R (R Z6095 u70 70) u118 118),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2534 113),Z7377,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3639⟩,⟨⟨Z689,(R (R Z5467 u36 36) u100 100),Z689,Z689⟩,⟨Z1925,Z6567,Z1925,Z1925⟩,⟨(R u63 Z2815 63),(R Z7616 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3847⟩,⟨⟨(R Z966 u81 81),(R (R Z5709 u36 36) u100 100),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2110,Z6828,Z2110,Z2110⟩,(R u44 Z3083 44),(R (R Z4861 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1375,(R Z5849 u112 112),Z1375,Z1375⟩,⟨Z2348,Z7103,Z2348,Z2348⟩,Z3397⟩,⟨⟨(R u65 Z441 65),(R Z5170 u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1645 94),Z6159,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z7505 u88 88),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3686⟩,⟨⟨(R u15 Z732 15),(R Z5497 u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1942,Z6639,Z1942,Z1942⟩,⟨Z2875,(R Z7658 u118 118),Z2875,Z2875⟩,Z3881⟩,⟨⟨(R u18 Z986 18),(R Z5739 u112 112),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2142,(R Z6893 u70 70),Z2142,Z2142⟩,(R u127 Z3164 127),(R Z4892 u124 124)⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),(R (R Z5032 u76 76) u112 112),(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨Z1402,Z5958,Z1402,Z1402⟩,⟨Z2368,Z7136,Z2368,Z2368⟩,Z3493⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5245 u124 124),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1758,(R Z6391 u88 88),Z1758,Z1758⟩,⟨Z2665,(R Z7546 u88 88),Z2665,Z2665⟩,Z3735⟩,⟨⟨(R u79 Z754 79),(R (R Z5614 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2025,(R Z6719 u70 70),Z2025,Z2025⟩,⟨(R u113 Z2940 113),Z7686,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4743 u76 76)⟩,⟨⟨(R u86 (R u85 Z1059 85) 86),(R (R (R (R Z5759 u36 36) u100 100) u102 102) u124 124),(R u86 (R u85 Z1059 85) 86),(R u86 (R u85 Z1059 85) 86)⟩,⟨Z2170,(R (R (R Z6957 u70 70) u88 88) u118 118),Z2170,Z2170⟩,(R Z3224 u118 118),(R Z4916 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4922 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 Z1167 85),(R (R (R Z5764 u36 36) u100 100) u112 112),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z2181,(R Z6970 u70 70),Z2181,Z2181⟩,(R u63 Z3241 63)⟩,⟨⟨(R Z268 u22 22),(R Z5041 u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u26 Z1408 26),Z5991,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2381,Z7144,Z2381,Z2381⟩,Z3536⟩,⟨⟨(R u15 Z519 15),Z5267,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1763 u102 102),Z6411,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2672 u36 36),(R Z7553 u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3758⟩,⟨⟨(R u15 Z762 15),(R Z5634 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2032,Z6736,Z2032,Z2032⟩,⟨(R u113 Z2953 113),(R Z7746 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4964 u76 76) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1235,(R (R (R Z5786 u36 36) u100 100) u124 124),Z1235,Z1235⟩,⟨Z2241,(R Z7012 u70 70),Z2241,Z2241⟩,(R u63 Z3266 63)⟩,⟨⟨Z353,Z5070,Z353,Z353⟩,⟨(R u94 Z1479 94),(R Z6051 u70 70),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2510 49),(R Z7308 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3613⟩,⟨⟨(R u79 Z645 79),(R (R Z5433 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1879,Z6491,Z1879,Z1879⟩,⟨(R u113 (R u85 Z2744 85) 113),Z7591,(R u113 (R u85 Z2744 85) 113),(R u113 (R u85 Z2744 85) 113)⟩,Z3813⟩,⟨⟨(R Z940 u17 17),(R Z5683 u112 112),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z6806,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R Z3016 u90 90),(R Z7817 u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R Z4840 u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5000 u76 76) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 (R u18 Z1303 18) 26),(R (R Z5814 u102 102) u124 124),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2329,(R Z7086 u88 88),Z2329,Z2329⟩,Z3327⟩,⟨⟨(R Z404 u88 88),(R (R Z5152 u36 36) u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6119,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2544 49),(R Z7395 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3647⟩,⟨⟨(R u94 Z703 94),(R (R Z5472 u36 36) u100 100),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1931,(R Z6594 u118 118),Z1931,Z1931⟩,⟨(R u127 Z2841 127),Z7627,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3860⟩,⟨⟨(R u18 Z972 18),(R (R (R Z5715 u36 36) u100 100) u124 124),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2121,Z6866,Z2121,Z2121⟩,Z3093,(R (R (R Z4866 u36 36) u100 100) u124 124)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R (R (R Z5017 u36 36) u76 76) u100 100) u112 112),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1390,(R (R Z5858 u112 112) u124 124),Z1390,Z1390⟩,⟨Z2356,Z7109,Z2356,Z2356⟩,Z3451⟩,⟨⟨(R u65 Z452 65),(R Z5179 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6255,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),(R Z7523 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3694⟩,⟨⟨(R u15 Z741 15),(R Z5506 u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2002,Z6663,Z2002,Z2002⟩,⟨Z2902,Z7666,Z2902,Z2902⟩,(R (R (R Z4084 u36 36) u76 76) u100 100)⟩,⟨⟨Z1016,(R Z5747 u112 112),Z1016,Z1016⟩,⟨(R u44 Z2149 44),(R (R Z6918 u70 70) u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,Z3194,(R Z4901 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4928 u76 76) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1188,(R (R (R Z5770 u36 36) u100 100) u112 112),Z1188,Z1188⟩,⟨(R Z2185 u108 108),(R Z6976 u70 70),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z308 15),(R Z5050 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1412,Z6003,Z1412,Z1412⟩,⟨(R (R Z2400 u102 102) u112 112),Z7154,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,Z3550⟩,⟨⟨(R u79 Z555 79),(R (R Z5271 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1788 u36 36),Z6426,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z7565 u88 88),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3762⟩,⟨⟨(R u15 Z766 15),(R Z5649 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2039,Z6745,Z2039,Z2039⟩,⟨Z2961,(R Z7752 u118 118),Z2961,Z2961⟩,(R (R Z4774 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1273,(R (R Z5794 u102 102) u124 124),Z1273,Z1273⟩,⟨(R u44 Z2252 44),(R Z7019 u70 70),(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u63 Z3270 63)⟩,⟨⟨Z365,Z5099,Z365,Z365⟩,⟨(R u85 Z1490 85),(R Z6067 u70 70),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z7331,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3618⟩,⟨⟨(R u79 Z656 79),(R (R Z5454 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1896,Z6543,Z1896,Z1896⟩,⟨Z2767,Z7601,Z2767,Z2767⟩,Z3827⟩,⟨⟨Z950,(R Z5696 u124 124),Z950,Z950⟩,⟨Z2083,Z6812,Z2083,Z2083⟩,⟨(R u127 Z3057 127),Z7829,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4850 u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5005 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1343,(R Z5824 u112 112),Z1343,Z1343⟩,⟨Z2340,(R Z7094 u88 88),Z2340,Z2340⟩,Z3359⟩,⟨⟨(R u1 Z415 1),(R (R Z5156 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1606,Z6138,Z1606,Z1606⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z7494 u88 88),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3663⟩,⟨⟨Z710,(R Z5484 u112 112),Z710,Z710⟩,⟨Z1935,Z6603,Z1935,Z1935⟩,⟨(R u127 Z2850 127),Z7643,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3868⟩,⟨⟨Z977,(R Z5722 u102 102),Z977,Z977⟩,⟨Z2135,Z6882,Z2135,Z2135⟩,(R u63 Z3128 63),(R (R Z4874 u102 102) u124 124)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z5021 u76 76) u102 102),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u26 Z1395 26),(R (R Z5864 u112 112) u124 124),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2361,Z7114,Z2361,Z2361⟩,Z3458⟩,⟨⟨(R u26 Z475 26),(R (R Z5188 u112 112) u124 124),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6363 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),(R Z7528 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3701⟩,⟨⟨(R u79 Z745 79),(R (R Z5598 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2009,Z6699,Z2009,Z2009⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7671 u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,(R Z4734 u76 76)⟩,⟨⟨(R Z1021 u88 88),(R Z5752 u124 124),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2153,(R (R Z6949 u70 70) u88 88),Z2153,Z2153⟩,(R Z3203 u30 30),(R Z4908 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4953 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1192,(R (R (R Z5775 u36 36) u100 100) u112 112),Z1192,Z1192⟩,⟨(R u44 Z2191 44),(R Z6981 u70 70),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z331 79),(R (R Z5054 u76 76) u124 124),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z6022 u118 118),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7161 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3574⟩,⟨⟨(R u44 Z580 44),(R (R (R Z5275 u36 36) u100 100) u124 124),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1809,Z6445,Z1809,Z1809⟩,⟨(R (R Z2698 u100 100) u124 124),Z7570,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,Z3773⟩,⟨⟨(R u79 Z787 79),(R Z5659 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2046,Z6767,Z2046,Z2046⟩,⟨(R u26 Z2984 26),(R Z7766 u118 118),(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z4781⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4989 u76 76) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5801 u102 102),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u44 Z2261 44),(R Z7033 u70 70),(R u44 Z2261 44),(R u44 Z2261 44)⟩,(R u63 Z3274 63)⟩,⟨⟨Z377,(R Z5125 u124 124),Z377,Z377⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z6087 u70 70),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2528 113),Z7355,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3633⟩,⟨⟨(R u79 Z660 79),Z5463,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1919 u102 102),Z6559,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2779 u22 22),Z7611,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3832⟩,⟨⟨Z961,(R Z5704 u112 112),Z961,Z961⟩,⟨Z2107,Z6822,Z2107,Z2107⟩,⟨(R Z3068 u124 124),(R Z7842 u118 118),(R Z3068 u124 124),(R Z3068 u124 124)⟩,(R Z4857 u124 124)⟩⟩,⟨⟨⟨Z158,(R Z5009 u76 76),Z158,Z158⟩,⟨Z1369,(R Z5835 u124 124),Z1369,Z1369⟩,⟨Z2344,Z7099,Z2344,Z2344⟩,Z3380⟩,⟨⟨(R u65 Z434 65),(R (R Z5163 u102 102) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1630 u30 30),Z6147,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2569 113),(R Z7500 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3680⟩,⟨⟨(R u15 Z727 15),Z5493,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1939,(R Z6623 u118 118),Z1939,Z1939⟩,⟨Z2860,Z7649,Z2860,Z2860⟩,Z3878⟩,⟨⟨(R u18 Z983 18),(R Z5734 u112 112),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u44 Z2139 44),(R Z6889 u70 70),(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u127 Z3153 127),(R Z4887 u124 124)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z5026 u76 76) u102 102),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1399,Z5915,Z1399,Z1399⟩,⟨Z2365,Z7129,Z2365,Z2365⟩,Z3488⟩,⟨⟨Z503,(R Z5218 u112 112),Z503,Z503⟩,⟨(R Z1735 u36 36),(R Z6375 u88 88),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2635 113),(R Z7539 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3726⟩,⟨⟨(R u79 Z750 79),(R Z5606 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2019,Z6707,Z2019,Z2019⟩,⟨(R u49 Z2920 49),(R Z7683 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4740 u76 76)⟩,⟨⟨(R u86 (R u85 Z1053 85) 86),(R (R (R Z5756 u36 36) u100 100) u102 102),(R u86 (R u85 Z1053 85) 86),(R u86 (R u85 Z1053 85) 86)⟩,⟨Z2167,(R (R Z6953 u70 70) u88 88),Z2167,Z2167⟩,(R u94 Z3216 94),(R Z4913 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4957 u76 76) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1202,(R (R (R Z5781 u36 36) u100 100) u124 124),Z1202,Z1202⟩,⟨(R Z2236 u108 108),(R Z6998 u70 70),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z343 79),Z5062,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z6030 u70 70),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7169,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3591⟩,⟨⟨Z586,(R (R Z5283 u102 102) u124 124),Z586,Z586⟩,⟨(R Z1815 u100 100),Z6455,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2706 49),Z7577,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3799⟩,⟨⟨Z917,(R (R (R Z5670 u36 36) u100 100) u124 124),Z917,Z917⟩,⟨(R Z2053 u36 36),(R Z6794 u88 88),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z3012 u124 124),Z7800,(R Z3012 u124 124),(R Z3012 u124 124)⟩,(R Z4811 u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4994 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R Z5808 u102 102),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2300,Z7067,Z2300,Z2300⟩,Z3317⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z5145,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6099 u70 70),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z7379,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3641⟩,⟨⟨(R Z692 u30 30),(R (R Z5468 u36 36) u100 100),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1927,Z6571,Z1927,Z1927⟩,⟨(R u63 Z2826 63),Z7617,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3849⟩,⟨⟨(R Z967 u81 81),(R (R Z5710 u36 36) u100 100),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2112,Z6841,Z2112,Z2112⟩,(R u44 Z3085 44),(R (R Z4862 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R (R Z5013 u36 36) u76 76) u100 100),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1376,(R Z5850 u124 124),Z1376,Z1376⟩,⟨Z2350,Z7104,Z2350,Z2350⟩,Z3418⟩,⟨⟨(R u65 Z446 65),(R Z5174 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1657 u88 88),(R Z6163 u118 118),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2594,(R Z7508 u88 88),Z2594,Z2594⟩,Z3688⟩,⟨⟨(R u15 Z734 15),(R Z5499 u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1943,Z6643,Z1943,Z1943⟩,⟨Z2878,Z7659,Z2878,Z2878⟩,Z3882⟩,⟨⟨Z989,Z5740,Z989,Z989⟩,⟨Z2144,(R Z6894 u70 70),Z2144,Z2144⟩,(R u127 Z3165 127),(R Z4894 u112 112)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5033 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1404,Z5959,Z1404,Z1404⟩,⟨Z2369,Z7137,Z2369,Z2369⟩,Z3495⟩,⟨⟨(R Z510 u90 90),(R (R Z5248 u36 36) u100 100),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z6395 u88 88) u118 118),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2668 u36 36),(R Z7548 u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3739⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5615 u36 36) u100 100) u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2027,(R Z6730 u70 70),Z2027,Z2027⟩,⟨(R u113 Z2943 113),(R Z7687 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4745 u76 76)⟩,⟨⟨(R u85 (R Z1075 u81 81) 85),(R (R (R Z5760 u36 36) u100 100) u102 102),(R u85 (R Z1075 u81 81) 85),(R u85 (R Z1075 u81 81) 85)⟩,⟨Z2171,(R (R Z6958 u70 70) u88 88),Z2171,Z2171⟩,(R u63 Z3235 63),(R (R Z4917 u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4925 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1168 85),(R (R Z5765 u36 36) u100 100),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z2182,(R Z6972 u70 70),Z2182,Z2182⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z270 u22 22),(R Z5044 u76 76),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u26 Z1409 26),Z5994,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2384,(R Z7150 u118 118),Z2384,Z2384⟩,Z3540⟩,⟨⟨(R u15 Z524 15),(R (R (R Z5268 u36 36) u100 100) u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1765,Z6414,Z1765,Z1765⟩,⟨(R Z2673 u36 36),(R Z7556 u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3759⟩,⟨⟨(R u15 Z763 15),(R Z5639 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2033,Z6739,Z2033,Z2033⟩,⟨(R u113 Z2955 113),Z7747,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4758 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4965 u76 76),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u26 Z1236 26),(R (R Z5787 u36 36) u100 100),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u44 Z2245 44),(R (R Z7014 u70 70) u118 118),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u63 Z3267 63)⟩,⟨⟨Z354,Z5072,Z354,Z354⟩,⟨(R u94 Z1480 94),(R Z6054 u70 70),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2514 49),(R Z7313 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3614⟩,⟨⟨(R u79 Z646 79),(R Z5441 u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1892,Z6534,Z1892,Z1892⟩,⟨(R u113 (R u85 Z2745 85) 113),Z7593,(R u113 (R u85 Z2745 85) 113),(R u113 (R u85 Z2745 85) 113)⟩,Z3817⟩,⟨⟨(R Z941 u17 17),(R Z5689 u112 112),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6808,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R (R Z3017 u90 90) u124 124),Z7820,(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩,(R Z4845 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R Z5815 u102 102),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2330,(R Z7088 u88 88),Z2330,Z2330⟩,Z3351⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R (R Z5153 u36 36) u100 100) u112 112),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6131,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z7397 u118 118),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3649⟩,⟨⟨Z704,(R Z5473 u102 102),Z704,Z704⟩,⟨Z1932,(R Z6595 u118 118),Z1932,Z1932⟩,⟨(R u127 Z2846 127),Z7629,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3861⟩,⟨⟨(R u18 Z973 18),(R Z5717 u102 102),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2125,(R Z6867 u118 118),Z2125,Z2125⟩,(R u63 Z3125 63),(R (R Z4867 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z5018 u36 36) u76 76) u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1392,(R Z5859 u112 112),Z1392,Z1392⟩,⟨Z2358,Z7110,Z2358,Z2358⟩,Z3452⟩,⟨⟨Z455,(R Z5181 u124 124),Z455,Z455⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6291,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2621 113),(R Z7524 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3696⟩,⟨⟨(R u79 Z742 79),(R Z5508 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2004,(R Z6667 u118 118),Z2004,Z2004⟩,⟨(R Z2906 u118 118),Z7667,(R Z2906 u118 118),(R Z2906 u118 118)⟩,(R (R (R Z4576 u36 36) u100 100) u112 112)⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R (R Z5748 u112 112) u124 124),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u44 Z2150 44),(R Z6929 u70 70),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R Z3199 u30 30),(R Z4903 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4934 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1189,(R (R Z5771 u36 36) u100 100),Z1189,Z1189⟩,⟨(R Z2186 u108 108),(R Z6978 u70 70),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z309 15),(R (R Z5051 u76 76) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1413,Z6007,Z1413,Z1413⟩,⟨Z2401,Z7155,Z2401,Z2401⟩,Z3563⟩,⟨⟨(R u79 Z556 79),(R (R Z5272 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1789 u36 36),Z6435,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2695 u124 124),(R (R Z7566 u88 88) u118 118),(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3763⟩,⟨⟨(R u15 Z767 15),(R Z5650 u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2040,(R Z6746 u118 118),Z2040,Z2040⟩,⟨Z2965,Z7753,Z2965,Z2965⟩,(R Z4775 u102 102)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z4982 u76 76) u102 102),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5795 u102 102),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u44 Z2254 44),(R (R Z7020 u70 70) u118 118),(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R u63 Z3271 63)⟩,⟨⟨Z366,(R Z5100 u124 124),Z366,Z366⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z6071 u70 70),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u113 Z2525 113),Z7333,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3619⟩,⟨⟨(R u79 Z657 79),Z5458,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1897,Z6547,Z1897,Z1897⟩,⟨(R Z2776 u22 22),Z7604,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3829⟩,⟨⟨Z951,(R Z5698 u112 112),Z951,Z951⟩,⟨Z2096,Z6814,Z2096,Z2096⟩,⟨(R u127 Z3061 127),(R Z7830 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4851⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5006 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1363,(R Z5828 u112 112),Z1363,Z1363⟩,⟨Z2341,Z7095,Z2341,Z2341⟩,Z3372⟩,⟨⟨(R u1 Z421 1),(R Z5158 u102 102),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1627 u30 30),Z6139,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u49 Z2549 49),(R Z7495 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3665⟩,⟨⟨(R u94 Z716 94),(R Z5486 u124 124),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1936,Z6607,Z1936,Z1936⟩,⟨(R u127 Z2852 127),Z7644,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3873⟩,⟨⟨Z980,(R (R Z5723 u102 102) u124 124),Z980,Z980⟩,⟨Z2136,(R Z6883 u118 118),Z2136,Z2136⟩,(R u63 Z3140 63),(R Z4879 u112 112)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z5022 u76 76) u102 102),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u26 Z1396 26),(R Z5868 u124 124),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2362,Z7115,Z2362,Z2362⟩,Z3460⟩,⟨⟨(R u26 Z478 26),(R Z5189 u112 112),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1712,(R Z6366 u88 88),Z1712,Z1712⟩,⟨(R u113 Z2632 113),(R (R Z7529 u88 88) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3703⟩,⟨⟨(R u79 Z747 79),(R Z5599 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2010,(R Z6702 u118 118),Z2010,Z2010⟩,⟨(R Z2910 u88 88),Z7672,(R Z2910 u88 88),(R Z2910 u88 88)⟩,(R Z4736 u76 76)⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R (R (R Z5753 u36 36) u100 100) u102 102),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2154,(R (R Z6950 u70 70) u88 88),Z2154,Z2154⟩,(R u94 Z3210 94),(R Z4910 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4954 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1199,(R (R Z5776 u36 36) u100 100),Z1199,Z1199⟩,⟨Z2229,(R Z6993 u70 70),Z2229,Z2229⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z334 79),(R Z5055 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z6023 u118 118),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7162,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3575⟩,⟨⟨(R u44 Z581 44),(R (R Z5276 u36 36) u100 100),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1812 u100 100),Z6446,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2699 u100 100) u124 124),Z7571,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,Z3793⟩,⟨⟨(R u79 Z792 79),(R (R (R Z5663 u36 36) u100 100) u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2050,Z6772,Z2050,Z2050⟩,⟨Z2986,(R Z7768 u118 118),Z2986,Z2986⟩,(R (R Z4803 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R Z4991 u76 76),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R Z1287 u81 81),(R (R Z5803 u102 102) u112 112),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u44 (R Z2263 u36 36) 44),(R (R Z7034 u70 70) u118 118),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,(R u127 Z3292 127)⟩,⟨⟨Z378,(R (R Z5138 u36 36) u100 100),Z378,Z378⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z6090 u70 70),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2530 113),Z7359,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3635⟩,⟨⟨Z669,(R (R (R Z5464 u36 36) u100 100) u102 102),Z669,Z669⟩,⟨(R Z1920 u102 102),(R Z6563 u118 118),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2806,Z7614,Z2806,Z2806⟩,Z3842⟩,⟨⟨(R Z964 u81 81),(R Z5707 u124 124),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2108,Z6826,Z2108,Z2108⟩,⟨(R u44 Z3074 44),(R Z7851 u118 118),(R u44 Z3074 44),(R u44 Z3074 44)⟩,(R (R (R Z4859 u36 36) u100 100) u102 102)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5010 u76 76) u124 124),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1370,(R Z5837 u124 124),Z1370,Z1370⟩,⟨Z2345,Z7100,Z2345,Z2345⟩,Z3392⟩,⟨⟨(R u65 Z437 65),(R Z5164 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1631,Z6155,Z1631,Z1631⟩,⟨(R u113 Z2570 113),(R Z7502 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3682⟩,⟨⟨(R u15 Z730 15),(R Z5495 u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1940,Z6627,Z1940,Z1940⟩,⟨Z2871,(R Z7650 u118 118),Z2871,Z2871⟩,Z3879⟩,⟨⟨(R u18 Z984 18),(R Z5736 u124 124),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R u44 Z2140 44),(R Z6891 u70 70),(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u127 Z3162 127),(R Z4890 u112 112)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z5027 u76 76) u102 102) u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1400,(R Z5947 u118 118),Z1400,Z1400⟩,⟨Z2366,Z7130,Z2366,Z2366⟩,Z3489⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5221,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1736 u36 36),(R Z6387 u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2636 113),(R Z7543 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3727⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5608 u36 36) u100 100) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2022,(R Z6711 u118 118),Z2022,Z2022⟩,⟨(R u49 Z2926 49),Z7684,(R u49 Z2926 49),(R u49 Z2926 49)⟩,(R (R (R Z4741 u36 36) u76 76) u100 100)⟩,⟨⟨(R u86 (R u85 Z1057 85) 86),(R (R (R (R Z5757 u36 36) u100 100) u102 102) u112 112),(R u86 (R u85 Z1057 85) 86),(R u86 (R u85 Z1057 85) 86)⟩,⟨Z2168,(R (R Z6955 u70 70) u88 88),Z2168,Z2168⟩,(R u94 Z3219 94),(R Z4914 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4958 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1204 u22 22),(R (R (R Z5783 u36 36) u100 100) u112 112),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R Z2237 u108 108),(R (R Z6999 u70 70) u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z344 79),(R (R Z5063 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1470 u30 30),(R Z6031 u70 70),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u44 Z2466 44),(R Z7170 u118 118),(R u44 Z2466 44),(R u44 Z2466 44)⟩,Z3593⟩,⟨⟨(R u15 Z621 15),(R Z5284 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1871,Z6458,Z1871,Z1871⟩,⟨(R u113 Z2738 113),Z7588,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3800⟩,⟨⟨Z922,(R Z5672 u102 102),Z922,Z922⟩,⟨(R Z2055 u36 36),(R Z6799 u88 88),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z7801 u118 118),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,Z4827⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4997 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R Z5810 u102 102),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2312,(R Z7082 u88 88),Z2312,Z2312⟩,Z3318⟩,⟨⟨(R Z401 u70 70),(R Z5146 u124 124),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6115 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2541,Z7380,Z2541,Z2541⟩,Z3642⟩,⟨⟨(R Z694 u30 30),(R (R (R Z5469 u36 36) u100 100) u112 112),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1928,Z6579,Z1928,Z1928⟩,⟨(R u127 Z2834 127),Z7619,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3854⟩,⟨⟨(R Z969 u81 81),(R (R Z5711 u36 36) u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2113,Z6855,Z2113,Z2113⟩,(R u44 Z3087 44),(R (R Z4863 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R (R Z5014 u36 36) u76 76) u100 100),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1381,Z5851,Z1381,Z1381⟩,⟨Z2351,(R Z7105 u118 118),Z2351,Z2351⟩,Z3420⟩,⟨⟨(R u65 Z447 65),Z5175,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6166,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),(R Z7509 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3689⟩,⟨⟨(R u15 Z735 15),(R Z5503 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1944,(R Z6647 u118 118),Z1944,Z1944⟩,⟨Z2880,Z7660,Z2880,Z2880⟩,Z3884⟩,⟨⟨Z1004,(R Z5741 u124 124),Z1004,Z1004⟩,⟨Z2145,(R Z6897 u70 70),Z2145,Z2145⟩,(R u127 Z3166 127),(R Z4896 u124 124)⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),(R Z5035 u76 76),(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u26 Z1405 26),Z5978,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2370,Z7138,Z2370,Z2370⟩,Z3496⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5258 u36 36) u100 100),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6399 u88 88),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2669,(R Z7549 u88 88),Z2669,Z2669⟩,Z3745⟩,⟨⟨(R u15 Z759 15),(R (R Z5621 u102 102) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2028,Z6732,Z2028,Z2028⟩,⟨(R u113 Z2946 113),Z7734,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z4747 u76 76) u112 112)⟩,⟨⟨Z1129,(R (R Z5761 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2172,(R Z6959 u70 70),Z2172,Z2172⟩,(R u63 Z3237 63),(R Z4918 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22099 ok22099)
