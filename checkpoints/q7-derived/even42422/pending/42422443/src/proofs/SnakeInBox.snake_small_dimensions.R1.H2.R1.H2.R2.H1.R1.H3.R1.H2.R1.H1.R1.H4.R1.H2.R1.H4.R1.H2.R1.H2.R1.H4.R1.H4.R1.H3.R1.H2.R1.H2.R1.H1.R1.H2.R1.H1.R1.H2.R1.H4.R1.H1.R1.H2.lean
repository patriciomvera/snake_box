import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s35028 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424565) (lf 7231952437086679138354) (lf 90117)) (node (lf 4362346513) (lf 954876383787122766) (lf 4362346513) (lf 4362346513)) (node (lf 118211393151111) (lf 8855392020763685584954) (lf 118211393151111) (lf 118211393151111)) (node (lf 1974441) (lf 972858892767887372) (lf 1974441) (lf 1974441))) (node (node (lf 1138699) (lf 3260781) (lf 9003074065242245660740) (lf 1138699)) (node (lf 59926403964965) (lf 8043708236831480463376) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532717199) (lf 1098983322371915796) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846332147) (lf 108861583835156) (lf 16846332147) (lf 16846332147))) (node (node (lf 936836693155233928) (lf 95668450738200) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 31339772796967) (lf 7822176177757792567324) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510599237829) (lf 1004410480989077554) (lf 121510599237829) (lf 121510599237829)) (node (lf 16846250203) (lf 1769508) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698373275) (lf 107214597963820) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311931) (lf 8043735271623384268840) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733455517) (lf 6567707497755597504520) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056881) (lf 6936804527508742930474) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1597579) (lf 3506497) (lf 1098997068280528946) (lf 1597579)) (node (lf 6778363941) (lf 1080983768276009050) (lf 6778363941) (lf 6778363941)) (node (lf 12175328519691862294538) (lf 8855401042256591503444) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1941613) (lf 6936741460621285212172) (lf 1941613) (lf 1941613))) (node (node (lf 24740957921293) (lf 3375485) (lf 9003002015344788996178) (lf 24740957921293)) (node (lf 11142328850567594852366) (lf 92361929850904) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7583965201) (lf 108864469516324) (lf 7583965201) (lf 7583965201)) (node (lf 139104664576213) (lf 7748461254658811691028) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1946361877) (lf 131954482479128) (lf 1946361877) (lf 1946361877)) (node (lf 7010591510958326464662) (lf 7084369465202851627036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1540278906820018198) (lf 1004417078461595704) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 114852675792886373586534460) (lf 118759604289572) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506572230805) (lf 819750800632234030) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570745373) (lf 954865381221548076) (lf 68723570745373) (lf 68723570745373)) (node (lf 193522637078560) (lf 91268592222216) (lf 193522637078560) (lf 193522637078560)) (node (lf 3178765) (lf 103366441533496) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221568645) (lf 3359055) (lf 7748569360841078079544) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 756683905188560912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906611403) (lf 118760074706952) (lf 15906611403) (lf 15906611403)) (node (lf 1957999) (lf 8707691942095406694412) (lf 1957999) (lf 1957999))) (node (node (lf 3154255887) (lf 734172510832263184) (lf 3154255887) (lf 3154255887)) (node (lf 92487031319406406267060242) (lf 131948911886360) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 120410819158163) (lf 1004400584578973734) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880247) (lf 9002902902068126203924) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838921751) (lf 954870333855924252) (lf 5838921751) (lf 5838921751)) (node (lf 11511056563710617518104) (lf 8043735265026314502172) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1794139) (lf 122610043633734) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131228) (lf 1098992666072973348) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8117414157133615890572) (lf 864791194952532022) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564859) (lf 1135024762163740716) (lf 1564859) (lf 1564859)) (node (lf 1990851) (lf 120955406614536) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 134153036005436) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3490139) (lf 9002947960054632546364) (lf 1122313)) (node (lf 32438747504683) (lf 1134986279256424464) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062970472298791052) (lf 105013292859412) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 13577380161132323242064) (lf 882786895388770324) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10035172900632860393480) (lf 927831143100301328) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 3422855189) (lf 1080969471201902616) (lf 3422855189) (lf 3422855189)) (node (lf 64327135158293) (lf 13154902084) (lf 64327135158293) (lf 64327135158293)) (node (lf 2105561) (lf 1062940778772611108) (lf 2105561) (lf 2105561))) (node (node (lf 1269787) (lf 837761900606865448) (lf 1269787) (lf 1269787)) (node (lf 138001394393267) (lf 7822203205952626606120) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029675162) (lf 129757339123820) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105567) (lf 6936777503711955402790) (lf 2105567) (lf 2105567))) (node (node (lf 1564827) (lf 981886984287633466) (lf 1564827) (lf 1564827)) (node (lf 565315) (lf 7822347324439237607470) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 972880882732335112) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 120959835799626) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 9002839868166017318962) (lf 77978150488493595035746308)) (node (lf 12953329821) (lf 981897981551394894) (lf 12953329821) (lf 12953329821)) (node (lf 1035945575395639430) (lf 8855365002464456196160) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742763) (lf 882782497342259212) (lf 7315742763) (lf 7315742763))) (node (node (lf 9597722763) (lf 3408241) (lf 8117513257211776352326) (lf 9597722763)) (node (lf 33538124849165) (lf 9298113855443775946768) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125297806) (lf 105014769303588) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880243) (lf 14496727060) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 107214866432024) (lf 10134659219) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 819740897712635932) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771093) (lf 1004417078058942514) (lf 134704738771093) (lf 134704738771093)) (node (lf 2072701) (lf 828760191729549348) (lf 2072701) (lf 2072701))) (node (node (lf 33537050976269) (lf 107215269134380) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064438813) (lf 8855419032465845207080) (lf 33539064438813) (lf 33539064438813)) (node (lf 16980353237) (lf 7453151213295266594824) (lf 16980353237) (lf 16980353237)) (node (lf 17249050865) (lf 972880885014036522) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 872488965) (lf 3227973) (lf 972880885953560632) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 1135039060579942512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15772377291) (lf 9298140915524447191126) (lf 15772377291) (lf 15772377291)) (node (lf 68726792429613) (lf 97865930522636) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9887652997285959254020) (lf 3473789) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131403384971431) (lf 927833887449874456) (lf 131403384971431) (lf 131403384971431)) (node (lf 132505178595473) (lf 122609505796132) (lf 132505178595473) (lf 132505178595473)) (node (lf 139104664461525) (lf 7453331363877431509012) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5704491029) (lf 878294296783290396) (lf 5704491029) (lf 5704491029)) (node (lf 9076653868811560468630) (lf 8855274910680699322396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748119) (lf 122610043519032) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105067180253) (lf 118759872757796) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506840682645) (lf 878307492130979886) (lf 121506840682645) (lf 121506840682645)) (node (lf 139101174472861) (lf 954868679756480556) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892581) (lf 93467615510536) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 114361557975096) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617319431) (lf 3162451) (lf 1098997068683182136) (lf 2617319431)) (node (lf 31338833174537) (lf 7822176171160722800656) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906513093) (lf 1099000913752653832) (lf 15906513093) (lf 15906513093)) (node (lf 7449731119) (lf 8707745985290935238668) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956871) (lf 79167790276624) (lf 9731956871) (lf 9731956871)) (node (lf 837769598262853778) (lf 954858784151683096) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 133605361344659) (lf 1099000915765919782) (lf 133605361344659) (lf 133605361344659)) (node (lf 2023669) (lf 9002947938064399990804) (lf 2023669) (lf 2023669))) (node (node (lf 14429642887) (lf 1080953531236483100) (lf 14429642887) (lf 14429642887)) (node (lf 12953526441) (lf 8855419025868775440412) (lf 12953526441) (lf 12953526441)) (node (lf 12765561280206010400794) (lf 1004418179181199434) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 9335178535360133824700) (lf 134154915053604) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 221207) (lf 954870335600754742) (lf 221207) (lf 221207)) (node (lf 11806208975238779568160) (lf 7084369475098456277038) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852630117) (lf 972875385174114312) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 115461874925636) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1677860873) (lf 3408225) (lf 1098997068951617596) (lf 1677860873)) (node (lf 90068884478223274941366282) (lf 7084369458605781860368) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535523139655) (lf 1004396185324437524) (lf 44535523139655) (lf 44535523139655)) (node (lf 1657395039200723024) (lf 1062930883167944724) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 10035389081661512712200) (lf 981874338628845584) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 4094107669) (lf 1135020364117164056) (lf 4094107669) (lf 4094107669)) (node (lf 64327135043605) (lf 13960208464) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153056760913395896) (lf 891806189405683748) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 6107144219) (lf 927848736896958504) (lf 6107144219) (lf 6107144219)) (node (lf 138001260109995) (lf 7822239234749645635624) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241869909) (lf 5460866824533992112136) (lf 6241869909) (lf 6241869909)) (node (lf 2056415) (lf 8117414160427787976742) (lf 2056415) (lf 2056415))) (node (node (lf 1826967) (lf 1135009371618508858) (lf 1826967) (lf 1826967)) (node (lf 1614019) (lf 8855419035764380090414) (lf 1614019) (lf 1614019)) (node (lf 2023655) (lf 972886380290555912) (lf 2023655) (lf 2023655)) (node (lf 3162411) (lf 129756331606096) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3473723) (lf 8117414167024857743410) (lf 1335429)) (node (lf 319523) (lf 1135020368882270286) (lf 319523) (lf 319523)) (node (lf 5436399625) (lf 8043744292016778559552) (lf 5436399625) (lf 5436399625)) (node (lf 15906726091) (lf 945832893064970252) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 3506545) (lf 990910678834053194) (lf 11476787339)) (node (lf 11068316684945203691532) (lf 85764859985944) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 663631) (lf 105015306240036) (lf 663631) (lf 663631)) (node (lf 9224480056519836713138) (lf 6936777493816350752788) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 113262784528408) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 954848888547016732) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470204565) (lf 1099000916571226162) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329366109) (lf 936846584397053988) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85835946946058649289785356) (lf 117658683621420) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4362575901) (lf 954858784151683116) (lf 4362575901) (lf 4362575901)) (node (lf 1135028616763703452) (lf 9002677715489687502856) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17248952513) (lf 8707755008982864412714) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1409392645) (lf 3375433) (lf 7674728341350577111096) (lf 1409392645)) (node (lf 100616656707719) (lf 864770297587499024) (lf 100616656707719) (lf 100616656707719)) (node (lf 8634058124478159274122) (lf 1004396184519131144) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104396091627) (lf 114358605185036) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10537246859) (lf 3383707) (lf 10537246859) (lf 10537246859)) (node (lf 1071961176664260774) (lf 1080956277062172696) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 50033618231379) (lf 14967046180) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986896951) (lf 8117414150532183326740) (lf 7986896951) (lf 7986896951))) (node (node (lf 954848892909928580) (lf 107212853051420) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3825655833) (lf 7896071240443822080028) (lf 3825655833) (lf 3825655833)) (node (lf 118211661586583) (lf 122610043551804) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719037) (lf 118760409694244) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121506572181645) (lf 963877534318641198) (lf 121506572181645) (lf 121506572181645)) (node (lf 1135012671898730652) (lf 1135012667535654956) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876131) (lf 97865662087176) (lf 1876131) (lf 1876131)) (node (lf 3490065) (lf 129754720993336) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10134560903) (lf 3424597) (lf 972885284268572732) (lf 10134560903)) (node (lf 1333096278779019272) (lf 819734300642869264) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 15906513037) (lf 1004396184787566604) (lf 15906513037) (lf 15906513037)) (node (lf 16175194287) (lf 972892977628856332) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706443) (lf 783715955024183312) (lf 13892706443) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 954863182198259736) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8929206032956583854226) (lf 1004403883382341674) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2023609) (lf 990910675210174484) (lf 2023609) (lf 2023609))) (node (node (lf 31337759285257) (lf 92361929850915) (lf 31337759285257) (lf 31337759285257)) (node (lf 32439015923739) (lf 837761893560320040) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003542139083) (lf 1004418179583852624) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056879) (lf 6936741474914936373286) (lf 1056879) (lf 1056879))) (node (node (lf 10551816850932691550222) (lf 1135007172595253302) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 11806492703664705568800) (lf 7822257252446690033710) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564517) (lf 7305739390291907379208) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 134153572876356) (lf 3490079) (lf 3490079)))) (node (node (node (lf 92918464454791) (lf 3514795) (lf 972891881875308612) (lf 92918464454791)) (node (lf 129205167022219) (lf 8855274904083629555728) (lf 129205167022219) (lf 129205167022219)) (node (lf 12322920480632667160590) (lf 860288693830090772) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17248952557) (lf 93468420816916) (lf 17248952557) (lf 17248952557))) (node (node (lf 88520417976457) (lf 1134996725959720976) (lf 88520417976457) (lf 88520417976457)) (node (lf 7852204053) (lf 1135023662652096536) (lf 7852204053) (lf 7852204053)) (node (lf 119311307530437) (lf 14967079004) (lf 119311307530437) (lf 119311307530437)) (node (lf 8389615675) (lf 11945787428) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361555) (lf 981891932425502760) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 7822257249148155150376) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605853) (lf 6936606350433440595976) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023615) (lf 107763548586026) (lf 2023615) (lf 2023615))) (node (node (lf 1318945) (lf 963875884313002048) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 8855301946572114755638) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 990910674404868104) (lf 16040911015) (lf 16040911015)) (node (lf 3440941) (lf 134154512400466) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 972886383109128242) (lf 1335431)) (node (lf 1400995) (lf 1080980471888609364) (lf 1400995) (lf 1400995)) (node (lf 180325276221448) (lf 9298239982621621616704) (lf 180325276221448) (lf 180325276221448)) (node (lf 16846250187) (lf 1098955282677268492) (lf 16846250187) (lf 16846250187))) (node (node (lf 7453250302387237781643) (lf 3309941) (lf 1062968273274765392) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 954848888546885656) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436465169) (lf 105015977410596) (lf 5436465169) (lf 5436465169)) (node (lf 8389566549) (lf 972875385979420692) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161436819) (lf 117658683621400) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669479) (lf 1134992876326191132) (lf 135802102669479) (lf 135802102669479)) (node (lf 9002984002601856041108) (lf 1004410481391730744) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 114852675792889672658419804) (lf 882806686598234148) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663780156267462668) (lf 131952334995500) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723839311901) (lf 963870381587218476) (lf 68723839311901) (lf 68723839311901)) (node (lf 193522637176912) (lf 828737101985251336) (lf 193522637176912) (lf 193522637176912)) (node (lf 3293443) (lf 107764085456946) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3244363) (lf 7674737348549831868472) (lf 4630683653)) (node (lf 6715398561535624495238) (lf 702640709660016656) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14027415693) (lf 1004411577682149384) (lf 14027415693) (lf 14027415693)) (node (lf 16175177957) (lf 134149814779916) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537246853) (lf 10939293740) (lf 10537246853) (lf 10537246853)) (node (lf 1466419) (lf 105557411594264) (lf 1466419) (lf 1466419)) (node (lf 120410953392339) (lf 134153237332004) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023655) (lf 8117450179329202356244) (lf 2023655) (lf 2023655))) (node (node (lf 116558702747780) (lf 864780749122306076) (lf 116558702747780) (lf 116558702747780)) (node (lf 4362543145) (lf 8043708243428550230044) (lf 4362543145) (lf 4362543145)) (node (lf 9076798002144061472918) (lf 1098986074036666436) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664527069) (lf 1062958370958917668) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8117288054694580748428) (lf 1135002774548742190) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516155) (lf 981901273039798316) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 108860778528776) (lf 1892515) (lf 1892515)) (node (lf 3424537) (lf 114361826410556) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355835527) (lf 3473751) (lf 8117459208518689669180) (lf 13355835527)) (node (lf 11342766217) (lf 954842291477250064) (lf 11342766217) (lf 11342766217)) (node (lf 15906611341) (lf 1004417075508805644) (lf 15906611341) (lf 15906611341)) (node (lf 16040911023) (lf 9932406804) (lf 16040911023) (lf 16040911023))) (node (node (lf 7600842263877932630150) (lf 837759150552727568) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7852204083) (lf 927847081589604376) (lf 7852204083) (lf 7852204083)) (node (lf 64327672045651) (lf 12819251250) (lf 64327672045651) (lf 64327672045651)) (node (lf 17248985273) (lf 11140382756) (lf 17248985273) (lf 17248985273))) (node (node (lf 10330428900450345598996) (lf 783718705078321192) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 94905178124558541550665754) (lf 963862685005742120) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003407855771) (lf 1099000918584492112) (lf 138003407855771) (lf 138003407855771)) (node (lf 14093889000144529899582) (lf 114360350015526) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1564833) (lf 927843788759089210) (lf 1564833) (lf 1564833)) (node (lf 1153027620231151800) (lf 7896071250339426730030) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876165) (lf 9002839845076273135624) (lf 1876165) (lf 1876165)) (node (lf 3260709) (lf 129755660517446) (lf 3260709) (lf 3260709)))) (node (node (node (lf 756683911430455428) (lf 3260771) (lf 9002956971651933814852) (lf 756683911430455428)) (node (lf 1053944578863022218) (lf 8043645186436697161744) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912858267791) (lf 1004417076045676564) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852679251) (lf 97866467393556) (lf 7852679251) (lf 7852679251))) (node (node (lf 720655664502898824) (lf 92369915805720) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7852040213) (lf 756690502258327580) (lf 7852040213) (lf 7852040213)) (node (lf 121510330785941) (lf 860288695843356722) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599003) (lf 13288128548) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627475) (lf 1135014319756378152) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 8855301938875533361192) (lf 1548349) (lf 1548349)) (node (lf 68725718556701) (lf 666607514057605128) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445859000902036996286) (lf 120957688315946) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270365) (lf 1080969474624847936) (lf 270365) (lf 270365)) (node (lf 1026937276495052932) (lf 7822284280641524072506) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1974503) (lf 666609713080860684) (lf 1974503) (lf 1974503)) (node (lf 3440943) (lf 129757136912476) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 7305739413381651562546) (lf 155653)) (node (lf 270353) (lf 963883580894396494) (lf 270353) (lf 270353)) (node (lf 1035945575865442498) (lf 8855419042361449857082) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 131956832239784) (lf 9395535884) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 2885787659) (lf 3342701) (lf 972888583474593862) (lf 2885787659)) (node (lf 33538124898317) (lf 8855364976076177129488) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405532684431) (lf 1099000914557960212) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662547) (lf 111060607123476) (lf 16443662547) (lf 16443662547))) (node (node (lf 936836693155217544) (lf 107214061027352) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 65424767508519) (lf 8855193845887406506012) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510599237781) (lf 1004411580500721714) (lf 121510599237781) (lf 121510599237781)) (node (lf 16846250171) (lf 14764703780) (lf 16846250171) (lf 16846250171))) (node (node (lf 8043618171440365453450) (lf 102265520603180) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094124077) (lf 8855392010868080934952) (lf 4094124077) (lf 4094124077)) (node (lf 16980353243) (lf 6789068426640514777096) (lf 16980353243) (lf 16980353243)) (node (lf 8657969217) (lf 7231952432688632627242) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1335443) (lf 3522881) (lf 7231970454783723536440) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 1135026963804553306) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698537163) (lf 8855419056655101018196) (lf 14698537163) (lf 14698537163)) (node (lf 68727060930667) (lf 7231889365801174908940) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9887580933094851559428) (lf 3391869) (lf 1098999269853921372) (lf 9887580933094851559428)) (node (lf 11142328850567594819598) (lf 819747494782369816) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7583965201) (lf 122608834625572) (lf 7583965201) (lf 7583965201)) (node (lf 16980549861) (lf 972878684514353172) (lf 16980549861) (lf 16980549861))) (node (node (lf 46731190542357) (lf 138549404860440) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 7822239228152575868956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1540295949585891350) (lf 945860937456959544) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 139105067245805) (lf 1062950674377408548) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 103914386186381) (lf 878301994572759086) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187741) (lf 1080966172666970156) (lf 106115557187741) (lf 106115557187741)) (node (lf 876645) (lf 7748380183268449107976) (lf 876645) (lf 876645)) (node (lf 3244301) (lf 107764488110136) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3440975) (lf 972891881070002232) (lf 10000375941)) (node (lf 1384489) (lf 6715371526736136437776) (lf 1384489) (lf 1384489)) (node (lf 14832722061) (lf 122610043125768) (lf 14832722061) (lf 14832722061)) (node (lf 7584211051) (lf 9002839847275296391180) (lf 7584211051) (lf 7584211051))) (node (node (lf 5301739535) (lf 878287698908119056) (lf 5301739535) (lf 5301739535)) (node (lf 102816619585683) (lf 138546786959384) (lf 102816619585683) (lf 102816619585683)) (node (lf 133604958691475) (lf 860288695038050342) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577781975) (lf 972888580119150612) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159251) (lf 963877533110681628) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719529) (lf 8855392004271011168284) (lf 106115288719529) (lf 106115288719529)) (node (lf 51133398278219) (lf 1098987173548294214) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345131196) (lf 118761349333028) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 270363) (lf 878307492667850806) (lf 270363) (lf 270363)) (node (lf 1564855) (lf 1080983764853276716) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 129751499767816) (lf 1990819) (lf 1990819)) (node (lf 3440925) (lf 108864805060676) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1677795335) (lf 3244381) (lf 972892980850081852) (lf 1677795335)) (node (lf 32438613270539) (lf 7084333429808762830864) (lf 32438613270539) (lf 32438613270539)) (node (lf 1062970471896088716) (lf 122605478903828) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1657395039200723052) (lf 891794094777729044) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 82209907356971112272592904) (lf 927848735286345744) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 7852154917) (lf 1135012667535654936) (lf 7852154917) (lf 7852154917)) (node (lf 64327672045637) (lf 13289119814) (lf 64327672045637) (lf 64327672045637)) (node (lf 2105529) (lf 11408850980) (lf 2105529) (lf 2105529))) (node (node (lf 1946378259) (lf 878304193193394216) (lf 1946378259) (lf 1946378259)) (node (lf 103916399583387) (lf 8855220874082240544808) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029609626) (lf 134154915668084) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105535) (lf 6936804525309719674918) (lf 2105535) (lf 2105535))) (node (node (lf 1826971) (lf 981891933633462330) (lf 1826971) (lf 1826971)) (node (lf 581699) (lf 8043735274921919152174) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 7748515291257270468616) (lf 7986798663) (lf 7986798663)) (node (lf 3326247) (lf 134153975529546) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 7231970451485188653106) (lf 1106053)) (node (lf 12953329809) (lf 1080977171206242382) (lf 12953329809) (lf 12953329809)) (node (lf 8486466157489704943750) (lf 9298086860234290741312) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 891789696731217932) (lf 7181262891) (lf 7181262891))) (node (node (lf 10403029131) (lf 3441009) (lf 990910678565617734) (lf 10403029131)) (node (lf 59927477723173) (lf 8855419019271705673744) (lf 59927477723173) (lf 59927477723173)) (node (lf 8781650092566125265038) (lf 122606955348004) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846315731) (lf 120956211920916) (lf 16846315731) (lf 16846315731))) (node (node (lf 10403094675) (lf 105564055535640) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 837755296490553372) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206597) (lf 122610043469874) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727732019261) (lf 846774590507466788) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 51129237020685) (lf 113260637044780) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860077) (lf 9298239969427482083368) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832803997) (lf 7748299118475156291592) (lf 14832803997) (lf 14832803997)) (node (lf 17249050817) (lf 8117414162626811232298) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1409359877) (lf 3260741) (lf 8707709980683172020280) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 702640708586242064) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698504331) (lf 1004379691844468744) (lf 14698504331) (lf 14698504331)) (node (lf 13429788193594314408036) (lf 101164465455116) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887652997286160605188) (lf 3506557) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 131403384971407) (lf 954855485616750616) (lf 131403384971407) (lf 131403384971407)) (node (lf 16174948497) (lf 115461539381284) (lf 16174948497) (lf 16174948497)) (node (lf 1135041812513980628) (lf 7674692292762348781588) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 117108525670547) (lf 85764860043292) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515577) (lf 9297996768450533867548) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 1062972119954849848) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067180221) (lf 990895278289027108) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103914654638221) (lf 927837191689322542) (lf 103914654638221) (lf 103914654638221)) (node (lf 105565801365660) (lf 963875879145439276) (lf 105565801365660) (lf 105565801365660)) (node (lf 1925349) (lf 6936741458422261956616) (lf 1925349) (lf 1925349)) (node (lf 3408145) (lf 115461069619256) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764803079) (lf 3227987) (lf 9003074058645175894072) (lf 4764803079)) (node (lf 31338833158153) (lf 8855193839290336739344) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027366541) (lf 1004384090159480844) (lf 14027366541) (lf 14027366541)) (node (lf 16175194347) (lf 972886380558991372) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745239183) (lf 89619861700624) (lf 11745239183) (lf 11745239183)) (node (lf 1089973376620322978) (lf 963865983540641816) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8929206034056162730178) (lf 12819185706) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577896665) (lf 972892978165727252) (lf 16577896665) (lf 16577896665))) (node (node (lf 14429905047) (lf 1080971123422527516) (lf 14429905047) (lf 14429905047)) (node (lf 105565532897448) (lf 9298140883638609985564) (lf 105565532897448) (lf 105565532897448)) (node (lf 12765696388745191374874) (lf 122610043666506) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 9445872510601273245884) (lf 1062970465587003428) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 221199) (lf 963877534855512118) (lf 221199) (lf 221199)) (node (lf 11806492703664705601592) (lf 7600878309163263246382) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315693637) (lf 9002812823478508863496) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 14497120324) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2751602697) (lf 3440993) (lf 9003002003250161090620) (lf 2751602697)) (node (lf 90068884532266470469812234) (lf 7822239221555506102288) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12322920481182758551622) (lf 12819005460) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1657395039200706640) (lf 1098959680723779604) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 79724190736521) (lf 981891930814890000) (lf 79724190736521) (lf 79724190736521)) (node (lf 7852236857) (lf 963886874261880856) (lf 7852236857) (lf 7852236857)) (node (lf 12544308438262509879316) (lf 1769663) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056315) (lf 936842186350477348) (lf 2056315) (lf 2056315))) (node (node (lf 3959644179) (lf 954870334661230632) (lf 3959644179) (lf 3959644179)) (node (lf 138001260109979) (lf 7896026211044618059816) (lf 138001260109979) (lf 138001260109979)) (node (lf 8389369947) (lf 630578717038575624) (lf 8389369947) (lf 8389369947)) (node (lf 2056383) (lf 8707854085975643488294) (lf 2056383) (lf 2056383))) (node (node (lf 1564815) (lf 927847087293972544) (lf 1564815) (lf 1564815)) (node (lf 1630403) (lf 7822257256844736544822) (lf 1630403) (lf 1630403)) (node (lf 1892551) (lf 972888579313844232) (lf 1892551) (lf 1892551)) (node (lf 3309867) (lf 134154378182736) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 9002857882564526833714) (lf 1597573)) (node (lf 352291) (lf 963886881576763476) (lf 352291) (lf 352291)) (node (lf 5436383241) (lf 8855401031261475225664) (lf 5436383241) (lf 5436383241)) (node (lf 15906726059) (lf 118756651335692) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624270987) (lf 3539313) (lf 972892982192259152) (lf 13624270987)) (node (lf 11068532865973856059428) (lf 783712100156669976) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7583965263) (lf 122607492284452) (lf 7583965263) (lf 7583965263)) (node (lf 2007157) (lf 7231925398996240449556) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 116559171977240) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 963856087935975452) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834406084) (lf 860290895269298232) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329366077) (lf 118759201587236) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127537679366701088780) (lf 117660831105068) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8389140541) (lf 1135002771930857516) (lf 8389140541) (lf 8389140541)) (node (lf 1827035) (lf 765686706262540296) (lf 1827035) (lf 1827035)) (node (lf 3227907) (lf 1062968270724628522) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3424585) (lf 7748515317645549535288) (lf 2483134469)) (node (lf 127005875314855) (lf 954842291477086224) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027415749) (lf 12818907144) (lf 14027415749) (lf 14027415749)) (node (lf 16175177963) (lf 14496661516) (lf 16175177963) (lf 16175177963))) (node (node (lf 86321394720901) (lf 3506559) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664260750) (lf 1134999473395925016) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 63228026216531) (lf 120959097602084) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986798647) (lf 9002857866071852417044) (lf 7986798647) (lf 7986798647))) (node (node (lf 116558702747794) (lf 783715955829489692) (lf 116558702747794) (lf 116558702747794)) (node (lf 35737953558569) (lf 8855301932278463594524) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798002144061571270) (lf 1099000917242314812) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224653533) (lf 1062957271447273508) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121508719730837) (lf 981880387217866798) (lf 121508719730837) (lf 121508719730837)) (node (lf 138551150198940) (lf 954876376337989676) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925351) (lf 101164197019656) (lf 1925351) (lf 1925351)) (node (lf 3522833) (lf 134152767569976) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208302727) (lf 3359063) (lf 9002893916859104002108) (lf 11208302727)) (node (lf 1333096278779002888) (lf 837748699420786704) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 15906611397) (lf 12818939916) (lf 15906611397) (lf 15906611397)) (node (lf 16040943823) (lf 990910674673303564) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222791) (lf 878297594512916496) (lf 11745222791) (lf 11745222791)) (node (lf 4094107699) (lf 963870381587218456) (lf 4094107699) (lf 4094107699)) (node (lf 8929206034056095482002) (lf 122610043404330) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577667257) (lf 1098997066267262996) (lf 16577667257) (lf 16577667257))) (node (node (lf 31338296188937) (lf 92369915838504) (lf 31338296188937) (lf 31338296188937)) (node (lf 67623924949035) (lf 864783491727196200) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003542139035) (lf 122610043715664) (lf 138003542139035) (lf 138003542139035)) (node (lf 1007735) (lf 97867675353126) (lf 1007735) (lf 1007735))) (node (node (lf 1319067) (lf 1135014320695902262) (lf 1319067) (lf 1319067)) (node (lf 106115557171361) (lf 8855274920576303972398) (lf 106115557171361) (lf 106115557171361)) (node (lf 6778560549) (lf 7674674271766769500168) (lf 6778560549) (lf 6778560549)) (node (lf 3522847) (lf 114362497499206) (lf 3522847) (lf 3522847)))) (node (node (node (lf 92918464454789) (lf 3539297) (lf 8117504248913009967172) (lf 92918464454789)) (node (lf 837765199679471754) (lf 7600923328666862616592) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912858300615) (lf 1004403881905946644) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175177937) (lf 6567806583544469602324) (lf 16175177937) (lf 16175177937))) (node (node (lf 114908697043081) (lf 1135014318145765392) (lf 114908697043081) (lf 114908697043081)) (node (lf 4093943829) (lf 1080981565829988376) (lf 4093943829) (lf 4093943829)) (node (lf 119311307530389) (lf 15839256684) (lf 119311307530389) (lf 119311307530389)) (node (lf 8255135803) (lf 12348489764) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361547) (lf 1080956280485314600) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 8855274917277769089064) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389369941) (lf 7231754255613330292744) (lf 8389369941) (lf 8389369941)) (node (lf 1958111) (lf 108863060230186) (lf 1958111) (lf 1958111))) (node (node (lf 2214830105) (lf 963877535526600768) (lf 2214830105) (lf 2214830105)) (node (lf 11953940565910645915652) (lf 9298023804341949300790) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 1062968268442927112) (lf 16577781959) (lf 16577781959)) (node (lf 3457325) (lf 14765719644) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 9002902918560800620594) (lf 1597575)) (node (lf 1466531) (lf 1135023667417153620) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 8855392031758801862734) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 91268860657676) (lf 16846250155) (lf 16846250155))) (node (node (lf 1155085) (lf 3252619) (lf 1098997070293794896) (lf 1155085)) (node (lf 61026049810471) (lf 981870486713761816) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843434513) (lf 122608163455012) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936101522781798484) (lf 9002812830075578630164) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 7748434236364146507923) (lf 117660831105048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 7084333436405832597532) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002017000365523092) (lf 1004411580903374904) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 114852675792889672658419772) (lf 891813885987192868) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663781805736230924) (lf 131954482479148) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094009373) (lf 1080963973643681836) (lf 4094009373) (lf 4094009373)) (node (lf 193520221159456) (lf 118756382900232) (lf 193520221159456) (lf 193520221159456)) (node (lf 3318163) (lf 114361155321906) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3260747) (lf 972886383511781432) (lf 4630814725)) (node (lf 8486322024707362447522) (lf 7084252365015470014480) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14832722117) (lf 1004413776705437704) (lf 14832722117) (lf 14832722117)) (node (lf 16980517101) (lf 6936804511016068513804) (lf 16980517101) (lf 16980517101))) (node (node (lf 702640716170477700) (lf 107214597963811) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3959873587) (lf 113254932512792) (lf 3959873587) (lf 3959873587)) (node (lf 133605092925651) (lf 134155384815652) (lf 133605092925651) (lf 133605092925651)) (node (lf 2023639) (lf 9002893894868871446548) (lf 2023639) (lf 2023639))) (node (node (lf 1237015) (lf 878307490923020316) (lf 1237015) (lf 1237015)) (node (lf 4362543129) (lf 8855364982673246896156) (lf 4362543129) (lf 4362543129)) (node (lf 9076798001593970114710) (lf 1099000917779185732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664527037) (lf 1098987168514752548) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8117414157133615939732) (lf 1135014320159031342) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516151) (lf 1080980466318344236) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 114358336749576) (lf 1990891) (lf 1990891)) (node (lf 3473689) (lf 14497054780) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11208417415) (lf 3539287) (lf 972888582803505212) (lf 11208417415)) (node (lf 12416524425) (lf 963849490866208784) (lf 12416524425) (lf 12416524425)) (node (lf 1062970472298791108) (lf 1004418175020449804) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16040714415) (lf 801722100888141844) (lf 16040714415) (lf 16040714415))) (node (node (lf 1187857) (lf 878304191582781456) (lf 1187857) (lf 1187857)) (node (lf 4094058533) (lf 954868679756480536) (lf 4094058533) (lf 4094058533)) (node (lf 51132995624981) (lf 12819300408) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007257) (lf 801731996492808228) (lf 2007257) (lf 2007257))) (node (node (lf 10330428896601853558792) (lf 878297596123529256) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94905178124558541550600218) (lf 981877083783659560) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407790235) (lf 122610043732050) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105595) (lf 14496874534) (lf 2105595) (lf 2105595))) (node (node (lf 1826977) (lf 954865386523361338) (lf 1826977) (lf 1826977)) (node (lf 9445602264933595545760) (lf 8043645202929371578414) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16443613413) (lf 7231970428395444469768) (lf 16443613413) (lf 16443613413)) (node (lf 3309861) (lf 134153707094086) (lf 3309861) (lf 3309861)))) (node (node (node (lf 92368171745412) (lf 3309923) (lf 990910678431400004) (lf 92368171745412)) (node (lf 8633913991695749628042) (lf 8855301925681393827856) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131405666967695) (lf 1004418175557320724) (lf 131405666967695) (lf 131405666967695)) (node (lf 7852679219) (lf 101165002326036) (lf 7852679219) (lf 7852679219))) (node (node (lf 7674566190327676371080) (lf 107213658325016) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11363464596172407341076) (lf 6862945485923151052828) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 134704470319301) (lf 1004403883919212594) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980598971) (lf 13556596772) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111123) (lf 95668450738220) (lf 14698111123) (lf 14698111123)) (node (lf 4362575931) (lf 9298023796645367906344) (lf 4362575931) (lf 4362575931)) (node (lf 12839492372788973043740) (lf 6124985639985762959368) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8658067569) (lf 129753781469226) (lf 8658067569) (lf 8658067569))) (node (node (lf 2214797329) (lf 1080971125838446656) (lf 2214797329) (lf 2214797329)) (node (lf 1630279) (lf 8855301948771138011194) (lf 1630279) (lf 1630279)) (node (lf 1892521) (lf 81373255860236) (lf 1892521) (lf 1892521)) (node (lf 3457327) (lf 134155183489116) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 286725) (lf 3424567) (lf 7674674294856513683506) (lf 286725)) (node (lf 532513) (lf 963883583041880142) (lf 532513) (lf 532513)) (node (lf 963883583311200390) (lf 7822347334334842257472) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925227) (lf 828739301008506892) (lf 1925227) (lf 1925227))) (node (node (lf 5033271307) (lf 3285391) (lf 972891882009526342) (lf 5033271307)) (node (lf 59927477723179) (lf 9298086833846011674640) (lf 59927477723179) (lf 59927477723179)) (node (lf 8781650092566125297862) (lf 105014500835364) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662515) (lf 114359142055956) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570207763) (lf 100066497314840) (lf 5570207763) (lf 5570207763)) (node (lf 30239992635415) (lf 9297915703657241051164) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704738771141) (lf 1004413779524010034) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846119099) (lf 15838576676) (lf 16846119099) (lf 16846119099))) (node (node (lf 1286173) (lf 107214866432044) (lf 1286173) (lf 1286173)) (node (lf 4094124061) (lf 9298113868637915480104) (lf 4094124061) (lf 4094124061)) (node (lf 14832853149) (lf 7231790284410349322248) (lf 14832853149) (lf 14832853149)) (node (lf 1056833) (lf 972878685990748202) (lf 1056833) (lf 1056833)))) (node (node (node (lf 1597587) (lf 3547567) (lf 7305757431078695960632) (lf 1597587)) (node (lf 1368103) (lf 1135026965952036954) (lf 1368103) (lf 1368103)) (node (lf 15772278987) (lf 9298140914424935563348) (lf 15772278987) (lf 15772278987)) (node (lf 68726792478765) (lf 7305676342096147333132) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9887652990688889487364) (lf 3416479) (lf 1099008065946943596) (lf 9887652990688889487364)) (node (lf 91277957943849737030778894) (lf 837761893560287256) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16174948559) (lf 111063492804644) (lf 16174948559) (lf 16174948559)) (node (lf 16980549845) (lf 8707691946493453205524) (lf 16980549845) (lf 16980549845))) (node (node (lf 5704458261) (lf 138551552344088) (lf 5704458261) (lf 5704458261)) (node (lf 9076653869361651925142) (lf 7084387479601361141788) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1540295949585793046) (lf 1004418177973239864) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 139105067245789) (lf 1098979471933243428) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 88521223348365) (lf 837765199141748782) (lf 88521223348365) (lf 88521223348365)) (node (lf 139101174472891) (lf 1135009369000722476) (lf 139101174472891) (lf 139101174472891)) (node (lf 876647) (lf 972868788104249352) (lf 876647) (lf 876647)) (node (lf 3293453) (lf 108863999754296) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221601413) (lf 3457359) (lf 9002947957855609290808) (lf 13221601413)) (node (lf 31338833174565) (lf 7084306408210998558736) (lf 31338833174565) (lf 31338833174565)) (node (lf 15906463885) (lf 1062972116733624328) (lf 15906463885) (lf 15906463885)) (node (lf 7584211023) (lf 972880883000770572) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301985295) (lf 756694357259911184) (lf 5301985295) (lf 5301985295)) (node (lf 133603213631667) (lf 864786790262095896) (lf 133603213631667) (lf 133603213631667)) (node (lf 133605361377491) (lf 122610043371558) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 972891878654083092) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642899) (lf 981874339434151964) (lf 14429642899) (lf 14429642899)) (node (lf 12953526455) (lf 9298113862040845713436) (lf 12953526455) (lf 12953526455)) (node (lf 67626072694859) (lf 1099000917913403462) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513900345000124) (lf 120960775323684) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270359) (lf 927841589735833654) (lf 270359) (lf 270359)) (node (lf 1564847) (lf 1135026961187029036) (lf 1564847) (lf 1564847)) (node (lf 1597603) (lf 134149546344456) (lf 1597603) (lf 1597603)) (node (lf 3473693) (lf 111063828348996) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1677795333) (lf 3318163) (lf 990910677894529084) (lf 1677795333)) (node (lf 58827831877675) (lf 7822203192758487072784) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062970472298741900) (lf 860278798225293332) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1657386792662171728) (lf 936830091722522644) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10035389081661512728588) (lf 954870333050617872) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 7852154901) (lf 954876376337989656) (lf 7852154901) (lf 7852154901)) (node (lf 51132995510293) (lf 14966898758) (lf 51132995510293) (lf 51132995510293)) (node (lf 17248755897) (lf 846770192460890148) (lf 17248755897) (lf 17248755897))) (node (node (lf 1946378251) (lf 864783498371137576) (lf 1946378251) (lf 1946378251)) (node (lf 138001394393259) (lf 7084369471799921393704) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956382669815962) (lf 134155385634932) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 972878685722312742) (lf 2056439) (lf 2056439))) (node (node (lf 1237135) (lf 1080966176089964602) (lf 1237135) (lf 1237135)) (node (lf 614467) (lf 8855392014166615818286) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 972885280778911752) (lf 6912794663) (lf 6912794663)) (node (lf 3375401) (lf 14497218640) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 7674692309255023198258) (lf 1138821)) (node (lf 105563922071696) (lf 1080977173353726030) (lf 105563922071696) (lf 105563922071696)) (node (lf 5436399685) (lf 7896161332227578953792) (lf 5436399685) (lf 5436399685)) (node (lf 16040960235) (lf 909804095509135372) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476770955) (lf 3457393) (lf 1062968272603676742) (lf 11476770955)) (node (lf 59926403915789) (lf 9298239956233342550032) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092016033906830) (lf 1564708) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 129752305074196) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013707411) (lf 107215269134360) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 864776894657429532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 1062972119552196658) (lf 121510330671253) (lf 121510330671253)) (node (lf 70926889558125) (lf 882803388063301668) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 51131384569877) (lf 113262784528428) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860061) (lf 837765192095219756) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053717661) (lf 972858892499451912) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105585) (lf 8707709972986590625834) (lf 2105585) (lf 2105585)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 9002857885863061717048) (lf 2483101701)) (node (lf 100617059377319) (lf 756683904919994384) (lf 100617059377319) (lf 100617059377319)) (node (lf 129207314800843) (lf 105012487553032) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429734148749317144620) (lf 103363488743436) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 86321394720907) (lf 3539325) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384938639) (lf 963862685005709336) (lf 131403384938639) (lf 131403384938639)) (node (lf 131955422773392) (lf 122609640030244) (lf 131955422773392) (lf 131955422773392)) (node (lf 2023543) (lf 7748479269057321205780) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 89620667007004) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362543159) (lf 7600923335263932383260) (lf 4362543159) (lf 4362543159)) (node (lf 135804250415255) (lf 1098983324787834936) (lf 135804250415255) (lf 135804250415255)) (node (lf 139105067049149) (lf 1062952873400696868) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121508719763613) (lf 927848737299611694) (lf 121508719763613) (lf 121508719763613)) (node (lf 138551351550138) (lf 981890277923356716) (lf 138551351550138) (lf 138551351550138)) (node (lf 1990885) (lf 7674611221371986198536) (lf 1990885) (lf 1990885)) (node (lf 3440913) (lf 14497022008) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4765048839) (lf 3277139) (lf 7305793462074738245692) (lf 4765048839)) (node (lf 10920724715757726105608) (lf 9297915697060171284496) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 15906611409) (lf 105012755988492) (lf 15906611409) (lf 15906611409)) (node (lf 16175194343) (lf 8707754992490189996044) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892722831) (lf 79169333854224) (lf 13892722831) (lf 13892722831)) (node (lf 1089971177395601554) (lf 1080959575597105176) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8043744303020015894674) (lf 1004400584847409194) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577896633) (lf 8117513229723985657876) (lf 16577896633) (lf 16577896633))) (node (node (lf 963870385950048390) (lf 1134996726765027356) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1531963) (lf 783718697226567720) (lf 1531963) (lf 1531963)) (node (lf 12765696388745191309338) (lf 1062972121162809418) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1056891) (lf 1099008059235991588) (lf 1056891) (lf 1056891))) (node (node (lf 188431) (lf 1080963977066709046) (lf 188431) (lf 188431)) (node (lf 96718788228421268288241696) (lf 7822239238048180518958) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693605) (lf 6936804508817045258248) (lf 7315693605) (lf 7315693605)) (node (lf 3408159) (lf 120959433146436) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2751668233) (lf 3473761) (lf 972886384317087812) (lf 2751668233)) (node (lf 102816082649227) (lf 7084387473004291375120) (lf 102816082649227) (lf 102816082649227)) (node (lf 12322920481182758551566) (lf 860285395295158292) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175194349) (lf 91269397528596) (lf 16175194349) (lf 16175194349))) (node (node (lf 114908697059469) (lf 1080953530431176720) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825508373) (lf 981901273039798296) (lf 3825508373) (lf 3825508373)) (node (lf 12544308438262509764628) (lf 1827032) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8389615723) (lf 118758664650788) (lf 8389615723) (lf 8389615723))) (node (node (lf 3959644171) (lf 963877533915988008) (lf 3959644171) (lf 3959644171)) (node (lf 138001260044443) (lf 8855256902879259574312) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241869853) (lf 6272523563778688778248) (lf 6241869853) (lf 6241869853)) (node (lf 2023663) (lf 101166478721066) (lf 2023663) (lf 2023663))) (node (node (lf 1826959) (lf 927848738507571264) (lf 1826959) (lf 1826959)) (node (lf 1663171) (lf 7822284278442500816950) (lf 1663171) (lf 1663171)) (node (lf 1892519) (lf 972891877848776712) (lf 1892519) (lf 1892519)) (node (lf 3375405) (lf 14497235026) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 972885283597484082) (lf 1138823)) (node (lf 417827) (lf 981901280086278228) (lf 417827) (lf 417827)) (node (lf 180325276237892) (lf 9298122889031309770816) (lf 180325276237892) (lf 180325276237892)) (node (lf 16040943819) (lf 990868890009763852) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476885643) (lf 3178869) (lf 8117513262709334491216) (lf 11476885643)) (node (lf 11068532865973856010252) (lf 819740897712504856) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5436465169) (lf 105015708942372) (lf 5436465169) (lf 5436465169)) (node (lf 8389566579) (lf 7305712375291212873748) (lf 8389566579) (lf 8389566579))) (node (node (lf 12013756563) (lf 116553870237720) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669491) (lf 981870486713892892) (lf 135802102669491) (lf 135802102669491)) (node (lf 8117540287063797563540) (lf 1004406083345154104) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329235005) (lf 1098976173398310948) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736280084) (lf 119857706909740) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738221912093) (lf 864791188308672556) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827031) (lf 9127100424) (lf 1827031) (lf 1827031)) (node (lf 3260675) (lf 101167015591986) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630618117) (lf 3457353) (lf 972885284000137272) (lf 4630618117)) (node (lf 100617059360903) (lf 1080943082922508304) (lf 100617059360903) (lf 100617059360903)) (node (lf 14832771275) (lf 1004400582565707784) (lf 14832771275) (lf 14832771275)) (node (lf 16980484331) (lf 120955675049996) (lf 16980484331) (lf 16980484331))) (node (node (lf 9731940485) (lf 3539327) (lf 9731940485) (lf 9731940485)) (node (lf 1071961176664227982) (lf 95660598984728) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438002440724053245970) (lf 122610311200804) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986667575) (lf 7748515297854340235284) (lf 7986667575) (lf 7986667575))) (node (node (lf 116558232961156) (lf 878301993364799516) (lf 116558232961156) (lf 116558232961156)) (node (lf 35737953558553) (lf 9298023790048298139676) (lf 35737953558553) (lf 35737953558553)) (node (lf 8191327264458147414166) (lf 1004411581708681284) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304224653501) (lf 1098986069003108388) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 121508719730829) (lf 1080959579020197934) (lf 121508719730829) (lf 121508719730829)) (node (lf 138551351550108) (lf 1080977167783411756) (lf 138551351550108) (lf 138551351550108)) (node (lf 1990887) (lf 103363220307976) (lf 1990887) (lf 1990887)) (node (lf 3375385) (lf 107764756545596) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355786375) (lf 3408215) (lf 7674737350748855124028) (lf 13355786375)) (node (lf 101716168335497) (lf 864770297587662864) (lf 101716168335497) (lf 101716168335497)) (node (lf 14832672909) (lf 1004403881369075724) (lf 14832672909) (lf 14832672909)) (node (lf 16040943791) (lf 1062968268711362572) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706439) (lf 819744752043212816) (lf 13892706439) (lf 13892706439)) (node (lf 3825623077) (lf 1080963973643681816) (lf 3825623077) (lf 3825623077)) (node (lf 1744981) (lf 1062972119015325738) (lf 1744981) (lf 1744981)) (node (lf 2105589) (lf 9003001981259928535060) (lf 2105589) (lf 2105589))) (node (node (lf 84626873552489231146975240) (lf 92363473387560) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94902964506261946789871642) (lf 927833887449907240) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 138003407855819) (lf 1062972121565462608) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007727) (lf 101166210285606) (lf 1007727) (lf 1007727))) (node (node (lf 1319063) (lf 864793393975787578) (lf 1319063) (lf 1319063)) (node (lf 141300197728441) (lf 7600923345159537033262) (lf 141300197728441) (lf 141300197728441)) (node (lf 1941733) (lf 972878683709046792) (lf 1941733) (lf 1941733)) (node (lf 3178789) (lf 14497136710) (lf 3178789) (lf 3178789)))) (node (node (node (lf 756683911430455428) (lf 3162467) (lf 972892981386952772) (lf 756683911430455428)) (node (lf 1053944579064422562) (lf 7822284257551779889168) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 131405666967755) (lf 1004411578487455764) (lf 131405666967755) (lf 131405666967755)) (node (lf 1153054011731837136) (lf 6789167512429386874900) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 114909770817677) (lf 89620666875928) (lf 114909770817677) (lf 114909770817677)) (node (lf 7852236837) (lf 1135024762163740696) (lf 7852236837) (lf 7852236837)) (node (lf 121510330785989) (lf 16376127604) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980599027) (lf 12616957988) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550643867) (lf 1080971124227833896) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 7600923341861002149928) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241820701) (lf 972854494452875272) (lf 6241820701) (lf 6241820701)) (node (lf 1958079) (lf 114360618450986) (lf 1958079) (lf 1958079))) (node (node (lf 2214830097) (lf 981890282822516800) (lf 2214830097) (lf 2214830097)) (node (lf 15369674949) (lf 8855364996966898057270) (lf 15369674949) (lf 15369674949)) (node (lf 16577781927) (lf 1098997065461956616) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 15839461484) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204363) (lf 3440961) (lf 972891880667349042) (lf 1204363)) (node (lf 3020234789) (lf 1080981571400237142) (lf 3020234789) (lf 3020234789)) (node (lf 50033081278475) (lf 9298122896727891165262) (lf 50033081278475) (lf 50033081278475)) (node (lf 15772246187) (lf 93467883945996) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944059559941) (lf 3449251) (lf 990910679370924114) (lf 15944059559941)) (node (lf 11142112669538808283150) (lf 1080949679992307736) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 925777) (lf 107764957872164) (lf 925777) (lf 925777)) (node (lf 16980549875) (lf 7231952420594004721684) (lf 16980549875) (lf 16980549875))) (node (node (lf 1220629) (lf 119859854393368) (lf 1220629) (lf 1220629)) (node (lf 135801968418983) (lf 7822203199355556839452) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002018649834291348) (lf 909832140437930040) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 114852675792889672658288700) (lf 909828284765110308) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86322065875085) (lf 138549404860460) (lf 86322065875085) (lf 86322065875085)) (node (lf 8389107757) (lf 1135007169977434156) (lf 8389107757) (lf 8389107757)) (node (lf 193522637176864) (lf 1062924286098178056) (lf 193522637176864) (lf 193522637176864)) (node (lf 3350935) (lf 14496972850) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3293515) (lf 9002902921859335503928) (lf 9463472261)) (node (lf 8486285992611741450374) (lf 7822122127965194256400) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906463941) (lf 1004417075240370184) (lf 15906463941) (lf 15906463941)) (node (lf 16980484325) (lf 7231952416195958210572) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 89619861536784) (lf 1171471) (lf 1171471)) (node (lf 3959840787) (lf 116553870049304) (lf 3959840787) (lf 3959840787)) (node (lf 118211795902611) (lf 14966636582) (lf 118211795902611) (lf 118211795902611)) (node (lf 2023607) (lf 972886381095862292) (lf 2023607) (lf 2023607))) (node (node (lf 3691192343) (lf 927831143905607708) (lf 3691192343) (lf 3691192343)) (node (lf 3825541145) (lf 9298086840443081441308) (lf 3825541145) (lf 3825541145)) (node (lf 14564384981) (lf 1004418178912763974) (lf 14564384981) (lf 14564384981)) (node (lf 139104664395965) (lf 118760812396580) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8117414157133615939724) (lf 837769597188259894) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516143) (lf 1135023662652096556) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 115457848393736) (lf 1925315) (lf 1925315)) (node (lf 3490073) (lf 120958896275516) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 8117477222917199183932) (lf 13355901063)) (node (lf 101166412513416) (lf 981863889644126224) (lf 101166412513416) (lf 101166412513416)) (node (lf 990906280788394124) (lf 1062972117002059788) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 8855513644349823500462) (lf 828743699055018004) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 44531361898505) (lf 864780748316999696) (lf 44531361898505) (lf 44531361898505)) (node (lf 4094058517) (lf 963875879145439256) (lf 4094058517) (lf 4094058517)) (node (lf 64327135158341) (lf 14966784056) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007225) (lf 846767993437601828) (lf 2007225) (lf 2007225))) (node (node (lf 10330428900450345598984) (lf 819747502097350696) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103916399648939) (lf 1080956277062205480) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675210) (lf 1062972121699680338) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105591) (lf 120957419880486) (lf 2105591) (lf 2105591))) (node (node (lf 1269911) (lf 954870335869190202) (lf 1269911) (lf 1269911)) (node (lf 1153027620231151776) (lf 8855301942174068244526) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15906676933) (lf 7305757404690416893960) (lf 15906676933) (lf 15906676933)) (node (lf 3326245) (lf 114362765934666) (lf 3326245) (lf 3326245)))) (node (node (node (lf 92368641532038) (lf 3178861) (lf 1098997069488488516) (lf 92368641532038)) (node (lf 33538124898341) (lf 9298023783451228373008) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405532717255) (lf 122610043224084) (lf 131405532717255) (lf 131405532717255)) (node (lf 7718199347) (lf 103364025614356) (lf 7718199347) (lf 7718199347))) (node (node (lf 936828446616682632) (lf 10939105304) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11363716799950966112292) (lf 7084306414808068325404) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 117112149942421) (lf 1004406082942500914) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315739) (lf 13959299108) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627467) (lf 107214061027372) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026797) (lf 8855364989270316662824) (lf 35738222026797) (lf 35738222026797)) (node (lf 14832853205) (lf 6272559592575707807752) (lf 14832853205) (lf 14832853205)) (node (lf 1056893) (lf 134151828045866) (lf 1056893) (lf 1056893))) (node (node (lf 4362346521) (lf 1135012670153392192) (lf 4362346521) (lf 4362346521)) (node (lf 5839118407) (lf 9298023806540972556346) (lf 5839118407) (lf 5839118407)) (node (lf 1974501) (lf 6789068428839538032652) (lf 1974501) (lf 1974501)) (node (lf 3506479) (lf 134156257230956) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 155659) (lf 3473719) (lf 972878686527619122) (lf 155659)) (node (lf 10805813393) (lf 981897979403911246) (lf 10805813393) (lf 10805813393)) (node (lf 1035941177349128326) (lf 8043708263219759530048) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742795) (lf 846753699786424332) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033517067) (lf 3375473) (lf 972892981521170502) (lf 5033517067)) (node (lf 59926403964941) (lf 8855391997673941401616) (lf 59926403964941) (lf 59926403964941)) (node (lf 8191291231262545068174) (lf 122606686879780) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880275) (lf 115458653700116) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570453523) (lf 107214597963800) (lf 5570453523) (lf 5570453523)) (node (lf 65424633258023) (lf 783712100156801052) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311307415701) (lf 936853737799548978) (lf 119311307415701) (lf 119311307415701)) (node (lf 9298289549712696230074) (lf 16375513124) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 15944730714125) (lf 105564055535660) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389107771) (lf 8855401018067335692328) (lf 8389107771) (lf 8389107771)) (node (lf 139103053766813) (lf 7305577260705321746440) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105597) (lf 9002839863767970807850) (lf 2105597) (lf 2105597)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 7674692312553558081592) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 1135039058432458864) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893197963) (lf 9298239993616737894484) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930605) (lf 972870987395973132) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887652997286160605194) (lf 3441021) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 96218744414351) (lf 864783491727163416) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448465) (lf 122609103093796) (lf 14027448465) (lf 14027448465)) (node (lf 16443547861) (lf 9002839851673342902292) (lf 16443547861) (lf 16443547861))) (node (node (lf 1946329093) (lf 756694358065217564) (lf 1946329093) (lf 1946329093)) (node (lf 9076653869361651826838) (lf 7822257242551085383708) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748167) (lf 118760075100216) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067245757) (lf 936852081955274788) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 103914654638229) (lf 864786796906020910) (lf 103914654638229) (lf 103914654638229)) (node (lf 139100906021021) (lf 927847081589604396) (lf 139100906021021) (lf 139100906021021)) (node (lf 106994141370981130044981282) (lf 8707610875103090622472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326221) (lf 111063023042616) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221666949) (lf 3490127) (lf 9002956965054864048184) (lf 13221666949)) (node (lf 22542605918217) (lf 7600815242275805528080) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832771269) (lf 1098983321566609416) (lf 14832771269) (lf 14832771269)) (node (lf 7584210991) (lf 8707709956493916209164) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956875) (lf 878294295977984016) (lf 9731956875) (lf 9731956875)) (node (lf 133603213598867) (lf 927837185984806936) (lf 133603213598867) (lf 133603213598867)) (node (lf 133605092909203) (lf 1098983323579875366) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577650871) (lf 8117504222524730900500) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159239) (lf 981891931620196380) (lf 12282159239) (lf 12282159239)) (node (lf 12416639145) (lf 9298122869240100470812) (lf 12416639145) (lf 12416639145)) (node (lf 50033349713947) (lf 1004417079669555274) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445872513899808129212) (lf 129756868476964) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 270351) (lf 927848737836482614) (lf 270351) (lf 270351)) (node (lf 1581121) (lf 1135039055815114796) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 6789203534629336137736) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 114362363281476) (lf 3490077) (lf 3490077)))) (node (node (node (lf 22541666230281) (lf 3375457) (lf 1062968271932588092) (lf 22541666230281)) (node (lf 32438747488267) (lf 8855220860888101011472) (lf 32438747488267) (lf 32438747488267)) (node (lf 1695823) (lf 1004393986301149204) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242064) (lf 118757188206612) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10035389081661512728584) (lf 963877532305375248) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 4094107685) (lf 1080977167783411736) (lf 4094107685) (lf 4094107685)) (node (lf 64327672045589) (lf 13557555274) (lf 64327672045589) (lf 64327672045589)) (node (lf 1777849) (lf 882798990016725028) (lf 1777849) (lf 1777849))) (node (node (lf 3959660571) (lf 878307491728326696) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393243) (lf 7600878305864728363048) (lf 138001394393243) (lf 138001394393243)) (node (lf 1810525) (lf 1099008066416705644) (lf 1810525) (lf 1810525)) (node (lf 2056431) (lf 8707691956389057855526) (lf 2056431) (lf 2056431))) (node (node (lf 1564823) (lf 1080971125435793466) (lf 1564823) (lf 1564823)) (node (lf 680003) (lf 9298113871936450363438) (lf 680003) (lf 680003)) (node (lf 1958119) (lf 8117450172732132589576) (lf 1958119) (lf 1958119)) (node (lf 3424553) (lf 120960238452816) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 972880885550907442) (lf 1204357)) (node (lf 303139) (lf 1135020366734786638) (lf 303139) (lf 303139)) (node (lf 4765294601) (lf 8855392024062220468288) (lf 4765294601) (lf 4765294601)) (node (lf 16846266603) (lf 936825693676011532) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624254603) (lf 3482023) (lf 9003002008747719229510) (lf 13624254603)) (node (lf 59927477723149) (lf 756690501989793816) (lf 59927477723149) (lf 59927477723149)) (node (lf 1712209) (lf 1826852) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 134150351650836) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161191059) (lf 113260637044760) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 927827290380140572) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206549) (lf 1098983324385181746) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926889558109) (lf 891810587452260388) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 51131384569869) (lf 116561319460908) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362575917) (lf 864786790262095916) (lf 4362575917) (lf 4362575917)) (node (lf 16980353181) (lf 8117233999950018412552) (lf 16980353181) (lf 16980353181)) (node (lf 2105537) (lf 8707746001783609655338) (lf 2105537) (lf 2105537)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 7305793459875714990136) (lf 4630585349)) (node (lf 127005338443943) (lf 79167790186512) (lf 127005338443943) (lf 127005338443943)) (node (lf 129206509461643) (lf 122604673597448) (lf 129206509461643) (lf 129206509461643)) (node (lf 13429788191944845590572) (lf 107761535320076) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9731940491) (lf 3359103) (lf 9731940491) (lf 9731940491)) (node (lf 855780147877691534) (lf 981877083783626776) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728595) (lf 14497079332) (lf 1728595) (lf 1728595)) (node (lf 7986896983) (lf 972880883537641492) (lf 7986896983) (lf 7986896983))) (node (node (lf 85771907383428) (lf 85766403620892) (lf 85771907383428) (lf 85771907383428)) (node (lf 3825655849) (lf 7822284264148849655836) (lf 3825655849) (lf 3825655849)) (node (lf 135804116164807) (lf 1099000916973879352) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224719085) (lf 1098981670956531748) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103914386137229) (lf 954870335063883822) (lf 103914386137229) (lf 103914386137229)) (node (lf 1135012671898730652) (lf 1080969471201902636) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876163) (lf 8707628889501600137224) (lf 1876163) (lf 1876163)) (node (lf 3457297) (lf 120958627840056) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597689991) (lf 3342675) (lf 7674728343549600366652) (lf 9597689991)) (node (lf 1333096278779019300) (lf 783705503087034384) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 14832771213) (lf 122604942032908) (lf 14832771213) (lf 14832771213)) (node (lf 16175194319) (lf 972891878117212172) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222795) (lf 107212047745040) (lf 11745222795) (lf 11745222795)) (node (lf 1089973376418857106) (lf 864791188308672536) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8929188018558074372242) (lf 860288695306485802) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023641) (lf 9002956945263654748180) (lf 2023641) (lf 2023641))) (node (node (lf 31337759301641) (lf 1135014318951071772) (lf 31337759301641) (lf 31337759301641)) (node (lf 33539064487979) (lf 819747494782402600) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003542139091) (lf 1099000918181838922) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056887) (lf 93469628776486) (lf 1056887) (lf 1056887))) (node (node (lf 516119) (lf 1080971125167358006) (lf 516119) (lf 516119)) (node (lf 11806492703664705601568) (lf 7084387489496965791790) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852564549) (lf 7231952413996934955016) (lf 7852564549) (lf 7852564549)) (node (lf 3473695) (lf 129755526299716) (lf 3473695) (lf 3473695)))) (node (node (node (lf 79790579942186610048679940) (lf 3490145) (lf 972888583340376132) (lf 79790579942186610048679940)) (node (lf 129205167055019) (lf 7822257235954015617040) (lf 129205167055019) (lf 129205167055019)) (node (lf 12322920481182758518798) (lf 1004400583371014164) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16175194321) (lf 6936723450620822208532) (lf 16175194321) (lf 16175194321))) (node (node (lf 114908697059465) (lf 1080971122617221136) (lf 114908697059465) (lf 114908697059465)) (node (lf 7852204069) (lf 1080980466318344216) (lf 7852204069) (lf 7852204069)) (node (lf 121510599237843) (lf 14765514844) (lf 121510599237843) (lf 121510599237843)) (node (lf 8389615707) (lf 990885382684229668) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107389979) (lf 981877088682983464) (lf 6107389979) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 9297978760649094119464) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398294557) (lf 76974940848136) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023647) (lf 103365502009386) (lf 2023647) (lf 2023647))) (node (node (lf 8191210140627507527822) (lf 954870336271843392) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1728707) (lf 8043645207327418089526) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 8117513223126915891208) (lf 16040911047) (lf 16040911047)) (node (lf 3391789) (lf 120960372670546) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 9002893911361545863218) (lf 1204359)) (node (lf 1368227) (lf 1080980469741125716) (lf 1368227) (lf 1368227)) (node (lf 180325276237832) (lf 8855419045659984740416) (lf 180325276237832) (lf 180325276237832)) (node (lf 16040943787) (lf 1062926485121433612) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 3277173) (lf 990910679236706384) (lf 13624500363)) (node (lf 1433647) (lf 864776894657298456) (lf 1433647) (lf 1433647)) (node (lf 7583965263) (lf 122607894986788) (lf 7583965263) (lf 7583965263)) (node (lf 8389566565) (lf 7674647256766074994708) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161240211) (lf 116561319460888) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 1080949679992438812) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834406036) (lf 882810542673657912) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68726792364093) (lf 846777889042399268) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736280076) (lf 119859854393388) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311917) (lf 954863182198259756) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827023) (lf 801715503818375176) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 103366038880306) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 3162443) (lf 9002893914660080746552) (lf 2483200005)) (node (lf 127005875364007) (lf 1134986279256260624) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906513099) (lf 860288693024784392) (lf 15906513099) (lf 15906513099)) (node (lf 139104396091621) (lf 129751768203276) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10537279629) (lf 89619861889040) (lf 10537279629) (lf 10537279629)) (node (lf 8781505959233624260750) (lf 100059182366744) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020455122562727954) (lf 129757338239012) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023667) (lf 972885281584218132) (lf 2023667) (lf 2023667))) (node (node (lf 954848892909928580) (lf 837759151358033948) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339772715033) (lf 7822347314543632957468) (lf 31339772715033) (lf 31339772715033)) (node (lf 9076798002144061571222) (lf 122610043617348) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224522429) (lf 118760543928356) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6936696433977169445004) (lf 1080971124630487086) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 532543) (lf 1135020364117164076) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 107761266884616) (lf 1892547) (lf 1892547)) (node (lf 3408153) (lf 108864268189756) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 972886383780216892) (lf 11208351879)) (node (lf 12416524455) (lf 927820693310373904) (lf 12416524455) (lf 12416524455)) (node (lf 15906414733) (lf 1004413776973873164) (lf 15906414733) (lf 15906414733)) (node (lf 16040911055) (lf 765693303332306964) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892968591) (lf 878301992559493136) (lf 13892968591) (lf 13892968591)) (node (lf 3825623061) (lf 954865381221548056) (lf 3825623061) (lf 3825623061)) (node (lf 51132995625029) (lf 1099000916034355242) (lf 51132995625029) (lf 51132995625029)) (node (lf 17248985305) (lf 765703198936973348) (lf 17248985305) (lf 17248985305))) (node (node (lf 10330320810210796666888) (lf 107213658357800) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 94905178124558541550665770) (lf 954855485616783400) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 120410684874907) (lf 1098992671106433104) (lf 120410684874907) (lf 120410684874907)) (node (lf 974959) (lf 103365233573926) (lf 974959) (lf 974959))) (node (node (lf 1319055) (lf 878307492936286266) (lf 1319055) (lf 1319055)) (node (lf 869299194305118368) (lf 7822284274044454305838) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 2007269) (lf 8707691939896383438856) (lf 2007269) (lf 2007269)) (node (lf 3227941) (lf 120959567364166) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79174032212100) (lf 3228003) (lf 8117513256112264724548) (lf 79174032212100)) (node (lf 1053937981793255562) (lf 7896071233846752313360) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131405666967751) (lf 1004413777510744084) (lf 131405666967751) (lf 131405666967751)) (node (lf 1990771) (lf 9002776801278559600660) (lf 1990771) (lf 1990771))) (node (node (lf 114909770817673) (lf 107212852920344) (lf 114909770817673) (lf 114909770817673)) (node (lf 7852236821) (lf 1135026961187029016) (lf 7852236821) (lf 7852236821)) (node (lf 134705007206611) (lf 16376389748) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980599019) (lf 13153894436) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698127515) (lf 1134999476013858856) (lf 14698127515) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 7822284270745919422504) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369885) (lf 8707493781512778776584) (lf 8389369885) (lf 8389369885)) (node (lf 1827007) (lf 14496907306) (lf 1827007) (lf 1827007))) (node (node (lf 4362346525) (lf 981891934036115520) (lf 4362346525) (lf 4362346525)) (node (lf 14295801989) (lf 8855392018564662329398) (lf 14295801989) (lf 14295801989)) (node (lf 15503777959) (lf 9003001974662858768392) (lf 15503777959) (lf 15503777959)) (node (lf 3408175) (lf 16376332404) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335435) (lf 3473729) (lf 9002947954557074407474) (lf 1335435)) (node (lf 3020201989) (lf 1135024766928781398) (lf 3020201989) (lf 3020201989)) (node (lf 12175328513094792527882) (lf 9298140911126400680014) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9224444023324234301610) (lf 6789167508031340363788) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 24740152582149) (lf 3187075) (lf 1098997070428012626) (lf 24740152582149)) (node (lf 11142328850567594852390) (lf 1134992876326060056) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 663569) (lf 122608700391460) (lf 663569) (lf 663569)) (node (lf 16443662549) (lf 7674674278363839266836) (lf 16443662549) (lf 16443662549))) (node (node (lf 1946329107) (lf 131952334995480) (lf 1946329107) (lf 1946329107)) (node (lf 135801968320663) (lf 8855220867485170778140) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 1004413779926663224) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672121417788) (lf 936849882931986468) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914386186389) (lf 138551552344108) (lf 103914386186389) (lf 103914386186389)) (node (lf 8389107741) (lf 864793387331960876) (lf 8389107741) (lf 8389107741)) (node (lf 1585337443753263136) (lf 1098953083654012936) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3260681) (lf 134152364916786) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000343173) (lf 3342667) (lf 972888582535069752) (lf 10000343173)) (node (lf 8486322021408760414342) (lf 8855139796094808195088) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13624713357) (lf 1004418174752014344) (lf 13624713357) (lf 13624713357)) (node (lf 1135039063399416036) (lf 972878683977482252) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1140973579) (lf 107212047581200) (lf 1140973579) (lf 1140973579)) (node (lf 7718002739) (lf 117653515894808) (lf 7718002739) (lf 7718002739)) (node (lf 133605361361107) (lf 860285396503117862) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880279) (lf 8117459186528457113620) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838675991) (lf 927848736091652124) (lf 5838675991) (lf 5838675991)) (node (lf 35737953443865) (lf 7896161312436369653788) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564376788) (lf 118760544919622) (lf 14564376788) (lf 14564376788)) (node (lf 139104127525053) (lf 118761215098916) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8117414155484147122316) (lf 878304194132918326) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581247) (lf 1080981565829988396) (lf 1581247) (lf 1581247)) (node (lf 1925283) (lf 14496628744) (lf 1925283) (lf 1925283)) (node (lf 3375389) (lf 129754989428796) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 972891881338437692) (lf 13356032135)) (node (lf 1400875) (lf 1080943082922672144) (lf 1400875) (lf 1400875)) (node (lf 1062963874826322060) (lf 1099000914021089292) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1974385) (lf 846758097832935444) (lf 1974385) (lf 1974385))) (node (node (lf 44531361882121) (lf 878307490117713936) (lf 44531361882121) (lf 44531361882121)) (node (lf 7852236851) (lf 981890277923356696) (lf 7852236851) (lf 7852236851)) (node (lf 46734814781461) (lf 12819333180) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443449529) (lf 118758396182564) (lf 16443449529) (lf 16443449529))) (node (node (lf 10330428900450345582600) (lf 878301994170105896) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 103916399648923) (lf 1134999473395957800) (lf 103916399648923) (lf 103916399648923)) (node (lf 8191345281055680184474) (lf 1099000918718709842) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105583) (lf 134151559610406) (lf 2105583) (lf 2105583))) (node (node (lf 1269903) (lf 963872585778118714) (lf 1269903) (lf 1269903)) (node (lf 1153027620231119008) (lf 9298023799943902789678) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443547845) (lf 7674692286165279014920) (lf 16443547845) (lf 16443547845)) (node (lf 3162407) (lf 14497169482) (lf 3162407) (lf 3162407)))) (node (node (node (lf 92368641532036) (lf 3244397) (lf 9003002007648207601732) (lf 92368641532036)) (node (lf 24741897609229) (lf 7822347307946563190800) (lf 24741897609229) (lf 24741897609229)) (node (lf 113813078204559) (lf 1062972117538930708) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 107762072190996) (lf 16577896691) (lf 16577896691))) (node (node (lf 936836693155233932) (lf 13086588952) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1499191) (lf 7600815248872875294748) (lf 1499191) (lf 1499191)) (node (lf 134704470319253) (lf 882810542271004722) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846315707) (lf 14093533220) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111115) (lf 100066497314860) (lf 14698111115) (lf 14698111115)) (node (lf 35738222026781) (lf 9298086847040151207976) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053766869) (lf 81372987424776) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067521) (lf 6936777505910978658346) (lf 8658067521) (lf 8658067521))) (node (node (lf 270361) (lf 1135014321366990912) (lf 270361) (lf 270361)) (node (lf 6912925767) (lf 8043735281518988918842) (lf 6912925767) (lf 6912925767)) (node (lf 1876137) (lf 7231790286609372577804) (lf 1876137) (lf 1876137)) (node (lf 3326259) (lf 6936804531906789441586) (lf 3326259) (lf 3326259)))))))
set_option maxRecDepth 524288 in
private def p35028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x85c11c440987d6102229dc5950a7514e62ca85388a6f165429b432187860c82192c3c30649431e1e090c685a3086c16842cb84360b2a167c21b059d09ee10c827a88170fac205440787d6101a201c3eb080510161f5840489a30fbc26845338b2a14ca29ac5950a690f661df83d887b70efc1ed43d7877e0f5a864c64f219115962c985648ac3164c2b0455f8b26157a2b1c5930ac546fe1f591e4a32f08648cb45c58b8a46fa8b8c20922e1441e2ca9106a263086c89851178786445a879c21721e547ce05b9172a3e305648f7c86b0f7322743dc42b3847208fc2f882b2a3db07b43bc47cd8f9a07423f3c89d0fcd47ae023812e900b227440247e5a2be1f928f4c20907b9479e3bc82ad03dd479602f85f70815478e06980cf004d47862db801b0479477e3c2859ca3bb3a2c7de81891c69476e8ed84e109ba3ada8edcecb09d241d2267c3ef099d47662ba91c2a3af0f1406590f6a3ab059c0ca507789c241da8e9c1f923a321cc0ca87c9904a1f228e1c2052385473e0b786f3239b12c42a551cb8df60dc21fcc04107f14726326864b0b8d471e0fc85750b39428601f8074a0ff3b5483f84df214147163ae87650e81133e3478119099d470e3c2859d2282430a2a4c169096215228e0c3ed0c3a171a8dfc5b7003608fa1b9c3c106e546f60298074a377043c26851b98026006c03a51b79e86135c79851b580a608fa8d9c5f50be21de28d8c28f1c0546be1f7810f099d46b637d8372a26f1e2489b51ab8f160f6a8d4c3ef099d469e2fe865122cd469601f807aa3470c9c0a3807aa3430fac2f58406a1d3085c2f6823a8feb43a43fa519f81820a8a8cec207074e163c8cc437587820dd28cdc3c10df60dd28ccc1750379465e30e809704f10ad61e282b4a32b0efc10483d6a327387471682851c6d4646158918f8cb219542e3518d8426020c13547e9850e1fa28c5c77b0e391e6e1f2860b0f36461a8c4c0352309461e109808704d546162e583f28fd3172c30483e10426020c01a826b0fd20fca416c865105937de6f78df709ba379a8c1c5b30b6a1c1a865c5f7219546060948194a2ff17542f69154a2fb128c3c0917b8c8e45e64369177911e223433451758c8e0ef406082a09113228c4528888a2e7032c07f5171875245be3c583dc879f1df41db8205072e0f3a8b6c6470c4e199a8b5c7810946167a8b4c20b07b9448e0419122a1c717248715167a2aa1e1c3bc41038da21b8c3bc40fd8206075c07e5165819a03ea840d1650ba2173484051659e66172479a51638232134a186c3bb061944fe1db913ea2c320648afc8b10fe945762cf819322b721a48acc8a50f81455e8748840a2ab1bdc37a85c6a2a7082c0658100a2a3185432e423d842e08f2865c21721950f7e1df878f068a0f7a8a7c3bf07bd453637c85870e8d452e0b4854ca293191c11382a28913165c06b8488a28f1bf425f8560a28b081489f91438b3e4506410886f90e221ba89fc20507a144f61dd82270c8e0a8c0e6830ea2771bcc0b78358a2730f0438191378c961de289ac59307821c143bc51338d4a1d12898c68f02320b320e0c0cb041603e20dfc1bf03a6070243ec5a710fa18ba897c6510ce944b602181af025d44ae37d8778a2531e243a0512790fe1f5a892c7110c5d448e01480df014921f643e889f10e9448606d8076a23f1824143862ca23b02ec0ce81a503dd446e1b181ee905320a443fc89b10fd44560d580f101751fa688a87e8a233113c71f50499e420b8c82451178d8e052c1924837906e445644f8826a22700540068076a22320dc44f87d4a21f005400680f300ed44362e7803909d20fca885c6710cda1de2884c68d0e0a0b3a883c6c7029614da882c1f903a216743e588b110cd440e0549101906e227c3d050ff8d921b543bc50fd894a43ee3278674a1f3075c0ea82b50eda0c9a87bc651056904e637c8560826704e4007813280ff023405d407d80fe002c03e50f58d9e1b843bc50f38bda095c18b805b047d43c6085812ea1df181c31750ed8b8e197434087788217042c08481ee8913196c24450eb878a0aca3a5c5970cb612323a4c7490eb61d2a85ac21b21691f8e2cb84888f3b1e743f1483d907a1fa2874c8b1110d439e44f8836a1cb227c3f450e38e2618ba426c0bb003a04ba3cbc7971099438641c889b10951e6e20f879b0fd5437e3178837107b227c43e42af878a0aba3cdc79b1079437628390da8fbf227c3ef50db87d20fe286cc0e921af21b43d7c88f0f5d43560a28149004d434e0a38143004d0f761df83dca1a31be40bb8560a19f030407350cd8baa19d2865c05f047d43262c984a508461222863c3a304120f72862c80b11622282861c3b7079d430608682cca17f01c40398026a17b38741468f7aa177380c78282871dc542e61468e38a16f2ea41c18bf8a16b043434282cca16707540ee81bca163075c0ef81bc8447083c111502d842e16d41628240a013402481690b11e5e0b548095009a0120bac16982e71e2942b685682eb05ce3c1a858c2d905de3c2a857cef505c63e5a816d02d2013402416f82f51e11402679282db201142b677982f51f6540b678b8fff05c640b2855c05700b607ba6b4c043026d00ae0158d69005200b46fc4d69805635e40198d68805700ac01880371ad542a614782851c39429e142828b1dc5) (ReplayFast.packedGroup 6 0x4b7603587b2a5b705d48cd52d982e204ac0dd52d78b4247bc0af52c18c8e0304433886d22be1ebc44691752582039296ac75d0eca1d1a969c7a711054b461308f6ea59f1afc3bc52cd8c9211b2965c6ff06e61a263448778a5930824963c79107b94b16324826aa58708248cc52c1850e199a95fc03501514af602a8076a5771c0c1ba52b987321dfc86152b78182039295ac5770efa167a959c76706e94ac60b392af8de20d6a956c61304e94aae3bf92a9a1861c7c953c88510354a9641a886ca54708b419381e521ed4a863c49234a53f09841ad44c1a192108c06a80d10abe1304013529d90ae149294dc06901cd4a660bb9252a45348a43335297915621bc2cc5295840601a4949c5a123de0572948c0b9025a06e2904c781241245aa947c41b08d94a36050928ca4c30abc15a865504f11eb63dc87ac81d301a493080e8a51b030413080e522ea4a2e8af87a8a5134a1491e5287a1a60c9a942c82110de1682941c0c508dd4a0625185a0a4ff15dc91c527d8e0a15920b1c163032948e60fc84a3014245ac91c886d03961ebc072527b87fa1ad40a08524a4f3128c8a152318c8a48c293bc0c12483430c92080e4858f1bfc163527581920402163c179058e0dda939c8930ccd49c63dc8158a4df06042b148ad8f9222b2936c0cd020149ae0b786f306b5389e713828d1f2549a60cb920f01c9499e409886f0b39499632780cd21fa03fc22287e2a4c7039c930c7af10da168292fd2090b3d49762f6823ca4b717ac242525982ee158a92bc64508d94956377854ca4a7108c2b15127a24e18ba91cc1f9247148ee91d846ca4a3109c04c524f88461222912c6f11162191c130888722be202c912826aa49b033405b80fea497224433452498846491e0c087050ac519ae3b685388ccb19ac3a88664a48b07e42cf52438f06430a920c7b1104148fe06590eaa47b1e14861523b8836118a354c63d0d521d0291cd16b246f456c0cb52358c7643f2919c0cb2431450e3c29143218548c6061846ca45f0334864522d82ce065a915c64507fa11ba449c82311251ede8ac87b6a45348742d047bd8f7a2082913c3fd082d48960e5835aa44747e403c522182d21bbc8e6521f8b3e48764378890a43721043d452198ca243aa90bc65b21d5485632482a2a42717b48da47b381ce1ecc334521181d2483e3d787c4a41b1e5c415520b8dde152a904c71f240f22144345205a1ae039a901c0b7037148062818132a3ff1e6443351fd80ce028407451fb8412453a8fcc04f00a207ba3e8c0090fa1436625190d922d547de0e88878a3cf039433387b38f66224a8d8c64f0915469e00a8074a347030c073519f9dee173c78351918efa15dc2ce5185911a199a8bfc651056145b640a8872a2bb097c1ad514582321a3c16751378d6a0c3a899c00b002e04da892c09b01f9448e1e291a6a23b0f148f3511580864472159c217056543e61e191a2916b0f148c848b383f24572458c77b22d922be2e49124914b0edc8a248a3841247ca44fc6f7226d1e6e043879a913b0a2c8d8489b877a467a44bc21722fd223e1f0918490e30a1c891486583b243e2430c03d22290f463c3913285430edc1e8426b877a0a82109c21304d509a61098268904b0804867430f87760c3a115c211045508a6108822885470ef4151429d877a0a7220fc3e5083d0c2e1dd830a86130eec184435787720d5a152c3bd05490a7e1de829e8583085416043cd876e0f321e5c3b707950f261db83c887e70f841f944b587ce12d23e5c8250f95208e4128822902b209440a47b3904a1eca0e8c87103a11f1e43887c6908f21c4423481790e221823d8c8710f611ef643887bc8fbb205c3ee47a7902e1e9a3ffc8170ffd002643280088f4b21943d2488d911e2232422c88f108920d644788348ff7223c3fd47f3911e1fca428c89d10a1200644e880090af227442b4833913a20ca442c8a51145217e452885e901b229440647ef914a1fba43bc8b110ed1e66458879890bb22c442e48539162214a420c8b11081202e458880a900722c4401487b910a225a404c8851011218e44d88629073226c41c47a391361e8a3e9c89f0fa5212644f88488eb322d43ac487991661d6243bc8af0eb1169e43c85a690eb21dc2d347d390ea169a3e8c87b0b4d07463e881d08f9f1f3c0e847cb8fa607423ccc7cb03a100263cc80088f2b1e5400447938f2600223e0c1f90b3e21a445287c102ce065445186f10e3a219c458880b05ca0d621aac3b906a90d661dc835886b70ee41ad442187ca108225bc3e7096d477e10291dea3970f048e543f987d20fe209cc593027146ae1df91aaa36b085c8da51c1843247028d6c3c12359467605b919ca3770fbc8dd516b840645aa89fc785227d461e3059186a3eb082c8b951638d1e458a886c3e12219442610d9108a2770ee489d51478b26451a87bc3c521ed47962ec90dca1a3161c86842b1878a0ac215bc3c5056d12362cb848c84e708641394277843209da13ac21904e915762c9855c88630fb421850c184364302243c597090d12162cb84848917165c245432387860c8a193c3c3064d0ca61e1832889970fbc265437787820dda1b8c3c106e10dbe1e0836e847f085c11f423b842e08ea120c217048109e610c82788593086c16442cd84360b32269c3ef09a513361f784cc8473)) (q (ReplayFast.packedGroup 6 0xf148748257287632bc63882e119f132be17694449943175c28290da9883310465083c318ca0f14874825705de336a650cc6507860f142f68241001643a412c942d1942510c64e91e5195d31061e18c65078a17b4120800b188247946b180170016311e28881349883310463283c3078a43a412b8c9d1a2e34e485a82d519fd310663283c3078a17b41208017001643a412c8d3f188e04d42848c409a7f50b469f840f1a8534fe1e183c50bda090400b800b285a103c69f85090269511616a943b18d9510e2078c2c99230b5ca1d8c9084274394109542987820f0c1e28275285209caa20c1b3026150fe079936089ff1a0c08784ff235150f60058017026950ee1e083c3078a50e616582c90b6a50de00b8240a86b020c052543387820f14a18c61d012e09eaa17c60b083d50b61e183c5285717dc02f8240a85316cc00a8240a84f1f543ed87d721ce1e9443f841f014a126c316541d810a5072a12c527284701542045421810e182c210541f905a0fcaa0ec7db0f4a02a2a0dc457037150661e083c3282f046434782d0a82b011c8f254138f460292a08c4a9020150261e083c52811503e1e083c52559321625580fe98cb31946424cc78d0a0b2a661c083015132fe00e813498cb319465f82d505c6330c36e8cc68f471e8c3eb53f787820efc9fb8132a61b011c986540d8bb2436a6b4c1b11ad1502e34187390d5550260468272a80f149c8d754058a4e500e2f58408a803043c09a53ff8bbe14141fc4c6587820f0c16593530d0a319417c8cc6a7fb1c240c283aea7f7011c86d53f98bb20fe29fbc6a5075d4fd61e183c527e7014c11c51b1895246c29f8c3b90de221da920c20124814fbe2da840727d54fb610c821705614fae263853a8d131a3434453e98de21c7a9f3ce9f208a0be478f53e58c8e128433452cd818a4b329f1c56b0dde1df40fc92b5073e4d329afc20301864d7c2d04859816e081c0de484581862164429884510ce11bc3a893d2a7c306043828560a7bf1e1c35286e8a69f1df49a753dd818e032401353db8de20d629ecc6c506514f5e3be856b0b3d4f563c293d2a5df080c24c92eea7a7080c24f85a0a7a3082c9e7c34927894f3615a92610ebe431a958c3a104c24ac29e5c577032d4f26402880ea78f2acc3138ab08e43481c39053c58f1e453a9e1c88d0f892cee24e8491167548de0fc81690ada48dc2ce53c19c560a347794e01831a063c70053bf9e023fd41468e32a77b189c39053bb829614ea9dcc56b153d4ede377925e973307fc0ae4117827a04fc5cc4113822e044c0f753b5808201ea9d9c4b90a654ec60de919902e609e29d7c00d002a01ea949c1ff25254eb60fe83930efe0cec1e653ab878205d40f753a982ea0dd29d3c1770852158a9d2c75b0dfe1c0c86685c6a5c701a497153a383be0fec23f8521095e157a9d0c58b252205c4013539f8f02189c377856b0e3d4e7611682b6a60309dc3299300a73702dc07e53998cb6035c245539784fe32329cac17324a3034492853939dea38b413f8f6ea67f050499f539186fa4e3e130926aa71b069c085538ba6a640229c4c35b270e430a91ec26106fa1bcc0b7923d06b64e1e406881aa70b02349c1c61304ed45868b0826aa5b70e9c96d5381840a48f29bfc17523594df60508e02a4df10ac0c0926f06e94dee06181f509324bb695a8795a1ae039215fc78104064bb211ac0d3046a0ad215ec2bf057a1e543cb84b6a5c34b8407253798406498a9bbc4b90a6d48469088190a6eb04fc8ff85a0a6c74d8c0bd82c8a687196c9a15373855e0794194537180d205729b1d13126c60b2a9b7c61b04f14db60e4835aa6d704840f98194a6d31bbc38f536785c637129b2c2cf22121a3c2b053638d1a15829b0c03f00ed4d7e236935d908a21b20b8c171025606e29adc2bb1f294d6615d913aa6af0aec1ac53558ae607fc9a75353821a0b229a8c14b0a714d3e2ce934da40e1c729a5c4d30a354d266e1840f1fb1497e3be925ea68f478c15a534587de0fb42af534381ae0ad29a0c15d039a039a99fc6b506194c4609e849f26214cf62449197242d10ae215817f0ac54cee01f80772673005c09747b78f6e064299bc77b03ea189c05091e6a53b4a7442153358f5a0552999c17b03dd486e90d80e6a663158c0ef87e2a65f0d0c8a7875d0ebe4c7a904c8ad032d461631384a30efa45ac904886d0eaa4612996c645251d4cae021807ea653010c05d47c18aee1f02993c06724094c961dc880b0f320d6409d82b906494c8e0b4854aa63b08b415882af0eda4c72990c4350ac94c7e11682b5263b0794193531b8fce094298cc5f700be102298bc227065e3d5290bc0d7242d4c563d3882ea627084c02480090fd5058e08f8162a6230cc494a479390721e4a987c41320454c362eb92fca61702dc8b252cb87824b2a984c03f23f2009a983c1df02014c161ca92f2a6071ee440e82a0a60318743f152ff8be61022929c6f924a54bf628890daa28708148a152fb821a04d2937c27704e6187493752f98246064a97bc85f10d14bd603380e6a5e7430c0cb92f18f8e2082977c0c301c94bb632280c323cd4bae11a82c3004d4ba63c89168a5cf05c40b990bea55f059c95747f58fea199a972c17102e6009a957c38d255d4b8e09e815ca2df082c8b752e18f5e1f3a96fc225064d) (q (ReplayFast.packedGroup 6 0xb32a83c207036d541609f9292aa07015420355018cb6534aa7fc47729a553f65bd83a115f953ee10380f8a9f32d7c57c839916a54b5e0ff92d6a74b1d9c9d2537583fe4dd2975c21b25d503a60fd80e8a3fb07d48fe457b89ae15ea8e7c569239d1f2604187c8a8171724a054d39807234e29dbc56b276d211624a8844a6bf12649af53bd8ef64ef215fc49b057d4f2e0fc93caa6ab1df49aa52e383f64b8a937c70524dd48961c59224a4ef080493b5295893e4a52932c4ab24c91f061c387c0a9b3179ca6c54cd822a5332a60c203298152d62b694b499ff00cc67f4be389b62f8a895c3c1225553de01a83f2a1df172c87752918b164a42354c5890d5149fe1d0927ea457124c9155279840649e2910c56f244115262b78548a2930ef48a44269850e09a25ffc4f717fd501e3c8914e8463051c118530b894e4c2a1fcc5df07f1326601d8c98a7d71afc9f553a789e6501a95cc585274d4ad60fb92b8a53307e495a52538b06494a8c4c58525310f861f09188a9eb1e141e551b1819a46c2868c59321a153ce0e981df01fd53c6248898aa9df086c10c94ed875a53ae1da817506ed09a6041860904d153a69308272a9cf109c0688486a9cb00fc09a53518d8e4d42a71c5e70bd21de2a70c59f26ba11baa6fc1770ac12a0624f8491150141b60368337173137a63b687670d2247226f2cde5082610448364de59bd210346f254dd83ba07540dc53ef802e05149f754db8c2a10c2a6cc60d0baa171a541c49f093a124454154d784b601f2a6ac58b0b0a1342a69c5ef080d534602c81ee846308c41934471818a192423854cf9fca36fc06f8e32a037406c74c82db1ccd406e17982dd1e253b0610380c903dd3a5e74b82e105f2407a74bcec905c63a5a74ace9505c60b847604e959d2a0be480d4c339882091c61954cd83c60784a65c689059d246e2cb80cd03dd246648c891b0b8d218e0fb820103fa28aa2bdc543191215ec431884aa99315d476854c7a98e04a40908adaa98f2a5c0928b2e9b93366c6e482db1bc15316258856f1d99530e32985c6914712ac45154c18182128ca5fc79522d54c160fc8785260922963c288a4a97b189c3bd8666a917030c24d864508dd18b6687860708ce522c31654bb811a09e2a5cc75f0ece1d02999c59326654c2e103930aa96f08241ed54b582d252ba8e7d1cf29674bdc2cd54b183f20652a57c1f9032d52b60f681db1909335e6a7946919ad52ae17c82e519252f8e0828be2a9531a0c2694cb5989e062c65a54a788a232a28dfcc1b09322a1a672c35d21d532f62ca859719ca46fc65e54a5874e1d12a51c1af2651528635283b4a93f023413b549d80a64ed2a4dc3110595315e0d9813298a33144a348c56a1b3080c86c549982b2525e3de83cc9a9b35342a18d5c8f930a0c0c780a88eb31f243ac5495803a04da66ac28d04fe3352a21c5932885524e086812ea62b4c5405454918366164c2879464a91f184c13c548d840a1e14150914123bd522e32f84aca91312640619378a90f16542cb8cc5237e3502a42c03f04aa5122a41c5950b26511aa40c2e31a1551fe023947d8bba436aa3dc6130c7d51e63c09228a8ef48743334c898a863222a3ac68528e704341674d638d0a358aa38c28719864c544474b398b26165c2348543167151be09f81ff0efa51b68f8859c9057181c4258797107220ac2108001111d440e8818420a8d716d4166544589fa5112457c287115d51a62c9859728cf025c30e8430a8cb1cf42c854638d0a0b3aa30c0150175517e2ca853ea8bb0d741d6545b8b2a164c8b1545986ba0eaa68bc03b1a2d515e023850702694ee69dc856d0aee2bda962c0c52589515631d84aca8a716545755161818a19248b05451a2ee0a82a27c781094645e48b5544d8f060f2a8bbd177103d512e06d84aca54f4a9c38e544980a601eaa23c10f09a551162ca8593021e13328b1c3ef22c5510e39f81b30b2150b602a8404a84f2d142b58b40a5531dfc37792a8a7734ee454d43f989f60fe2895c789225508a60268228a83f17b465c4d9784fe36ba6bccd9705c60b946bc4d979b020be46cb5419810a181ca13541386ba465aa05c7110d354eee1ae831105914bce37c855ca3cb021405250df8d7614fa6b1c35d059d343e0428607083d33e63048287231932e6188823e99671bec3a14cab86220b32652c6c727753276042860721be107a64cc033005a35ca640d20d07e531b6646877718d931c60fb92f298db32046388c6d05f2343a640cc7105c60b846404c71993231c46364c89820e3222638c2d50dba31c264cc2e105da1b7467c4c898cfa12da630c5db0d553136304862e97ff176ca05488190f622025f1c543096d1e763ce882e8eef358c626941907820f0c1e283bf05924d4c165801d0b761a1413d8c8919320eb46558c9d18c2137c3b583c10eee1d8c1e283bf075606d48688cb30a361d042228ca50a862ffc5f182611771326665c8c6105ee32626b1cd3f18d60be48f28d430dce358a8f2c3c107860bb48f24d179a2e088a8f2ccc71a59350e1e083c3198d34fe1e083c326a5348e26e8d229a73137c1f94d17a83e1f6a67fc28d044522be30488ae995f02142a184209923504c1114c658fd61e94661479b88d21e6a620cc6507860f148748257188232bc64a8c9118c132be6208c650786) (ReplayFast.packedGroup 6 0x579428c565783be0ddab2ac219043627d4aae89d4ac3f0754b0f53558de20e2c9aa50c5a18a4fa2b29c015080d56ce2ba95b2aca304ec194564f8ada05a4882564d8afa4f82b25c61704e95926028814cac8f04840928b22ac8b45c447b56438ece1d7c3a184590e8957ce2c095f2ac83026c0e053738432085c10d9372ac7f1cec355563d8bce540ab1cc49107fa58e42d0563b8bce180aae4c3790aea048c0fd8069093e166cafe886903925722b1cd35d2505295e24f8a56ac6f0064203529d818a124494e4e979d2e35e42088e629b9707dc6e556318ece1d7cb185635842e0972262c4c50d2158ce10184990b4158c62b39616ab8315ccae0562f8f7e21748a543cd8b6a16ec32e415982420e440f983cd103a20843dc87c702b147463c2833b23a158b6b16858d040e12ac05b863b2a3e1194a798511037158b625580b70b1e18ec23293f901f958ae1c88930ac5318ec22d562787220dec5855625864a0c8c0a3823cac4705f413b46a18d42547e3b3875f2a3d51b63be946ca3e31df4090857723e158860f2810082e302dc2c580fd01fe53cc0b881b9007e4f72b0fc1e501fd547e31d951eac231d9c3b682c52c220ca2b0ec4ab01f947461c891d0ac3712ec29b561983a60f72b0bc63b0e8122b62bc88acac2b077409c561382ce0e148c0546d83fe04942b9946cac2307741bb560f840e033405b84a701fd583625f84230ab9582e247939aac13010c09756078c1a18fab02c58b037d580e10b821b064555ae30b949ea3e307cc2ce886b10d21ee48ac8159aad605628e8c1ff024247c42ba91c703924742a61c6572985580629f86e8abff0184a8855fd8aea048c2cd95fba3de055aafcceb71d7a103c6c655f7866a2e72a4cc33b293157d61cf8b0cabe712fca6f549983fa5262acac32d2b2957c61a3825cabd314f4af45537827a07fc1989536abdf1a7c37455ed845a0d1cabd549982420e44a4c55eb86622e52af4c4bb029314dc2998149080d579e1f783eb0a65579610d83ef0d1e171a997c33114a121961a1932f045a2192af1c1c708dd578647e88ff0b8d577e01e807aabbb0bdc7a451f183fe048c8f891c6abb71a3c28c55d98432085ca8755d7aa2e2af40948a90abab435429c55d3a2e204caae8c699025213aa52bc49114ad367e6cf859aab3f14e4acf8532ab9f024413b55cd824a2c02836c13d20d9572e0ff813d2b6557268ac94b0ab8f031494ec141253957163778169115b1c744568194ab871bc41ab529d87fa1ad494e55c18726477aadfc13d2b7b1df494955bb824606622c3c58724b156e61ae8274ab6f1ec440955b5a2b6166aad9d1f10b3556c60a58328ab5f04841cf92990aee21ac43487b922b2055c0e494b0ab5b0e7cab447218aee4a641cf8720aa7354e493055ab824204945a155178242545a8e9d1d30b3d3a5e74b8f411cca0b947884d9fa2b652ba6bccd791b3d56a602a8486a53b4a7423755a78962148aad2c5770732477aad1c4972b4307fca3c559f828a1342acec1dd065148b60fc83892459566e2b1855d02f646a2accc38f2a591ede09e81210f6d565e3c085a09d2b1e042cc4e639d2a398a3dbc1f30f6e0562acac3912a59564e1cd8b32ab2355040f7558f80760fcaac6c0b521a5562e320958983fe561e24e9478ab0b1e14949549783fa04841c8949702b5560e08a81eeaaff0334abf55818f021274949557f8116023c48d852b090d55f60c0817909a155ee0a58326aaf3140c62b55778ace166aabad4e52ae7005c03b446b883611aaab8d14f04120ecaab7c7670ebe0e9c3a3556da1ae038a114c5e50451554e250849314ad50d68188dd3081e40e291dc86f108e16642d08567038e48ea9e5c1152aa548265a9839115f1372e1c883cc8f4700cc3d19434814f00cc05387a38f46088a6c8c16924124da26bccd791b220b846e55111aaaa158a3acc4912531066e8888420833306640e1819a838b00dc111415f8eb24f2a0adc15f038a056aab5c1c9032955a62bb929922b6066a3e0c77d0f81559e20380d3055d5406aad805f2a0155960bc90beaac73d041788e649e77016c11f4f0f8dce4efa579caf307fa2b9a731cf3b1cc60b94787554981165522ab0c0510a75557e2c18740aabb06041bb555b80be08f2aacc4911811555e3b387730ebe1db4879911caa73033ca9c4d9f9af2367aaa0c1df2a820abaaaac18102ee0eca295c05d0a561022aa9c35f059d549e1029526aaa307f4a93c4912a4d553e0298051065155360ff85a0a8c3002ca30554b86762d4a78dcf191e36366276dc2e51db555260d180baaa47010ca915547827a4a4a429cd9b1e62103c79b483187fa489c29288531061551623b954380be468278dc40f1e3554f6a9e8b54a54b4a942d0554186c60254930553f86c609e2a9ec3fd16b154ee0368b52aa7302341575537824254d68f885a0aa670ff42925531824a0562a97c15903920642a96c2052a4d54ae0d78132aa53079407c51dfa3be4504a7a55278f0a4a14a7a55258416453aa91c1af1099548600e80baaa3f16243a0551d8226134aa8dc22d064d54662c78136aa2f049458840ab8f4a4792053c0ab0002029aa8ac0552341544e24c8bb4aa23081c05b80f8aa1f032c157550d87262f1a5d2d50d07260dec5d2550d973e0e1c5d8550b83a6077c07c55098222)))) (q (q (ReplayFast.packedGroup 6 0x1e0c102849d25095cce35c86b70b8d1ef619f87bcae63191424d86668f67080406187830c8a126c3d95101a3ca440468747bd80ce2e643de913eae5f1e3ca92537183f64dc2940c78125015cb63c38740a503080c940572b87524ba2b94c4ab08c1493610384a924995c9e10395070e7e06e2824d049200d5c96298805d08115c8e35d8538a92f0ceca4b5721808a5032b8fc61108615c762f98778ae37103c7e844ffa1a21be427f8740ae334c6415a865b2cd95c5e9f6802723c6014c15a5715842e0adab89c011003201e2b88c3ed07d2118aa54c51d29521452b87c20121855bce32492cd2de60a8ab86c63f08c55c2e1f683e90b7a16bc31f845aa16f42dc1c7837b17415b86b708fcaac6f16e4b1b57098b6a599273fce7f1f9a3fec2748e8aae0f16a42d9863eae0b01e4027805509155c0e201840900b21f8a6c8c1f5074202846c857018c1e18fa249c645092619a2b7fc58d0e915bf62c48748adf7081494256f98ece1d6c33a56f78bfa17e48aa538986fa09843c186472dee09ac0e381cb27115bde3fb915f101a20641ad81c324855bd696292cd2de7211c3fe56f1a2c24e02939c78324e60f2ab6ac5eb0c055b263078102ad83062c0c78e7ca1770fac85d56978f021df460c523d840a48f2b0dc6212d9157ee0fd9696abe71afcb0d55ed8d7a57b2941c64925054fbe35f93ee99ff173467f557b8dfa57ca2c3c6f90b0d556e363957aa7d717dcaad537f828a4faa95cc70125710f9e1d3937e857b0f9c15e52dd89424b72260d3450981448e2fc9122aac30154ab05501ad82565a2f8c5f12a0154f6122953ca17b19b4b6a50bb8bde171a854c1ff2bf5391e007801700f5381e7038e469dcf42ecb5c90bd04fe38da711c5e70bb2180a710ce21051a0a1c7734e219c460a04704425184a21f9c40e4e07a152365c70382811c41365e1468d96addf004400c807aaddb179c32e56eba32e1172b74c5ef08fa540aa17c053233d3e4ea178b5c9cff3e4c74784e31cfd3e4e27384e51fa1389e7138f92a8ef19bc07e521f8f0251dc74a4f67819603e2770c5f10475198e33196ba9baf1e0490f86669b4f01b45704d9d9b4e3c8c7708d9c9b4f375c77082451b4d375e6eb82471ecd3b8612582491dc15ae685d8281217956ce0fc81232b65365e143828f1dc9364e6c98d969c4f389c77682871c25364e143828d1b2550be24b8b549f273e4c72a827f1e8d198e44986629d4f3a9c9214afd840a07e457e415d80da0572753c8932d71021e043942e9d435abc5d74d6d84fa35b23e8c04d0fa13a7674e8ea709ba3a82b73c24b1b415b9622a8740a33f17c411e5047a33e17442e98fd0a06740cc27484df208d40ce81b84e120655b8e7bb82811fe95b867fb84e91d115b7e6e18fd39b2a0a046d44fc39fa63f1c7e18db69fa73f4c7e1840d1b713f4e7e98dba9f8710442098fc2adbb3d546d982471de55b6e6df8f5b048e3c02b6ccfd51f96103c6df56cdad9a3f92b6bcfe905023dd2b6ac5e72da717543014f2dac424c1c080891b2cc90dfe1bf8f2cada3470c5a94d979ada0a046b54d779aee365c6ce4e278502389ab67c2a92cc55b366df84131f955a4e10d9692a24f0a34893568f8d1e5a3ab65c5d30f455b262e590809fa7103c7e956c79f463e942078db2a6934d247e756c39dfa0a347184f7b9ef65b0a853cf7105023bda7b9cef905023dca7bdd0a71ef609f478256c5850642a47bd56c39ede3efc1408ef4ad831e048bc567b83f259ea7c6d35d25993cb60b38c709c8f391c7c6827f1e595abeb578b1706fa2ca2766c76d0bde0524b36485b9d9a137475c4815902a216ab5fc1690ada52c2aacc49d2ab15af64f6890d2b4627ea510c9490ada2882b5dc78305415ae63c18666ad6f3a5490e8664a50b4a1489f54c98246532297cc1f325f15ad610292898f0a4a22b59c45901f5198e3c18662ad631e0c331889324855abe1ca837f17455636057958c8f4709fc3d15623a396588c8d656ad83aa079407d56ab823214628b6d29922da4abab54cf2105c2401ab53c57f0e815a961c99550ad4714ec4f956a1a28a3292b4fc04d0455431686292aead3b0e141c38b34ad371fec403569985e63b22b4bc1fd03e628eab4ac2050b415a4eac18026aadb55b42cf5691821a5822b47c11909a15a3678f82f520895a2eb32853aad1300f403b56878efa5382a97c1f3024254ba542c49115095a162be84d30a315a0e6cd84111e6d5a060878512acff453c0ea8326acfb587c194567b82ce367ab3cc3ed07d259de255845eab071dd43b981112b0555960be9564a54b4a9420b501fa03e0b6c7a0500d9e4e40341719060aceb04cc08d56738d0a0b32b38c0cd090d12f625e8536acdf08140fc81ff152d421683d8df1081e422a838c61704f537966f28ded20e2103c842566d8bde100aa94c1d52a514bc62d492f0abab579caea566b86f60e441c98b2aac430754b1056598d0a5962ab4c1f92ad14bc62d5865c9b9707dc1c88dcb25e20642b25c7670eda170434884c3004d022e045808903dd56463ba877305520aacac8511b8eea1dccb2595cf2235291e2488a46acd30454b33c35f0591599602c8406acc7185c13b566185764cfab2fc09503dd597690e8e94ab5b07e4ad650a5a14a0bbc7a3565b892227b2565c3fd15954c1e0e99306acb3) (ReplayFast.packedGroup 6 0x466c8e591ab02f20d141668ad10b6a089c11d8edc849b2af49e88aab0f1e05ac12f820b043a0934577952524660f7c1958ac915a2089c14a8ae5049e34a214ac20b24c909369e88aab043a027c54c839f02d6097c10583bf0c4e5cbc195834515a20a7c45487f3052a026c1268ac90196543c0e0805305650936113824c853f2b441958aab0c4e1dec04f8a99073e0bf40b5825f04160efc9f4871f26d22b5c3a986eb15da164c0c08377057244c4451927d1592089c18588070ff634a42118ae4849b191c31388a7114222a43f3915f0fe622341268d29052a52f40308ae50136123c8b2416b84160f7c0b542658f225492131c86f2b2d05ae04f8a9915a20994578878b02d62bbc974952506f20e941958ad702ce0aec1aa880f100a0a7c185822523ae2b241138262853f0994578878b02d62bbca92832b15a24ba41d28ad70576027c54c816706f20d544078805267e2bac2ca88110ff6244c48b86ad27a22aac1529123159105ae1328af1157a2b4404f8a9927a22aac1cd832f043a0c240b58757053e2b248b783a515ae059c1aa880f10221f9c3f9825305220184b20429f844e0a7c127c7e5049d0c263c5820b05760c2456b416b84ca2bc404f8a9902d6059c1878ad682d709945788abd27a22aac568820b065e027c54c839b077e0d5c56480cb22de0e9456b8355101e2014186830b02d60894aa043578c8e089cb4d829e861f1e2c1058309874a0f72132c26515790bf604f857715310996568826515de4f445558627013e2a641d0877b04160cbc10e82930fe21fb43f9880522be202c45492af15ae1e3c2bb871f0ea644f456483dd013e2a641d0877b0c4e15dc9b48aed0b26082c0998aab043a1c241df82fd2aaa228c1ae974a85fb027c54c83a10aee4ef2132d3d1157a2aac10e8aab15a20994564822721d23b62152c22706120c2c0e6875705490996255865101960ad4909915284c74f44555416b82760504a2981ee813f45c45788209279e2aac3c78abd229e0cac1ef8ad1218e2b5c8f4837905760c3c56486f1043a0efc1ab825f04c6099490b8ae50e1a0d649ac81cb0392070c0b0816b15da164c4518a33013e2bbc32882b129363bc204fc2bb122a1dec313864509465cc48f3888b1122221c04f8801100a211c9f882fd0612522c35886b30d2e1f42451c0cb2a1e43ac0f786591e751c368b88af104124f3c555878f157a453c19583df15a2431c56b91e906f20aec1878ac906ae097c90b8ae5043a20443f9888d0e1a2bbc3bd86270c8a5cc414a94bd1466026c24791728e1b1e3c8638ad704120f7c56882bb229e0cac409886f22e22bc49e78aab157a47a41bc830f1592485c572923314661df4b194357a2e22bc410493cf15561e3c55e914f06560f7c56890c715ae47a41bc82bb061e2b24378821d06ae203c4098811100221bc3f982fd05261c44310870d0c4e2bbcb9b88a3091e28cc101859e861f1bc41138261061e0d5c3ab88110ff60a7a9e4c39d23091fe63c79788861f0e2c37882610ff2072c0e6835b27920c3a9b6c2730122597a3fcc38b04c21bc414e87f90fee2014406936d061d5a6eb4d830aadcf09141238db2a66b5b9c7aa51fd867a019c0fd8121266a47f2bd5c6470f024b0694084a322f14a363c0928109464b02819c1f525193a768198e9caf5316cc2dd82cf2c495e9eb478ca4a607056c0fe9302af4b17ec2ff85c6ae3f1174b8f8464ae2b0a3c70250179d26405c1708eba9f1f0864b8a4f338ca21de2724c6bd064938867108f8f1e6609fc72440a98062062405440ab81561f6abd1c01d001a04babd0c78d0ce95e7e08594e4a99b0daca6655c78c92571ab60d6c11bf6063471647d184221f42bcec5950b2e05fabcdc7730ec219d2a4ec25929395e6633c84b6af2f2ac40908b02af2b15dc0fc934eaf274a048a096baa3330f9c0ba91990376010c97d53238ade4c8abc8c0c125c15e3e0ea914e90ab1aec299454b8e9e1d3425885230a96217c42a578d8d4e1a7c2e3578b878a19643bc417f8bd6100a0bdc17f02f55d8e01e976287af082c1eb5789868a52dabc3d7770b8e10b42b154df8d021a0ca6f5785830249f4267870506e55e0e2f5942282f705ec01357818ebe193cb1d825b0dd15dfe21187e2aefb077c2b2577b8df2159293ec18124f95de62c1855caeef1bf438085c6aeeb033424557738022008c0985495801a5252bb8c5e90d7e171abb7c7890ce95db602092bcaed7011c27e90daaed3011486d4c9d8d323272b48c1af2d215d9e0d89328aecb13e48dd5763811e009abb0c089011e1f8abafc24300f55d760878026aeb71e2c1ec57598c0e1082babc7810b3d5bce06296f2aeab1a7435194c2aea70f0c35e8778aea314c448d50ab8bfa17e42e34f0da1560902749cf0d05f20b8c749549b8d12526a29cc6c30a715d3e1b2936e9e1b39841728f0cae83194487b974105615d3634482caae9739641728ef0ae930054067823f21ed5d1e0338d78ae8b0ff460f4b3d87fa2cf2343c68b0d0e1de2ba1c6bf0ef21a2c29d5741819e09e2b9fc5ed047d19fe340867f0ef1065e0fa83a10142065ab06c6fd2c195cf637d8376ae770e5c8615739825604b48f157378f1a44ba9a6c20106fa430a90ac77d0ae61a64378934d0b3134a606292149a4f34a469381eeae6b1924113889aa50b)) (q (ReplayFast.packedGroup 6 0x21b49404ec787da0fbc37c977893c7196c4f14eb193ae1bbc93e89f69bdf27dc3de893a908b0ff4422927a93c70fac1f680d70919263e00d801300ed0ee61dc898f13c637bc00d83e900260fac29f90850c0201ea6f7c9e307d60fbc35d95e70a7607740ea90b303761b6c6f74df787d60fb4327848c9bdf006c1f483eb07de3ac46f7908f081e18048d28df69d630fa47e64def80360fac1f784dd211210342079095287e37ba754d09d20f613748514de787d20fbc84e907b09be3b424f1c7bd07d20fb42b98569144a1e2431d84630e8e02dc37d88eb132e278c509917113ed378e1308a1894271e149ea91412699263e4c783b893bb193c242498f804a0fa400983ed0262263c4ee8573129e12acb1449dd87d600940098131131e46c449f849107d22774255907293bb0fbc2558ec709be42524c7c8f700360fa400988c300ee01a44c789af1bce137c6c749af89b6135c6c2498f87d20fbc6c58def09ca378a3dec17726890ee64a08eb10f7a05dc50a817513ba077c1dc89ef14261e1404d8ea9135e280424c898f06fa49024d7c3eb07da123432d89af247a263a1dcd2c907713cae252848494334bbc94592c487731ef40ef80b711ca3aa40ba89dd0772058450c84a30406026c97089c9013d3aa61f583ed0182030c75449c987d60fbc09e813f1391284e05b88e48e97035c3a549c9939232945094ea994021d2c4d747bd8f7a286c754839d131d3aa62e085af0f7a1aac50d9345142a15ac835856b004a004c1f683ef1e560be409a8ea89d5b0bd478947bda68a28542e0802500261ef44e482cd07ce277415d8917026a0cc40dd820913de0deca7a938722751ef62e080250f7a0b3c37d8025002604d47564eb1804a004c09a81be8f7b1fe44f783eb07de329450980250026245c09a81bb03aa1ef4724834712d53ab635e8787037e00943a287471d5a25ac1a38eb1037607541938e49045a518c9c293a89d6307740ba94631c913ab63c387470c421d1448b87f913de0cec1f583ef194a284c35e81bf004a090c3de919903762774a31917303ba077c0f1837b06525d4c8f086412432196c50c8a01092e49ca3dec13f040e1ef44724ea99d523ac42a18eacaf8f0d141ec57c5868a1af419281d507bd5f0e35e83230bda5892a99c68b099511ae1fe84912a6614842d08757095e219c2af884108d55f0602a95deaf7f41147a082e720c13c56a6a81b89cd739ac17a89149cd73c5473582df1cb53c5616e82f71e295ef62c4851aaf771de42aa97b2af731ccc3948778af6f082c1ef57b583fe081457057b38d0e1342aaad55506ce460a2f9c3270be61b1ca1157b183f215b48e957af819a12a407f57ad8aee07e492f5789ae0e129ca81575d8be61aeca11574b8c360d9413d573180aa4ed2b62c3af20113cd62aa851a9d273a4c79a56a186762d961988b64ad3718343078778ad0b3b4c73382e31d31597e17782e720d159368c785c70c2643aab20d5ab02522a72ad8c75b0d21550635e93deaa271834309923ea937544c52f5323ae9e0f543bc41398b0604e256acad506624c8aa29cf311e86137c73353bd828a49929bec68309a112f635d84bc885f0344217533f8d3a1a8c2e35323865a2b82967c4250c3d32ce1cf8bfc97e31e2c6594ad595aa0cec5f852af8be61aec205528f8b121472937c6bd0651499635d8536a473143c62b52138c26484a90dd6850a392b6e04f8adaa427523c13a8091056910be21787e2a3cf032c15a5193819a193c25487e2a30f07e42b6859ea2e7184ca5d5165893a565c4358833093a105a89ec3792d8a464a891c89d1e0a0a2471b5043a08629040368a2ea08701ac0348aa0a02f1b1cad850139f3e0b847474f35a02e3cd2632cc6519f13ace23995429d3717f4b994e91847e43a402b90ea9a5300fca244c8580a6096403d4aeb85c60bd417c8e90922b245417082f32025245675982db1d35244e11682b4907b12c43aa93228c5f0a14317883d230d22a6b50911686ab059c433886910164564916828706a9229e12d9042910f0f041df81850755201e0c487f3acd65a7459247f189c653da3f6c821108e126c32280c3251e030c24d8821103e1ec444680e52e62026c31084608fcb1654967470d81961ace10380b719091ac625c964c86af1a24168430f89aa04cc73f430b821604d2184c03f2eb90bf61dd813d0f950a963bf81690ae231c214ac2010186486ca45416b8b3e4bdc2a6409f82d628cc14a8aab013e01ac152409f957a0a54555821d02d628cc04f8a9905fa01d400a80bb26f90bf60b58a33013e2a6455e803d26f90a9655e829515560a7e10e8d94852b0a543008aee852b2af40b58a33013e2a64050829f159249fc25194c115e240cc14a429f82d628cc04f8a99053e49fc578429f8f1e027c54c83bf1226245c14f85670ada2bb42c986f9054a1d04351869d231e1de435d97330852566a152c09f15320a7c2b68aed0df2164c0b58a3301421e3c1df8913122e188431a863d057e5ccc572865b0ef10a7e0b58a33013e2a641cd9238852b2b5c2b3856d074a49bc576424f8f220f62126c2e51e0d05ae9e88aab02d6097c10583bf049a2bc455e821d049e032ca8783df22de0acc56883a5002e0c241648ef0849f4f44555824d15e22af410e809f15320e6c0b5825f04162b241308ad7074a) (q (ReplayFast.packedGroup 6 0x159c1f483ed016e117c247921e8e1b06542e283eb07de259c65289f313c627b46b68a110e1a06526b6c8db032928464fd86450c421e0424b866711220ff442395e328f1259e0ca80cb0d6606542e289fb1386081c06580b701f203fc030848f0f022434198954691b70fa41f680b70b1e118a3acc0b72e21171610380cb00424f34bdb93cf0b8906564b38d6d11b61d645088d791ae208240ca93cf12ad06562c78209032a423c9e78974a11f08242b393c9279e25e248acaeb122935c617f85c1004a0b340ca85670b1e162c2e085af0d56004c1218025237235c409a97469af30654508894b0f024c4447b4a1185fe28446bc8601125135e63c885bd0412431ca03974104ae1712508c791003616f42db8243047e4f1400d85b7048608fc87b81d7280e004c2e08025059a065447b91b9025e019c36e8d78931b07ec97a475991b6259c6b68759131a23dc8478a10a23b0c6411f508f868a241a71bc2091b071e3c1ee4a11841216bc2de94070c7e28426b8c5c10b5e16f42db95e1124a4f244904a11804216f48ca81b5074609e477388fe931b1d64b22496391ee24c61d487f9120d1d660ca8759126246e44c6834512c526360098025235604bc4948067067a360c6cc82f305f2373439e8dd892c745c449a4759832a24c48dc8759133e274c4bc821d00ce0cf41a28d989263219494589348eb306542b389e3237224c403389691252255c4af83450ff208241ce9407074625d44b1849b0ef619143ac9386926316bc01085bd126224a44ab895f04120d143fc9407036a0e8c31f898d12e924c619e829f0b8200944988981068a1fe46cc81b30746360c16782e11b8d263613c86271aed236e4b38d6d11b606540fa89e3142226344cf80c31ae221944c08499253221cc71b82fd11fd38de1f683ef02d2059c4cb927d130935c60ca8a11133e255c4f1898d018607d424c929910da1ebc073806711fd28460ca8a110142061401080130176006c03c8d6f00d601a447d4a118c02065405081850042004c05d81f50ace278c2d785bd0c7e35c471b86271422030c24d94be9ae30284506937b1451236e4b38d6d032a061401080130176447493988db068a1e2c2e08025003600842de85b7059a08fc847926104f2075c773873f07b9236e050818511b6278c2e08025004216f443282cd211e09e4773844d1ae238c2939c195030a236c88e89e3069207d42b39272a23b061446d8021002602ec0ca89e3223949ce6b885c10b5e16f42db898d133657844ab80c3264e45aa907d20f296944763c585c10b5e00842de85b707da0fbc8a783d903a60de41d2873f0e5a159413c8ee7131a266c4cb95e1093623963c0816902425ec246dc0210b7a236ca03824f03ae0e9413c921891b7170401285bd11b62194166908f24f5236e3c580210b7a0fb41f788db07ba0e943968279223a5df490c48db8ca20f140eb81db228243dc3bc83190b891d6644494bc832b236c4778791269a00842de8013119e02ec0ca82792432075c1ee8ee70e7e0eca0cac8db11de006c2db819510d21d64963824f03ae43dc9398349049d1d669a688c313c6238c1d2875911e506569a688c3119e0e6c1f783ed24fa23ac0b48021002602ec0fc856722b222140ca94af11ca23cc3be86ef0e3e1c74310828d1dea0b94773835d1de1236e9a688c303f2278c47185670f02125c2cf886922b2221446794f511b60e6c1f783ed24fa23ac0b481f90ace06549cf93e8a9eb1e040fc856702ce0e240ca938727d323cc472c58911ca048c45f53878c4e4fa2473c8d7194a239a9a6d34d041216f43c793cf0b8a4e1c9e2d0c72e814e1e3c7858f0b5e00842de90c723d2233c31f8279036a3b9a9a6c20907bd47b646187bd11d535b64b38d6d22e24a2c97987bd078a170400d80210b7a16dc9a686510f22431c13c87072e8243ac11f831923d94d364f184ad2e1537be29e8deea5e708249e251ab84120ea48d5528b84124f3a93dc2572e8135b60108013017635b2939c345047d4906256845a92e315b44b851ff8b5e46662db8602a11318044e74d718932128c5064943926a32944a14d6d87da0fa422e97110ce64222512c56d144935ae6b88d6d1ad542261f683e9211211728a0c0210b7a1d9c37d827921d54476012801b004216f42db974104f2060c11f921903ae07b40f2914f06324472851c3ed07de4bca84ac64528f1423e3c583a52c3246b2839c5770ad6251a4a0c5770ae625026f7c6bb2bcd3646ba986bb138627cc0a091ff0b35259e83983ed07d2423c46f89e313da12646c884630136008400980bb0f7a27dc4b389ff212a27bc2b48deea12b0fa41f786a50e9206bc28d4def8932080c2cd886d0f5e4bba4b3c7bd13ee026c4f189ed0932080c061877d0ad6259cab64d918406188431d898913fe1df46f78869110a364449d87bd13ee15ac84a4d918aee36426f7d29927ae37ba84ec7bd13ed42561ce93689b23080c3be859f10d245641f683ef0742065c6c897ad02c227dc3758564a11f41cc46f908f12cf01ac3008966a11f41cc46f820313c627b424c957710d620cc3dc860113c627b446f849912ce278c4f683eb07de489c4f98ca5138641b448648ad82521a64456508993c612b2842c6990e3141ce46f907300d22432839c8df13f6278c4f6849b018641ae10180e70f5e) (ReplayFast.packedGroup 6 0x1ba23cac5e52d3d1d663ce82288e3f476c83e8ed309be427a38cc9d3194a287a2a3c5670aee15ac8f6446f8c425ae2181c1950b7a16dc1f583ef13520ef418189ff0a8e11bc38f893b03f235c43ac84a71d8e1c6425589ed13ee27ec32e856d0f0258e488289f30276165429a853b0eca1dc487a471f88de151c38f84a713d91c7e18189ff0a8e1c7c8ce89d68e3f06544d480c50c920c0c4ff846f091e151c25588db13f618843c0898904c21fd4135446f87d6151c1f6967113da12440ca89a9018a192418189ff077a0fbc76387190e3e27dc49d856d03f2166c43388410f3211bc1fe8eb113e51c7e763802107d2163c05b971e8e330c0c4ff8ec713ee151c0b0816902de24ec4eb858f074e21622e2d14b0e9a461a2a3c30313fe1c6485189f70e3e026c0ca85c513f626a446f80c1004216f41018547298203942b687a91276457c8ba8277131209843ca471f8e321c7a3cad2db13ad1c7e46f8547040606544d485c513f6191cb88862128f11c6646f85c513f606544d486470ace513a2e2c1951352237c060830313fe0ef41f483eb07da0fbc3c487590c7617142b3858f0b0624ec4fb81f502d2151c38c845f094a27b4abb886710821e64237813b07fa27cc2ca853b0eca1db46c84719860627fc00980210b8a163c05d45c58e3227bc18189ff0c761d640ca89a911be03041de83e907d60fb41f790a32e22116c4fb809b091e1294101856913da171449d859b02d2367c433837910821e6496a846f02760ff4b514719860627fc31d878911be0fa41f6858921465c4422d89f70136123c252820313da171449d81690ada367c1bc87470df60e144eb45c58136237c18189ff032a26a401085bd04ee262496d8a1904c2275a1dcc3ed07de5dea181c3b90e321c7c18185c51276162c34c89ee87730ee438c87950e3f171449d85670ad6427238cc3b90c420fa41f6848f0a8e237c38c845e8a8f123c251849913f641644f64303877218843be819513521c7c3be819513523cac46f80c10406167c43687af0606026c07243038efa3cac46f82030b3e21ac3dc887310ce417442088df040606544d480c1077218843be85c5127635e41de801b07d216dc00983eb07da0fbc3ac858508be21dc4fb84a513da11b4b1c89f3194a09044e1890d00ee4b8c17e80690606151c6d1505d877227ec31389889e573cac4f783b90c421df42e2893b1af206544d483bd07d20fac1f683ef0e3241744fd86471ae2161422f89f7094e27b42cc923b10d6219c455887910a221048c586ad2456495c1bc89f30a76243409d81dd03fe1e64a838547023a13aa82ec71907721884b3c4f2b8b8a24ec2c583b90f2b18843be819513521c7eb88809b0e32237c06082030f2a167a38cc5c5016e24ea1dcc77d0b8a24ec6bc905d20e61ef44fb856b07724a5c38c43b9877227bc6bc905d20e6171449d87bd13ee15ac6f789f307d20fbc349851b023a24340ff946f05d6497a1dcc4d50b8a24ec83987bd13ee15ac82e8f2b13f61df46bc859910d2221438f8379077141ce3be85c5127635e42b3858b13de42142b3905d0efa4a5a82ecf2b13f6123cb2d905987d60fb44ee4f2b8cbe0fb482c905d0ace3cac1f59671032a26a432396bca0b341742b38f2b20b206544d486470efa171449d8d7907d202dc253858b089a27b44f7923b1156421282ec65f0b8a24ec3de89f70ad63cac38485c5127616bc2de83e907da02dcb86505987d60fb424784972ce227b2795c1951352191c46f82030946375a758cca5138604f44864d7987da0fbc3788eb08eb306544d483eb07da1904323864913f63cac4f645c59ae21df42e2875913ee37bc4f9819513520ef4b27813f121935c60ca89a907d60fb406080c511be27b4456c4a72ce11d662e283eb07da0fbc93e857d0aba4d143b381df091a27b44eb838d0aee061438483eb07da0ebc3e0905908d241722e2c1f90efa0fb41f789ef0b8a49f44eb8167071a1bc445645c593de15dc0fc81850e1200941f4801307d60fbc4fb85910b8a27cc65289c3121a04c409e81231d7e3ae4206840f2bf917162bb81f90efa488497b859c832b06546b889e313da12440ca85c50eb235c449d83ef07da35e493e89f702d227fc3be839f03f215c48e98121121935e60ca85c50eb235c44eb89ff1276278c4f680210b7a1f0424b89fb04f248ca6b8c20b279e35c2512d073144a253a6b8c01b019635c415a85b72f6e08fa6b8c20b0ebe0f746b8959104161d7ca92876d004a006c1ef86e72bce05326b8c0cb078a006c1578d712f6e0aca6b8c75f04ae54923acc5c5032a1d64763916f074a00842de8279247e032c930878b2a4a082c01281832aad35b622881008eb3171449d875913c627b40fc8621092218ec84a89fa8eb326242e2893b03f20fa41f6875913de1624b8890a308b6026c4fb848f0ada05a46b847598eb2026c2e2893b032a032c1f483ed228235b422d85c51276160c4fb81690aea26240fc89e313da12446b8c39b1b3d35b604d83ed07de12ac22789fb0aba1e044fb923706f228463c387468eb3171449d8575131207e40ca83e907da5c44b3b845f0b0627ec24789f72eae05a443491590eb1259e29f90df0a751d661cd91808e1b4564b0945c5832a032c35981950b8a262438689ff13f6189c4f189ed0c8a16bc2de863f0eb2))))) (q (q (q (ReplayFast.packedGroup 6 0x422249ac5c1004a0136116804c917736c416c8dc484cf364c6bb402184ce0082168c7670e89099e47585c1004a0b3cbe2819186760c0a026c2cf0f290086475832b13760c0c198801b0b6e090401285c105a200842de827b002601dc4df8a1511ae268c4c08d390f56456449a816703f622ec01283e900260fac1f683ef025e0e140908d7d26d635ec6c48d8b1b0e36040c88267135e150c026809d057926062d785bd235608244e99407130218fc4e782610c4e36ba69cc0c103f600941f4801307d624d409781211b0a361c512c40d01cd26ee19a8a1511ae268c4dd8825094242224ddc7af10da4f524cbc9e3138e422446b81fd0f06126cb19886d0f5e28540734989840e47ca4a7c58907a123ae19d832b06061e3c47583d8928f1af419348eb86560c0c3c78caf19020fbc1f6927d004a004c1bc812f11d60cf449493d11312265c1788947129e1bbc512934e932f251c4a786ef144a4d3c1778e5891d70fbc1f6927d032a0c0c1958c810f1e32bc0098021004a04bc1bc81f302425cbc05d88eb02d234e438c89bb133e23cc1de80c101421e643df819091d723ac4cb80a11bf534e60f981690ae24dac8ac88691a2f1df42ce4caf874652da644c331067a257a640c9430605287e2b48575128d250e1d2975a91c71d943a242fd87d60fbc9ba82fd12851c360fc8575238e1c3443448d38c8a191c47189e311a5286e32286471056278c33e46678946199a50cc1212d7d285603488d693e707fca9a49d78922127450649c38b1a146a4d8c78b2a4926a632386451206278c488498983e607ec46149419cae39cc1718e7692270e8c20f48e784064a32456cf6d1de609fc71548a78196244a427c6492c71212e24892268b0316043de484987d60fb44564837871a4752415c3eb07de271c6528a048fff0fac1f788e68e330fac1f7813f027a1c6233ec3eb07de268c65289b08c1715b40fc877d2b8917161fe92828af71e0c334451590de205c2e243f38d7a1ba2109c0850066174c13f860b07e6084c41342c185823c02169d6e31e010b067bb827f1c6508860f18778843f0a347944107820e02ac160821f05b6088417082e30af6145416988370dba3a8a169c02500260b4c769451585820b8433e83e907da0fbc75b85151d863b2c768854309ae250233ec3ef13523fb41f48fcb01560b0410f82210026009409a84d507e6209c4248c891fe515ee01283e900260fb41f7905120c641a482d8eaf026a1354287906519023222160c2b9015600941f4801307da0fbc7988f3d1e860b04794839b073a0b7c80d857b1e923d1428781348583041c790802500260b0436e8f4905ca399c169c1b3025d0b064eb83ef1e860fb479e8cb107d23cc42d780210b7a33ac7a2898919122504425882b0a2620e47a394210e763bb436686d90c7e4e0cba78f32820f00842de83e907da0fbc16c82d305ae0b547948e671e623cf47a18f4913ae041c33e88371e8a2624644884f109620ac3ff88391e8e5084776938304f206541a6832d058120de28789c28f433c041228f5a8f2b1af419145a3906e343a20fc17506dd02ae20f85a30f2a02ac4f988a70f42446412d88de914f237c1f5840d04b640ea3d0c8a711bd02ae3ca85a311be006c2d785b700261e8420680ab1e423cfc12d8a148157168c01a879511be006c00983ed00ee01ec06d824304b61fd4055903e8f43168c01a88df0036004c1f583ed210602143d0912101491e862d183eb1e6e00d446f801b00261e943ed975f0fe91e562d1841f11be006c00983eb00ee01ec06d824313521e5479b85d300761fd43ed87a5105a1e848f28e4a8f430fbc1f59087004a0fcc26a84df1ad23af23cac5a3081a1e543d08fe48f2b168c20689a90f2a3f924d4c3ed1fbd1e8646f801b002601dc0798e328f2b237c009801b00f60964121807701b6168c20f83ef006a021405287a10f4e1e943ef882f0fb61fd47a18edf135234e43ca94f71cce0bfc18084dd1e2642d47a44a1580f212ac30145a387d23cc420f85a3142a41f416d82e120a248e475b4a1587d2168c1718f308b470fa4798841f202a285483e82f91d6e0bd482881b30b4528561f4841f142a3adc79888df0b82009400d8013059a0bb481a834700f528562e080250b5e004c28795190d55107e46f801b0026107c03b49ff8ba6345a20fc9ff11be0fa41f583ed07de036c50a8f311e7a3d0c79b91b7081a3cfc0798e13006a021405287a10f4e439c417841f29ed28564ff802507d2004c1f683ef143241bc83a8543143e250428a812f0f7a265a4a0ca1521461ef44a08a1a943f0fbc1f49075004a004c26a84db026a3ada50cc8df0026006c03d824301b600941f583ef0ba600ec11187db105a0fcc26a84d709ca421c765840d0262424c0c280f3014e39424ffc8df004a0fa400983eb07da3d1483d908b2122174c01d840d212e263c06d80f31ca6021405287a7105e0fcc26a81351bcd263e4c788de93f70bd41798ed293ef1e3c8b449f391be27be00d801300f527b63be964e8b470fa4009901529263ada20fc5a3010a107c65784691e8a26a479f49d7804a0fa400983ef09aa46dca29813703663d124e1c025002651024d4c5cb089a3d1a4c4c3ed07de3cf42a18f4292771e3c1ec490d92da0ff44b448df87d20facb6c47f58ba6088a3cec7650eb6) (ReplayFast.packedGroup 6 0x86448989330b3204844804599843608644898599239626e42d78933073e009430589b28b5f24cc1cf821b00460044480812f02422bac72f4599843608644898933004a26cc0b4802300220de41d289b912f615c4480812f26d604843e388ab0b321a4c4a0877d26d20a0472c4599804a26cc10d82191226182c4994025830200922c0c5ed04b246d224ac37306de186ca4f43ef819a50421f6c53d2e450fa636586d70ef10f2ea1f80f3221e014402791148607010403c42fd8efe4a9c1e541cfa15e3f020e3c0130dfe1c0c855419592c201ac46c410792ee01ac47840abad824772012c21b04321c141bb402182a236fa00dc78328a1004e08380ab004a00842e085af0b7a16dc00987812b320654181890311ce22fc00d81f911ee071c2cc85670f7a24742b4856b122e24946f7884912622464ae38910838f004c00d81f9038e02ac01081072b320c0c01281951206239c45f93d111f6219c436915f111a452445889631249006e0098025015600840839599032a240c47388bf0f0226a4acb922910ce21a4310862722be4564492884911b63b1c48888f7123a4b141cd82872969004e009810701560094010801b032a0c0c0ff959710d6219c434886d10e61ee48af9159111a1e041f481cd0392073c09e813f143619f447388b104d648a43ff8719050a0a1c310952f11b60bf21f4c025020e07fc05580212a6a4a4c09083e927a20d2403488d3118646ac47943e98042041c94987b304a31e3c37395248037041c49a4013931e237c08380130156008400d959906064f4403d4107893a0092055c8ff020e02ac01280210f0212740ff85a110d61ee41f48251173237bc09f899287d300841f486e711ae103c81843eb8f0227ca1dcc6e72d8d0946012878100424a4c96b81251391041e012865f020e12b44f1802512fa5eac4674107820e0c0c9e883b8820f123c010952d07260decb15899f233a2612012c2510c02004c2c085c107de0094166810707d60fb4463849500c201a447786db0dce59c474b88d7141a04d41fe8def14391256463858107de273c09e82510036004c24a807727a2241c18148c787de273c2c08021091e231c47781fb00d24b8c3dd87af219e26dc4f191a31419231e12893d106060fbc4e785c1004a0b34010848f2a5a56541c9837b129628a41f389e690571034731458190560942083c3ef0b820094166810711be0944010825b200d0ee63c788c684a347fc1dc890d00360fbc00989290b02006c2db823f07d646c48eb8251127e271a128c95b044e09424adc9ad127f124449a42518042094489f49298606006c00985810f1a231e00d8013127e54922c0c07911be1b9c0108db2892b237c01083e907d61b9c6e785811ba10ee6486801b07de16dc11f897512be0ee44638929091e125482c89689253008447d813d26e207ec3dc886b004256f4ac2859b12f20c0c2b39171214625c449443b9a3ae256c009801b00f6237c47d813d07d646c44b480c50c920eec0108b9903fe124494e95bd0f6a1ee4ac2896d12f21e6443583030a7a5cac0b0859b12d60ee450f49578c924a7249ac02112412436486893523fe255c25588d692af00841f4840f082212ac818493580c224d2486c7b3121a23ea1f7c3ef068e004c00d893f80f624d637388de8f6701b43d949218f0a5bea486c06b117d0fbe1f7801b002601ec1f583e900425b1a46bc02107d20fac817841320710fbe30083ef124207f401083eb07da1e1446b8a0d0542208443785a1091e59c424f88ee91af12441f788d700425662483c02107d60fb4486958491af18044cd4581881a374a1f7c3030f1e06541f791e12f1e251a1f7c581032a0c0c9e883eb07de329401083e90c02248450e89b711de04fc0fd80c126e201a43dd8dcf1ba21ebc51245818606006c00989ef27a201da2a3c2590c05008649a890711ae00842c0854712ad160646b820507d20fb494491c3091e159cb144547871e235a010c8d7120e00842a3833912f1151e46b820507d60fb41cb92892386123c24f84910a8e15cc2bb856b2ce224fc50085811411255e19c8956926b16bc4839198921b123cb3889d68043008447f4907920e00844154909891a12b2483c49d004217042d785bd0b6e578446b8205071e4a22469c8d30a8e189c90f48eb8aea584a46bc0210b8216bc2de85b72bc2235c0108921060623ac9e888bf09420654481832b120e2424819922511ee46ac492490791ae0084490830311d64f4445f84a1032a240c06086470f1e0cac6408caf124a4cdc47b48eba3fe235e181878f00420caca9288bf032a0c0c30091e100260cac3c79525003601e4010890311f601ac3c780210656453c6d081d5044e251c483482b8c0224820c8d17721850086010832b2e5e064214ac0a104c23872026d6e7266900860108295009a0c0c19f87b380d2231a026c01b002601dc46f86e1004201348f0832b0f650a5601085af0b6e180c010804d23c20cac3c6829506061ece8a781d5128e322214ac021009a478400d801300ee0cac1f583ef066a0cfc4af8db9194a251c48681e51bed013619d8194804323ac19585c1004a00840ca8335052a013450a4295832a278c1f583ef052a1ffc3d9882b194a030c4cb47b3832a278c4e58a050d7a4a8c3d98a1c852b06544f18935138e235c24a83fd052a)) (q (ReplayFast.packedGroup 6 0xdbc0ba80250602057c2ccc5770b31057e10d821906de05d414f86cb0136057c180877f02c20dc4375841f18e21c2c455c6211ef51c2e95581fd11e916662b5894482bf1b2c0af83078b320a7a0afc21b04320dbc0ba809b020e24e4180802513ea15c446789c102c20dc4375841f050a0ef410b845920223e2c7b4830705361df40af46cb883e1b5c14f441f86020a7c083821b04320e5c1d088ab083e24e2180c29f020e086c10c89fd06020df41ca89e9083e2532180c29f050a086418089770d96089c4e888cf25a227a2180c29f050a086c10c830113d209847bf82bb11dd0c0610c8f6f06020cac08389fd043608641b78175129a07dc1e48821119e27440b0810713fa25340fb8285077a008c10b8011124604bc09e812103a20a647374301853e0a1408389fd04360864180826113d20dbc467817502c227444a681f7065a1c2c41083c88603086c10b82191ea23dfc7c0830111df235c4e848df8ae24daa385c285077a086c10b8219065a3ffc7b18f81060a0a640e846638efe5c3c95a88c0853f237c4ce829f072623bc36e8fc0853f237c4ce877f053e0a141de821b042e23f40fe87950c0225fc4cc83350c8e5aec7d086631eaa3e5440c870b060e21da477c21b215d237e083898691af086c10b83470f29231e10d8f96870308140ff890a853f0a7c0838987133a254c4c1877f070208149c0882110320a141de821b042e08647ab8f6f1f2e089c14d829906a225fc9f881d1069f1ab4b2842fd93d215ac4f0429f853e25dc46789d1043608641b78175129a0a14113810713fa085c1c88f56853f086c10c836f02ea041c14f82fd072624e2191c03519850bf61cf829f850a0bf414f822712a50bf6467897e853f085c76e821b1ec208641b7817506e21bac0128107130e254c4ca892d066615c417182fc820f0a1410d8023042e086400888c7020e235c4a9899d044e0c8c489892d053e0e7c090812f1cdd0c8e46b8285020e231c4a982270436085c4c1834f05763d82083c5b10b7e041c974863f0cfa0c8a46bc5b10b7e041c974863f0b31233e10d821704320dc41b787652b39231e9e88106909302dc36b459984323dea191c2191ef625fa083c2bf020d0c8610d821706860c8c190875d03aa0f6a15fc3491275041e14285b10b7e0864083863f1ef6254c4ce88cb13321df4060864709460afa14fc5c30b6216fc2dc95e0820f0a7c463810700d6254a083c107053e231c03588490b31231e45f88c4853f041c3be8011003201e410d801f0432233c463829f017635ac46b836f03a64b1a46bc93701422362467c28511960304101849f24c50a7e10d82191226004400c8079118e0a7c4b048c7850a08641c582611b55041e008801900f20a1410d821911e226740838203093e433c3d4915f118e244c4f482611b5a4b142528a0e918f2674478801f0432004405d894d014235aa461c5b10b72180a424c21b0432254c1d0838b12c2244c49347ed8032085c0088ef51eae01d43d9c2471b69166600f8011259202ec36b42858b32085c10c950f050917062e08983073624da2e0c383070a24b21a7c34f070e0e744c1434f933a0e0c4f442bf8cd2224447e87b113190a162cc85c1050a235c25642858b320a14aec88c30f66126446b88ec850b233c2cc82850436085c10c95d927da45fc15788c50c821d9c47681df03ae0ddc9e788d90432237410288cb06fa3dd477e82811d4d0a1646785990436085c10c93ed055e1db43b381df26e60ddc142896112ba0aec7cd42858b320a149f6876d26e6086410b82af03ae0afc9e789c0857f16641428219042e45fc15f89f90f024c4448542bf8432085c15781d7279d0a1610180db0b32170410b82190f0a0a143f6834f118e4e0415f93ed055e1db432080bd26e6237c4e2434f850a086c10c8f9b069e3dd23f6c34d078e235c42493ed0eda4dcc4e6952d066a247a142c599050a086c10b821927da45fc15787672cae27923d9c5c1042e08648bf8a0a850b1e1410185c104360a148a19381057e27640128a070ada15ac49e83e7141d0afe2b387ec850b17041bc87b313b2260c10c88ef057e0a141458eea91df086414182891dd5237e1dd821b042e08643c182011f363dd47ac835111b70d4c182830723ed235e10b821922fd233e2cc8217043245fc46748d3ae7a0eaa468c6ad0651233e2d885b90486180a461c5990b82128c46148c7a4f2450c461c49711c122fe035806d117922ae4c389fd07162752424c99913f20df44f247b3843608641b7837103be1d9c7c745c181ae196c7c745bd8b62085c2dc86030dce09722ccc5bd12661ecc2e08599134e470c944856d093a127c24889b3136a234491789aa8b7b16f448047bd84b6180a2dec7bd136a16f42cc9285134d1ffe718827f1df91ef62de85c10b32269c3d983c9104221bc2cc89a70f0a16f42e093d32aa2234492689aa8f6716644d381fd12011c6624f91428daf08649c945c192f616641c789a68b7b16644d3833b120116664bd867d1342240419885bd12b20d2433e89a10b32269410d935a8b7b19f44d08599134a16f42e046cb842e3d5a33ec3450436085c19183210eba5e3a305c77b0c4e1c6a2e0c2bb0b8105560fd806702a9170610d832f043a3c222dec21d0b32269410d8345134216de15d8ef08b5f1dec9c345998436) (q (ReplayFast.packedGroup 6 0x4c9d048db8026463a468c0132749233e00992ea918f004c98448b580264722457c0131169225e00988969157004c8b348a180264552440c01321d9212600990d2904b004c86a4817802642fa013c013004d171e00985c6870f0e1c9ac4813802643fc30d978c849b09347784811915e2204a054155827a05523ffc21b042e0be476d47f5865e0cf448245998b3225342b68a228fe35d448d0415f82be090cb77422183c208823f7c21b042e49ba20fc5ad083d1fb60fc88ea8a2b15b428a457b8c8e15ea3e3c3791cd50a961cc82a48f6f1be4b534799840a5e4a1a9d59106a50d4635b83508e4353bc083470b80761fd225ec53d09791b5e3c296948d971e3cbe3466398663232315c5cf0fe117063c296968b7315f4b0645af811a5d3a217c653085d0af60098297050a478a10ac215057913fe0fc91d28983170cb25441f8b6a5962205c1f32bf90f3e0fc95ae87930cc43db437f8afa13021a9c61722350d462da95e882b30cec0ac434f873e47c2183c77d0e410c1632295a281d3127c074430186f65a720afd60b016e057a14fc04d1db23bcc1248d9485375b5c77e415f82be086425582998ffe3dd20afc10706f20a1410d821702be405c4bf822705324e0414f829a8533086c10b901712fe170c2d885bf0b7220743dc906d2bc1057e0af8299050a086c10b897f044e0a7e15d8f528533057c0838379050a0a6c9c0881d100a26444bf822702820ccc89b415f82be041c1bc8299053608149c0882110de26744c18d17004a15ac4ca429b843608644c18913130d0a6614c867d130d0a661a6815f078e06561d6810682bf041c1bc82850752057c0ca924d053209844c3820527021e14410886f29e2168214cc19504360f9c08383a906f22754102928904360f9c926849113b1065608383a906f20a140ca89871196080419c83c910421ec414c806b10490a663c48499246a262a0cac107050a090c1d4821b07ce057c1bc826113aa2364100833901820f2441087b10526026c0ca80e08527086431d8ee68523172c315415f8486006410b82190022057c7718f4f048e01e46d4415f820e0ea41bc8285249a057c4c396f11315057e14282170432087476b8227249a081c3c481070752086c00c82170b7208640af89c113d6405c20589f107fa3ba20afc21b07ce041c1bc82850b86008c10b93811032206c8af87ef258a0a4c14889d9138a188404d923d0b1e405c50390d102ee13fc78a4107850a086414c829b25a20a7c14d829902be041c14283bd0436085c2c7863b060e4b540b7830111960304101834f01360d444c5864909324bbc97087a90276457c4058329113644ec182897e86a30a7c9508106869f041c0af858f053e1e2431d914d0e9216c400f85bf002206fc1a78431094a4bf4232434f853e041c31d834e8603041c14f878902be18ec8a6858f003e16fc92680b708625ca214fc29b0532057c180829f06a20d4c1bf898712fe4e0440c880b10b205dc9ac899486ff0a64180884902bd0d4e0af858f020d0d46180815f016e230c10d821704860c0406d829902be041c01182190022163c85981bf06521d743b28745026a14442848f891c8a4144b658f28853f0a7c180c15f020e45c414c88c706020a6c14283bd0436085c10c88cb1332261c060864704021e0c9218f6f1eae20641a883530f32236c43b813b11a225fa180c29b05320a1410c92d085370a6410d8219020e472c142837f11b2260c18089e50536275436b87830136128493b43018436086408391cb0602260a1bfc21b0432041c8e5898302be02dc14c86d6869f057c083858f037e16c4008874925fa118a190c0cd0fc50c1e083878902be18ec8a68994860318ec7bd42fd9c3a09f4701429982be041c8b882988537041c8b8815e85330a6410d8219020e472c14d838f13050a6e1bd82998436086408391cb13aa0e0c4c341d191ae27020afc15f0436086408391cb050a085c17e8983125a059c0fc8301118e3d5c1a9829b05320aec4bf81d1130e45bc19087ed12a50c0610d8219020e472c2e041d1850a0ef410d82170f0a4e04410881903a20d3c43b42fd82be086c10c810723960a1413085c104323dec10d810723961b5c31d845113ca12747dc429fa2de041a0afc21b0432041c8e585c1060d041e083837f02be0c0414f828505fa15dc49b430784323dba083c285053e041c17ec2610432107c7b74107853e041c0af89d506020dfc2b3841f0b6216fc183863f079e15cc17e881d1042276c0bb88570f62216446c86d70ace086c10b809b088a1144977855f0ac6276425c87650ece432424289df03ca4e8c194814113790dfe14f82191156041c0af85af13aa0dfc20f83011f7a16144f08205255116be20f829f050a0864365437f82be107c14f828504320dfc968893686ff0dfc0af841f06020a7c08382850cc6275413081672562204c408880b0f8e1fec45081970b5e23744fc922f258a27aa331c41f23850dfe0af841f06020a7c08382850432198c1bf8107053e0c0420f815f0cc60a1410c870b13aa1b2e1308f8b0d9611641834663850a24e44a289370dde09849c8816f2712204c408880b1292205c3fd88190a9a4b14331841b232624f21bfc9f513c21dfc13090c506fe0a34772470b82d2107c180829f04321dfc0fb8c711b2e4aa20afc21b0432) (ReplayFast.packedGroup 6 0xcb4482416d8d761ba203ac16911bd006e31180250436085c45e801b0f2a235419885e28037188c01280190022006c46280750cfa05b412386e71e01006e1958623117a0a144768647069223740fe835b003519a67cd8feb05c63bf2314ce031c520b8c71c416d8436085c0b646238c46009400c801100ee0a1410b867d0cd201a448f88f91216191c12e8201065618a2334c0670cd119f610d81948cd30a1448f890b0c8e080419c86298946006a311c6231185178e10d829d9f66098e77982e31f2900962f18024809307d40509268804b009402488c50032004433e895d00ea23e419886dd00d236ca024c019042e004403c867d0dba01343fa8ef2804b086c00c82170022009403c86dd00921e5414e89c080931b741314025809218a446289650d26041c1bc866912ee1e343bf970f1036221487e86210e361bbc378896f004a2582334c1070e761cc487e46298bc6230a312c2170b0d188e00c8011069201dcb1a45e38032085c00880770b0f1b7412e441d8f0219a21adc49d093e23b214ec285042e4c5a131c217009a0ce477941959b2a4d9c6d8416d9ea63b641718f5e81cb20ac749404981ca127c02440e580921244470404981ca012414287810c8e065492540e581ca0124083828511c223c44d588dd07520e9446088cb11b207e413092c504c61ff2072c049020e0de407296b5050a23740b688c1253221b444688b1119503961018049050a0394149c64728f1039607282850aee191ca2740e58c4e0a1432380c10f02262c92586230c4e080c43787b1108e4f5c07380e5005248c40429102842b20840cac86f250105b608382850746268c46541278436048408fce8f1cf20b8c72c4049824e05b4024810706f2047c0ca96b512710656101810706f20a140ca821501424adc3d7886d103e4a649c089fd13aa1becb2a4195820e0de42b681952286261a0cbd159032d047e00f8049002202ec093816d1292041c1bc82190406047c4968937004a0e944a2894d08de4eda08fc2030f220a14011811f042a028495b87a90f561ebc420915910da4a6414989d913d2278496686f908360a742b385750aba276c25c863b0f6e257c231429d8df2041c1bc94af0332058409485630afe276a149c107004a0e945114215930600944ca411f84060a14060810706f20ef40b4856d032a260c4c588b9074a19244ce92990efa4edc377968727c6219c0b597b10c0e21dc34b811e832b080c0838379050a028490792b6824f05b4024810706f20a141de88c111c222dc46c81f9018a192401288e902d215b44658195074a23c494c877d276e1bbcb4393e310ce05acbd886290c4a21dc08fc6950ffe1074093811f0bc61f420cac10706f2450c46e416f8efa16820b6c16d0092041c1bc82851182238446581f902ce098496287fd0fee21bc406929f0e9a16820b6c0491292041c1a683b3003e004405d802300320a4c496860112a604bc47e80750242019c6bf4049820e0a140ca83a307520124478899d13d2283c1308203258a1ff43d891a300d2248a024c107032a0e8c4a48587020e0e8c142821b042e01244c1816d13be405c4de860112c2089c10e8ed882db041c1d1804913b21df41428203109d01263be8203050a030408383790de21ad44c5826110f2280c2d0921510d6219c436885722be202c3d7826b053a0d6cae180e501ce1d5c0e4816f02da00a402482150a4521e63be821b042e405c4e29311121d1ad6378877d050a0ef410d82170c9226943fe8879258a098435a8991202e25fcb9a860112a51ad635a867d12fd26963be89ac8b0f041c1bc828511c2232c46c877d0de2098496287fd0fee21bc406929f038616820cac10706f20654b5a88dc832b06544d5810706f20a144f589fd074e27544c382612dea4b1420d87f70b0e20349c789f4832b041c1bc96b50406041c1bc828513d606544ea8025130e27d49eb93b710ce21b48af87af258a0a1c9774195869a1c240ca494991da26944a482851416041c4d38a270efa26ac4fc83a31332279413092c50ffa26b643796329357041c4d4c3792d69269e0838379050a0ea41d389f913ca26649c0826122c126964768a0b020e0de44d28a27134e5ad44fc49a7820e0a141d2899913ca02846f149a5a6f602844cc49a3a44a23624d0c5db2c7d25ee2c2817712f5267e2eb86aa9337241c4cbc5d50c7d264e02e94d0931f1e04922437383021c149f084cf06e5261646381b89303081c05b858b123206e24bec0970c3a09da4bdc207240525e679782e51e1525d606a802692e3164c2c190ff238a1de24b6c4b926ee15fcb0a496ba7d61224aa1430380aa0c0a0b5c16903f205aa35fc53326a21afc166496989f246ba4b1c047021e13f409a495f8d0613ec8d4495b8bda085c2eb86d521fe19fc30d85c68a8f17b42a349598bde5c7205cc58b02ee0dfc21180b908b9004e009964c9297004c99f494180264d1a49fc0131d350c260098308927b004cbd2493580265e32499c0132ec524c600997869253004cbbb492780265dc20bdc01302f524960099716923b004cb9c491980264b9248bc0132ded244e00997329223004c943490d80265d52483c0132155240e00996929203004cac648ff8026559247dc01325cd23de00994c282e3004c0b848f5802637a2479c01329b123be00993dc91d7)))) (q (q (ReplayFast.packedGroup 6 0x83c2ca85930b2e150c60f8c2907fa21e668d8d4505e231d23c8c75710ee0f8c28287610ed2159c38786210e8219ec3ab887707c6141cbce856703b6078c6518ca7087e06e443c88ca8e1f0f8c387843d0f22329c3c888b907c6112465448b98a860f8c0ed8457089207b42c9859701fe2a0244ac79107c61d5c43b850718c51e461f1875710ee141c282820f0f2231cc3e9c2ef19051e462b381e30eae21dc1f1850703b6115c0dc8449087a1414bce879103160be46a28d4f167235623c8c2f918bd1c3e3ab887707c6141c282820f1ace31fc1788d2a8cf70f8c33d870f0e221e4422b8cb68f231c3c388867b0eae21dc1f185072f3a159c0ed81e303721e446538cb70892328c43c8b3919511e461f1843d196d1c3e33d875710ee0f8c2828cba8cf719ec3ab887707c6141c22b869b0e220be463f469b87c610fc225875710ee1414bce85930b2e35146ac8d4f0a862a0405b8577167119ee2b381e30eae21dc1f1850703b606e438480610a0a083c2c98597277219ec300869b095a2a0c69082ef1ab11a6e43b83e30eae141c0ed850507e2083c0f680ff091e106441a886d0d3634bc1768c828d371c3caa6467b90ee0f8c1fb820f03d21dbc03e8e4728920c9c33d875710ee0f8c2838505059a1eaa33dc87707c60fd42da94ad0c050f8e3ab88770f2214241f18d3b041e34641778c9e87c71e44478803f190a23b43c888bf11e2241433d85cf007e22e4107887709aa07b40f4876f064e321c1f1869b28160b643848cb7192617540869493059a16ec31f86010d6601f21f1c5e5042219ec2e783e3112a22643e9882d118a18ac65b8c4f081a529a482c75710ee142465d48f191da22e42078c2e91db22fc3ab88770f221424474c2ef19ed22fe1078cdc8f2321dc2b388bf0a36516c3c8820f28b631cc64182d918dd23860a88c4891830a0462648bf8db61d5a45cd79d19461d5cbce820f1a3621dc1768c7505de14246a247738b2a165c20247578eae1dbc10787610dd207a41938773116332c446090b505aa342a3b9c20f03c607b40f481db1a4d1d5e10788770ec21dbc112875704b222e437493df11611d5e2f68225042e1d5c10788770ec21dbc30186e927be24d445f84ab0ee646f4458ccbd041e076c43b856703c6164c46f8511089606e49dc81ed03d2076c0f188b091bf310c2078d368ee7083c43b85670ee607b40f485950ede164c005800f07ee08fc11e94a9064a43ac1379474917f17b43ab8603042e22fc34b979a91830bb463e47578bae1d5a45cc2251172521a45fc20f10ee1d843b795ee8fff00fc09747fd917e34cc16d8d10841f230410782570dce1b743b981ed0ffe0c449a990e919ca1ff23abc8770ace16b42ec875691831b7446048dd8ace1da43b09616918321dc2b386e71182145a46ccc490e22311246ac5ed0c05232e2ca8597167a2d1a45ec6e71961083e36e820e916f062c54d480d8a86351a3dec6130e7618fa107c20f116e22f440685d510ee159c37385130eae043c2da87bd008602dc09747bd83da076ca5687bd01f122fe17182f519f9203640688b710ee159c2cb84ad15061b9ca6b8d591952144ca2d88be901b22dc40683fb041e19cc37394d71bc922fe1718d011a12104c61a48bd916e159c43b86e70a3922de45b820f0892203437388b9988610446a948b7841e112422b81ed03b603fca6b480daf3a1b9c6a0420f8b2a165c107880d02fe3512406c20f117e21dc40688b72f3a31d42838d40800f5d640039798916f16542cb817f1a692036647887707e2083c2b382e3101a1b9c289480d8b2a165ca2d817f1a05083e64788bf0fee203437383e310ee159c2898757095e516c33b820f0bca0b8c660420f8ba221dc26a820f2b1e0b8c680420f8ba2083c41387d305c622e43038609117a51a4666480d917e323c3fb83e3041e21dc26a85671992359c69d85e52c36563c41386e70eae19dc3e986070c12335a3fbc8770fee31fc2838d608fef21dc1f1820f0ec21da42b387410b2a164c2cb85cd0fee141c2788c8318ce31ec38885e50cf22034ba28c28901b31ec2a18c7728d210fc4068c688fef1d843b485670e8235941f185930b2e1c446628c7d0bca51146ad8679116e5d143fb9469087e334c406c80d0c1221f245bc5950b26165c6148c1d0fee12442198d528cf719e433d88b7195923163038609194e51a464548bf823a22fc460d45b0f5522fe08e88770ace1b9c28b48bd8b2a164c68291631a9122e62ca85931a1a458c6ae48b7a8b6324a458cd271886054463e4137808e04da43cccb518c5199e32284970f0248c48ab866690ef517c67647ff8dce32c436e87fe90572ef42b58bb8903715cc2b48bc4901b206c406946919aa32dc1438c8a901b3534146880c903731746278c5b0502150c628480d994e150c65647ffa90235923fecd3119620bd46b247f79a96150c6ad47f5827e27ca3e8cd0b05c232c23d5c7911906318c1718c6e8f2352ac68882e119751d5e28e94830a251afe2c486a5238915462a88f348d6b1a642bc871c86ff1df494a40b982ee0dfc1fb80b88d2f18cc31c85c689bf18d431e8912896b00348d34105820a137c25a467d8d7e051429a402581424bb200dc01b2e26009445f88c500d223e2012c0250cf9006e300801a83a30cc419d81d08c471be4aaf435b9216) (ReplayFast.packedGroup 6 0x193cb1d49ab89222dd45bf8aa915fe56941958335128e2d9a4d3c49f148d26962c493f8934737842079056895312a487d499da1fa265622291929327127436b4991893e248207dc8ef01f50dc6a7583709317034406384ac930b081c44a497983fe01b48b24915922a25e472f4983aeea5c12380c49d14961244bba8b7c885b10b4380977d091925de136817d256643aa4b7c5d52da925961ae914492c3016c02b81ee823304643478caa820b19e4082495f833a07ba4aec03f0ef1216e42d895d1d9e138c75a495d89ae136475d485b90b63b524adc6fb074a1d124acc64f094a1f8c24495ce929b17b42c0867111a2171c360877286330efc18c831711be252604a81ee928b030c32292dc927308240ba83a3036d1d8607880eb0ec207ba44bc5d5112e5c0209bc137132524de09b895a924704dc4ac490f826e26121e5c1370795204e09b881287d304dc1f44905826e5d32478c1372d3523b609b97ba91d304dcbd948e1826e5ee246fc13726450c2e09b830a91bb04dc9b64357826e0d5a451c1371145236609b978a919704dcbcf48c7826e5d0a462c1372995022e09b808a8d0f04dc343467f826e19fa45fc1371e1922f609b9222917304dcb6448b7826e5d4a458c1371d8122ae09b94e2913f04dc8954689826e1a2244cc1372719225609b93aa822704dc0894881826e231a43cc137259521de09b91f890e304dc88a4811826e227a406c1372365040e09b81028ffb04dc45547f7826e43fa3e9c13722151f4609b91388f5704dc87a4791826e22023bcc13721e1042e09b810a8ee704dc3bc41ef826e07ba0b8c20702e11dbe09b86872a391da648986e88ec304dc0ce90f08e1f122498046af826e264c203469b826e185c409467b806600c472e459592fa491a259c4b30d5e148a2c9c2272de5083e2da85ad0c0507b60b497b083c718cc33a413783da04dc63e81e3041e33c40d9859318ae1d5c286877311be35022c9c1e30cf6083c67881371a1631f408683e383661ffa09bc1371aca0be465842138bb61ef20f1c1e3026f1b7409b41e383c635940f6c6e7026d078e09b81e30dce34c20f1c2f5117a04da0edc257283d04de1f181e31a5e04dc68a82f5192d04de1f181e31a5e19ec67d820f19e2325c17c8c73021a06cc0ed8d190a1a04da0edc3e3042634ac3b081db229e1a6c668820f19e2078c6978c9705f231cc0d985930b2a19ec67d91631a4a13740f68c550fd20d341d541ed87c6325c387867b19f6078c69782f918e6043410781ed19e11c3e1f18c970ec2076c8a7820f19e2078c69782f918e606cc1da42138ec2076c8a783e30d3633441078cf103c634bc64b82f918e606cc39f84412886114c38783af1a3e135468c8c55069a084a34dc3e303c634bc64b82f918e619ec67d835d041e33c40d9876103b6453c1d541ed8b1235a20f4c01d04f1078e1f181e303da07a40ed86db1a4d19ee1f1867b05be0b6c65d86dd192d19ee33d82e107c6325c33d811d05721eac36f87d08cf70ae41f1867b0d3631cc3d586df18f91d5e00593388d37083c67881b329221a6c17192011ac91c3e107845919e11a6e1078cf10366083c6789201196119ee33d87fd193519ee1f18d150dbe34c22cbc50329c90f8e1078cf10cf6165c34d8cbb05d6326c0d992010cf60f8a34dc8e90cf71b6c33d8cb105ce0cac3b781e911620c941078cf10d361cf4698469b8d0a083c678899f0a1e31f233dc2ed1961165e2cb8cbb05e2318a2cbc2ed0fa50f8e65882ef1ac9083e43b856703da076c0f185930b2e1d5c1f185050a0e19ec387869b08ae10f422481b901f61e443b4820f277223745418d4718b2150c45b47698f22159c0f1875710ee0f8c28381db0d36115c0dc8449087a1c3c33d979d187230ec615876918791e463ab887707c6141c34d8449087a1c3c63b88b918f1083e2b381e30eae21dc1f1850703b61a6c22b81b9089210f4387979d041e054468d8d1f18aa34843b4c18b16711a6e33d875710ee0f8c283820f0d361e443b48c448f231c3c107875710ee0f8c28285070cf61a6c3fb86790f22135445f940b11321e94408880d18ee51a421f843318d2312c4388c7890231c3c33c887707c619ec26a8c3b28d210fc61888111855203610781511a3e51a421f843319a231544388d208fef34bc4708c828f231a6c33d875710ee0f8c2838505041e23643b487111a5e0544641476998fe0544695469b8eae21dc1f185050ec21da42b387410e1e076c28384f103c6164c2cb93b9037202dc225843f0f221a6c3888d4d150235523c8c3e30ace078c3ab88770a0e076c2c993b9037210fc225870f0b2e2ba457b849110191c3e3ab887707c6141c107867b09e21414bce85670ed21d842ca85971a7a31ec6928c3f02a21c3c3c8874115d20ff457a47918eae21dc1f1850709e231ec1078d250cf630fc0a881db0ace07b40f18457089206e462d80fb1aa2062c06f8a2a8e1f1d5c43b83e30a0e13c463d820f1a4a19ec61f81510a0a357c0ed856703c6164c38487112772506c6ae467b8eae21dc1f184f10fee32b43fb867b0e1e22fc3c847f790ee1d5c1f185070a0a5e741078879118a21dc3ab83e307ee321427885070a0a31ec44a87f6918b1d5c43b83e30a0a083c17c82ed1a5d22fe3ab887707c614143b087690ace18843a085072f3a)) (q (ReplayFast.packedGroup 6 0x26561e688f291a323441ba4981932a5452488c0552d111c8608680268e2f1c4438b8fc0849b280412646a1809e56a227ac4f5024a04a451544f59466048451e417d840e05d40dc401980824fe4350811d293a13d400c89d500e24f4448889e11942142c352817d037e260410381b9075a0d9c390417d8d3e1a949e8832b023a0ed4506817d141f518c1658143128d28362fd8107126a0f0447f87030d360dd24f8c78713d722843a049e189ea158435049118d4200644ea80af016e112c9e8860109ea0caca4e93f90082158436494a1020e244456a849d140d275600c89e10c0213d435084ad140d273e494876e93572adc55a8abb2b8e2afa47ac2c304e2009a3d0cf0721723ff23cdd6c31fd1158617682f11e0d1416412853a86d705ec2b0435783b207ac07f401989ea0caca4e951527f2176403083f1276a0dac00c8017009e01443d08457217a01f406d81712e5e03fc0ec88f50a0a1b3c37089470f3618ec41c83b106ae40223cdc621141a1e6a47ac32b27f227c42f493df0bf25c1a3d0d3f90f4213c4280850513aa13d4195807d2e5e0dac9da801902e2036c2ec8015293a013c4e789b72a2a014400b86e1128e2834b7c85f90cea1d044f5877511ea118450580f110ee060c1af89ab06723dec19e8ab8941b58ec50647a193aa13d4195807d276a036ca8a801906d652744f885e70bf21e8438049d586d63f941b589d4941b55643808333100f12744034a0b92521572504c2ed05e23d22503c2ed1df9275627a89d50d412816088814c93cb251c028807693ab4fe428289a585da0bc47a0480789222fd23cdc4191066222c3328ad48c5f3fdc78082e31f3915567dd82f71fed13d64f2825b00fa279437385d9293a279412d93b500a2013c1b5862f01fe082c36e81d927f200640b889cf002a26dca8a89d5002e1a842aa8453134a13d42be843b1dce1b8c40386031156460c1a68fd51eee3f7c3cd8fe4900f1b8c2ec825b276a1b741b580190d4217e40f186750b8e23d41a583b5058a38cc4038fba8aab176408e85170da21b8c2aa860303c6171c25f868b08621f4c23045558b6a17e445584d30aaa1be4b8084608c5f279412d93b52a2a01444ea80170d4204749fc85d908aa10fc07886e7140a180c71186dd0da21b8c2da85170c5e134c43b876b0ac528169fc845513ca096c1b586e70bb21a8408e85f90f1a1b740f185172bca280e7808a0185f2404a4fecf731fb127d67818f7905023fe24f8d3f90bb2180c3c681e3138927964f286a105f23bca4f7cb4f16aa2d644ab8b4c93d74ed400c8015087610f4219843f27f21764301878d0cea536c45a914729e601f24f4d3c11f61279ea0c8cfe93cb01047d98ca11f59278e057881693c31804541435b85de3b220e8c1d106b5277e30995b893a700cc8f246a18d42096c9fc804113a6277c2838ff71f5a0bbc78049df93a639643b18e7a93a732842888e888ee339643b1c2ef1d1d17963b887630dd1172635d814884233e947aa8fb1042217942e449c5926a1da22e4cfb30b923eba0cdc60703351a8603e93b500320dac9fc81710eae1a822d3cfd51eb617942d346a19d121a84078843f08aa115c9da801927f20dac0b880db2a2a01444ea89d3009e014c4e785d90a0a505427889df1c461b8437387012a4a3a044e28e7a93bf014c00b8019002a54544db86e10dce19d43b3877511ea157443b818306be39b47408e591cf63deca9e41e38c96078a4dbd38304ee598c2d997a10c051a869da801927f20dac0b88757009e03fc10580db2a2a274c3508e23136e276e73d86e71d111a869da801927f20dac0b88757009e03fc10581d90bb217e43c686a10cea114c31d86330d2e0ed449a86870d12145c37390088d4322d434f86a11cb23a3c1da82f51cf927668a3843093af0ff47ea49d587da4fe24e9c36b27f201f44e98e651d8a14143738ec905de3a7a4e9d3b500324fe41b581710ead274679f909b05c640724e7d0f71c460ad24e5c2f91d55272617c9068938f1a2416649c5aab20cfc24e8af2935f26bc4e28e4d04fe3e424e2c281051a38923b7c619086118be0f093b500a2013ca8a93f92e46145c3b785598ab20882304c6090c5d270624f8a84937f2f045db8b9312ae2e724dac9290ac50dae1b5807c90eb1be40c148398782071c3b945e19e023a241708f9c8b933e9c0038faa86d710cc0208449088e4ed4029801727f213542ec84ab0c0616d42f085e906d61414a0a84f10dce43e416685c920260b8c17c8e788b4f3fd47f68fdf1eb63fcc2d38ff686d74ed402084ab1c46176430193f900a203dc224804f06d61b74352972f136a0eb444a83b486d7005c00a836b077e5cbc3c7887702060f741b395550752188c0c1436b8032014c00b89410b66005413b85e90b6a0dac3ad87870dc643e41668371075a40221b5c5e906d61ba22e4cf071df63c1476c8f031dfe169e108800686d716d40298051002e0d2c1e193d9116e21dc1b582ce87cb45149239162800f172430383e50a8619e443a85a710721e5c00349bd851626ee1448e5493730bcc17a8e8e936f1c0419c9558936b3eb47dd82e71e0126ce17082ed200d26be7058f39050e3ba24c1ceef1c2a0a1c7a5417d8756406c8078f2905aa40a20bcc17d02f2009a03cc5d9135a01044c18433094e123406a8078935b) (q (ReplayFast.packedGroup 6 0x18cc4ce83b3167258dc7e148eb965619b433885d50c0223ac69980b70c660eccb778b39922620e2475cb2b0ce219ccb0f88eb23ea54941058b390dce0b02475cb2b0c6619cc1ab961f29e617e433686710baa18049d796ef12261a5c61f8cb7291e081cb0788b111d61abc463853f0581351677b8fd105c63e626a0c3c103dd34f67178ef704fe3dc2699c63b16553496083894b0e852d2e2b48b4a937b384c4de8e44950b2a1486d4b2b895634cc2fe9737165634946a2864b0c9e55aca69966d2c7a58dc782829b00165b7c85d835121b6104c8534d25a3622cac25597371a663514ab58ef9053610442068d950032349265ad6831e7d2cae6998cb51a8234f4595843f1a8a5ba46e184131f9d351625597a0965712acb9b8d4123262cac8d0800b2c6e17e420195151a7a32d42fe97a10c9642ec6e183510826436c6924b2ba34200543c696631655350665a8d3d1a823f642088dc29a8346c400c8fd9081a3f3a69eccb509563fa265ac4ab2e6e34cc3008d3d1a821e3487d8cb49a8312acb9b8d451a66023c6a04d459a7a12acb9b8d330c02464c6a28cb5a342005400596370bf2100ca8a82810bfa1e3433a8cb51b52192c85d835121b6104c7b84d45a342005425597371a6635063008cb5053534f61408d3d0f1a34cc25586752e6e55ac4fe8da908220a6a69ed1b10f1a34cc25580190cea5cdcab589fd0536103469246198c321c1a68dd1a10806002c29e90da9a33011c86d850d08c12cae10c85f91a32100c35d88388717346c5958b2507162cd2362c3c30b8e1b1434496249a77186c3b949bba0ce26ec7a34d399e7e42641468e4e9a6f0a247204d3585160a3471d4d338956180407e8ee70bfa5cdc9d789b69a633e84779828b1f6134beb5a8b7a9a57314c679828d1919349e89e8e069a4b429c7e74d2193fa4d24853840f1fa5347eba4827496570df41cb8b2a9a370e541d0838917f9346613a82730b66594a68ac7890e8534462098fb89a1b36542098ef69a173fd41458f009a13365477c840f1ded09f6665827d1919341677e827d1ee9340e2068fb685fb0e3c1cd839d16690a0e9c982fd05120a0c7714cf79dea3f0417c8e7c8c6f503c67b46318c6218dc4508c5c9a03448c77a8e2d051a3efa67ecfe51f9610347ea4cfb9f463ea42068fa499ef332c9cb8c5299633db47d882871c5526960788cb086b7558c4d2835a85cb0b947844cf1a92a528a676c6110fc53396344890699bb05240f287e2995717f43c685f90da232aa4a0c0952a7d237e1e288df001a005400e973f1281335e13c97410bda5d22655c7fd195533561e282b505621eac067974e99a70d7416585bb29753346137835d0d8a0ca2619c67f1865333610494068a5f14bc3b94cc98c3e171a662c8bf04b933062ea83bf2e5e1e3c36888f10c7e1cac4558602997b17546414cbb8dce0b4a65bc5f910721ff41d84cb5a93e16ac4db4cb181d6042c40b4cad824a04a454945cf8b9e174cb0d8f4c98630ddc37f8c30917f17b445f4cab987e0eb23dec61328f61ef448987350dd132a6154825c994f031c4754ca38eda1d7c3744ca1816e4efa64fc30918da044a64dc6ff0e0624f264bd4b90ff9324e2f58538987f0f043b987d18fa230fa647d08d082237ca645cf31081a3cda57fcaff11b92ce69c18b39281e031c0f741059d3e41048229031221a48340824c89959e2b74562895715b1321e1308bfa990b1cec2ed8c8391e218fa63ac61b18e93206382955c98ff23c43834c7d98b622da63dc63d0c6a1b122d8c5bf0b6218fa521ca43066228b263cc9a705312dfe00a8b7e98ef445c98c4c7586ca09d2639c4270fc531c6ad5964115dd31be09b840898d3258411c4c67a8d6101a631c20703711cdea1b82cc8e5b1cb439b4c5fa852075cae785b3117d3176362877298b71d941b0832498b3015c11f4925802a249262ac137080931460348a4a989f1e1c45b4c4b808e4372624c5272cd93116406823e8cfb44c433e4c4389ca216a274c85b09d241fa61fc6ff0b8d249600589248d871f9436185c69407280cb424c3d8b7609e261dc44d0a3930e60ff8a30986b1a4408984bb029930ce343851a98631c0c2e34a7f892e29fa262c929098930be08991a88e6f1cdc3b94c2b8b12118a614c923080d307e75f8eb9081e363a362c6c50d82171a0bdc92902f6158a60ec6190ee52fd6854954c978b163c1d64bc18d9a1b643b94bb78c7a2cf25ced21305612e4e30985c696ff00740a64b478e7e0ed259ec297050a0f1430982a9144d2ce61b18b05812a523a57fc36303dd2bde39587350ee51b4e36986e50ee52bd634687069403280457a8ddd081a376a57ac41108264132575c3a115c528965128de095d33734811840f20492ad6813930f1b992a6e0ec81eb02012a1628084609503205c4778098948f2ccc1c48bfa892b023424a8272945317d488e4a2793c218fa512c1511d5d288e0a893b8943f1e1c3a14925802e2492467c49114e506ee0ef81d7037521e608380cb00261944919930710f245ca059c0cb078a02cc0ba83e7112a233c4b0882514092876a7e8395072e2c1250ac5d50c26285250dc14d03dd25362ea86130ce609644a693af04f1285631f8a0d878a0aa42f689e09397272c8304a01a0aa377c207904e93c3244c3fe48d1820e23424eac20b01fd) (ReplayFast.packedGroup 6 0x62067c0cf12ed256e3c5895a8d2f361434b44bd893648c20a2c14509793616093801a901b576400d4389844a20321aac38906a9228e1e288a29b031db4bc04d7d89aa5902632c28718c922e630688b89af73964738827f1bf5342e6858fba9af33bdc7e7828d1c5d35de72c8e8d051a37ea254c127003612a23f4cff51f963ddc3f48e329ae30d6c9f34d6b8afa11926b4c6e7064d05663bf81589acf059c9b54d6586720cf45714d61864a580c4244c4389b6310c83c4ce58f1a086c3368ce49abf08dc87b4d5d916a22da6a5c68f2afa4512648c033192125a62b289691369345681a8dd5081e40ea66bc6870a6d33264a586e8996704540f74b6996d22aaa645cc8b1e7e0b5480e4c8b99160b5480c840d20290916620824519190cce19f833315a109361268e7a90f30cb419d8aa289d30b249f782ca812b23fc04a4301860232ca255c8250a6d12a645a8cc8812b025413d438b9b823d741238f02863341fc274907710b5099608988e8824f0c641328127071618045a98aa1067621e43c4831904ca049c1c584ab0c76078c30084a90bf2254c5a98b55129642b4a934a299022252a4abd5430bd6556c201494da342545493a48df81ee03bc0f7487986320994093838b10f218045a98aa109560cec7d448798f1a049c1c58879095218042488b5490f3049c1c5860116be237c43c8b4e91bf18041c5812715420c641328b53066a0e2c18c8265024e2d4c24895a516aa583c57c431989560c62361c6c30ee50fbe48b810286330fbc4ab820b11be095c18c48df844a3104029930712c10fbe4ab825712ae085c093838b07de2d7c1a585ed19ae19444a643ef8716049c5a98aa10656569457c820707de5a945aa431984164ba44ab821724ba28a4919865101960c6446f4cd787861e24318867493a3047412649578c02475c4a6c9d112ae0f0c1c5812712a60d1436886dd122e1f4c68a972d06f225324e8c12707162d7c4ab832b0f1a0d145a98879072612a4a938b5492af0e2c0938b4d169e0d2c10586e70dba17e41f78b5512ae12445ac85c9226212ac4e84c2d985a57d45d84cb7ab060b223d9cef50f663d5a61bc6511dc127661b082ca9397258411e49858be23f0a4b5c9d90b8d24064e58f268d670d84462415f986e2ae2093c15f0786090c3c686bd2f6e17f42fc890110221acc09387670ca219b433794771a4a4c1cb10956b0fde252c45a9129036a0eac162973c824f057c35e83c3120220442fc85fd189e27840838727024d1ace35e83c3102217e42fe97b70f1a4ebcb7786b313c2245c45a8d250ca250bcb3196112c5a0eaa480c4ab0f1a090c0af88790bf25edc35e8675225e192c4b580fd2c421fbc483890124ba02dc05a8017076a2614b12868529262ce68568fa10ac239f24c2c6e7062204bc80d8fba9203090c0af88790f1a19d4325896b2c421fbc483912f01fa55ac480496b8486057c43c878d0cea192c89793af2dde50bcb318907120358444b5815f0d7a261419389012c3d261637386dd1fee3c0417a8fba92d75edc1d648798bf217f4bdb86bd0f1a0f0c339866d11e21acc07e962108ae111405b87ef196e241c43c86890d8a0ca4373896b1bc91ace3c686bd078623c433686730bf217f49d796ef120e2ce4344948f2a9e48cc11e95df2cf908860bb8220844f0ed44c283ac82bf12ac3c682430716335c0af83bf25d2549410586e70dba0fbc7f294f104863d6c7808ff7048e0b8c17c8dbf1f3a3a249d78e472cce22020afc24319ae475c359838b15722e3c5ca8337044e3d543738f5a824f008c1c5801111fa057c496812f024d1ace255824319ae0e2c6aa83c70d660d2c7d686db0d9e17f42fc8d4b19b65b747798fb310225bbc4f0866d297248046adc2f91cf5352e12186b3071635541e3815f122e0d2c66d8fad2c5a1eaa359cd4b071635543598c2d078e35661da8fa099af1e3410b90e924661944b9b9513219a2ce466b4d4b84860f1c1a546b3895635641bc820704861acc05b81df0192352c07e43efaf5e46c4be083ee9ab30f1c1c58d552a5a477c24785671ab21acc05b83ad2161356612191df0ace1acc05b80c902fa469407e4d55867e0ccc55b4d53871a2e7a6a8c6db1a2333ac3fb4d038df21dca63fc7670e8d30de5618399152108860f0822102ea31fa616c39307222c62595d05f1bc2104482b48d391a60ed24c0cc41130209241228c2c9537351c1934981988230dc1238c94929b159cb6848eb96a62a8419a8b4e91a3092c1228da4901b31044064639aa762ae230cc17d075915463b988ed0d0e154430c438b965618ec31c8b2b0ce6253422b8fc3165618e4475894d10f24e144c0867315364c1c97485eb1e5a2344103838a90f319c42ea867323ae17b443c498191d625346da86391656115c7da86731a212536595866d0ce2175431c88eb25d2041c4a68633016e2ce41c5494d8c722cac22b867311d63ed47dc8d031656260431cd61d165623ac14186130c6e041c31c86710cda253459c92129233041c0de81bf007e24626a7c4cf0e3d35361e18849004e07bc08a83289a9746940db4d49827a51b2653c8b1194d2da65bb833516d1286e43b8a1a9a8f2404b5648c7918e14e42e34039807237e2699c651285d267671c8f0704fe3df2475cb2b0ce61754338866d11d603f422b80b70c76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c01f807b00aa391c09a87ff2dde01f41288d9100f216ac13d86a70d3e1a9436a89350d9258ec67580ef01ee014444a88770442154a13dc25100a600fca248e4700f6084c3ff8051128e01f407780f7112a1794132c877033e4e2a109c6e700a6391c3ff825100fa03dc01f807b04260efc43b819f1b05084e0298e470ffe094403e80ef01ee00fc03d8051112a04d426a805528925bbc1a586bd2a9e36b4a3a91450342144c22484330b4d014e6f182130db601f412884a70426014c13d8d910bae58ec30185b5133e344439286f90ede118a109cb6704f601f412884a70426099472380f71b221b941a583bf07ba047c16682c9138e59a41e6835d1145084e13296e104265cbc1998fac84270994723825101ee03bc1a583bf0f1e0f741098a1b2cd2047a132c2510786340c29f814b11be0994aad91172a86352c652426587860944681853f0296237c35e86e5023e0f0c6a59561194a53fca668c288427545433e811e80a7099436d826504f601f41288e47089a129c29c967300a65cbc10984e59f963a242728ff284270ccc2a8405384a203dc6c886d906960efc1ee89a10426243c029950e8a7309ec13283c3217a1fdc36a867f0e463182132c2511b2214e47238265089a2d9c372834b077e047c16682c9138e16b44ad960684cb094429c827b00fa129c5b383c304a214fc0a588df04ca58f46528d4b023d099637283c304a2052c46f86bd1c8e03dc07786d304ca3294aa18547202e1bec46242658ab209922a3c2511b225e2229ccd911c8e175430185b50a720b3408f453987862d9c03e82511b22175430185b5217a151c8f396ef0b56244c226810313364e0c3958da50ab509ee13d86db04f610c63738b66883f21e45b28c8884f7135403e82511b225bbc7238c3b0b56107c36e85d70daa1b2435289352e5e151cb6a963b23ce129c21885392ce6592413d8ee7066e154229ccc5d0f2a44248c1834d0fd110c629c81e70861107e723807d04a2129c08f9515083e37549a882cc987709446c885d50b5630ec352863e9aab59cc3428d41822a04446a082ca9a073a247fb84f785f23c02218c855276613dc2318615086122c617988b0983b361c7b64acf867a0ce455c4a079dce0d7468048b185c23e5a2f9c33d06720cbc567425184a217cc03e961f29e633a44588a068be7094403e961f1f5253cc2f982511dfa33a436f8feb11620be474245f39fca09466f185f300fa0d5ca79961f11621b6c1288b678ac2356a476c3bf0ffe082447691948be709446aa807d06ae587ca7985f31236081c72387ff04a236447d68cfd2daa175c2b049d5aab20cec57345f380fa587c1288d9113aa33f45b395430be527561288fac8aa33bcc73d82e11f2911a63c58d0284a315441288c1d00fa1544b778e4713aa01041df961f29e6082c48d84690f1e33f4bae8e0a983b1544128807d0aa25bbc72389d5077e587ca79820b12364ebc4408d9115ce4a4459d81211d11243e1e6867e8c2b185460e48ed833e243a2a8c6e70aa201e467e455180fa364423486e70dba4ebc1a586bd2dde391ca79961f1b5a1b8c1e197312f065b54b7496e124ca17543b988ed08ca16242a8834d023e1fa61b487e89c27531c7444e0b80aa534ca1688ed24c92b9e24e849115cd379e090815a9b5b0f0c6d64771843a3962234cde708d20946128807c8ac315843b84e079df60be47414dff85ee3c1a6fcd54b154122c672388b100f937de16f82f51e2111a62348de308bd11a66f384691b2201f4b0f8e470dce175485e96d50c060c8403c85b50bda251c166845d0b2e2d9c7428efd05c23e6a5b3d55906722d9a234cde700fa036c3738fa91de638ac7d380331bee27a47d8910108ce11a4a8a8fa49bef379c3738d910baa5b5403c8cfa940f281c7424d5b9de6356c7d948b1a34a22c43ff4dada90a36b41944def989e0d2a6f3cde31bce33f26f4c7fd15ee041a6f3cd911bce5b526d6c03f1b5a524a5b3cad5092e2d9a6f3c5d508bd378eb9880789bc30434b554d8f8f1e1af46c74ddf9dfa3a1417c8fea9b9b0ce419e8ada93a3373452c48c787861af4478411f93a2047a335c66b118d377659692cd16350db601d836c9bb71e1c3a24c5d87863172475ce5303123b422add6e10a3a02ac0df8b108aa71dcc46f91830ab6154c2314337866e23aa6cbc03b1b2d16ae2d985ab0c053756aed921a9aab5cbc03e43379aaa2e5419b8ab89ba31dcc8f3974a807300d401c436d806600dc6ff427b84f60f043b9836d11bd373e02a94fe9b9b128c5dd49d591de27526dcc76d1b631d9c34888f69b5f25f47734b6989ae427a25fc4bf14152d9e5548b67066a2dd2199cb6906662fb419b8ada9b5b081c4404dab9fee3f2c2718ff29b4b18dc57b82829b4716b431f4da191ee122a6cfc8db0569365e01a8e02831f063c7d742b3a3060e22029d3f500a64fcc06582b29b27129c19042899e0238cc1448fba9b23049c03e4d4f89aa353a6c7c3452cfd362e0ea81b690731e3441c48f5843223d20b5c56d02d536262bc95d08173129405c46b5873e1ad262fc1ff2a61004e4068012985b0e3cb1342fd85fa30b2153c2a718bd265633689949183173446044938f06124a6c3c03528e1107e2dd841e915f20344574245848a336a4ecc68d13b125de0fc9190885b194c216407980f2) (ReplayFast.packedGroup 6 0x3f5c2078fcc85230a444474aa58ce628b2551d4091a7652ea51bc49f148128b67d18db308263ea2514c92114a9282637d83aa939704ac0ce8137004d26f610181f914550a46414829093771e5410949279926171c4938cd693471a1c265499ba0023c641719036930343ec4d3493f934641422f9c5d927f5084e2f982128e0f186c38349158712272a47cc27b0599222622696b28a47148c80248138432204a429d0ad133626ec7e0481390260d52422c77311561972010cfad00423a223e9d23b11211ef624580d524b91c062f68e908d7f146428e857d22c51ab668c845e846b08d401346ab8bb2235234dd62521d11a066e18d95051a35ba305c6170c361fda2fac2190f79149629289151a6e3c8a292c9151a6a5c521ecc3d913c1091617a90268427084c1224523a08a0b8c78f442da4ba005cbd443d98c6a1afa1aac6d50d921ff433f899e80f70d543e9842d1f5a2684197878f0d7a1ba403d90431b360bb41ec92391b1910b61aa8fad13421a6c197878f07e50d562fa860b0bca328c3ce8fad0fa6159c4de8a0906f21a0447c88d1154e1e3c3b988b70d5a1aec5518aad02820d54093893f145a127c10188450b362aa4435886710d2215c40591590a4a148c1fd84af085a2abc9ac96bf154a32bc5474355954623445538ab1093a3a54b5b8b65074a0ea45528a8f05760d52340c60b1f5a17d45b58ca30f3a01a4340878f116e5cbc52146818c163eb42fa8b6b00d20cec4de8ca30f3a084c5228c4f169517d63058fad0fa608744de8a0916d6399c1248c5709f2143476f85f510a5182e4448fad0fa633ac03d801b0c1628b424f87010d561a043fb866f1fc91a063408725133d23461c791c291131a6c7d645f5a632441c86585330a6a17d479d47d39f5a28dc3e9869b91a2283c444878d003626042eb86c90bf228a434089170b8e267c478869b05a528a62fc86c90bae26043fb88b50ca228a4342804d2c4a3b82514c5d7116a26b433786831d9a32d2468c127111328a444488d09453366c1248edf1113175c46a47d391121f4c507d0431b7d1f4e51b86c91112006c675860b145a127c38086ab0bf228a45558ab30ae63fca355caab04061b242eb8ceb2c76083c3018ab10fee1aac2f685eb25021bec37c8a0f10ce2a94557959f0f2a202c1c191cf26b22b4a380c2030d921b542eb8ceb0d3e1a94559877d0b4221b44468701156217e448388b5102623c416947018c4e1992305c33b0d92006c675860b0e0217e451485d719d61aac5da86810d0a1f4c2f0824f2a464efa380c5d719d658ec10786030fee1aac2f687270df6283c6e4879500d2290a305c5d700361a7c30588b52c75182e34f801b19d61fdc30585f9120e204c30782d28c1733ac3fb86eb06761a945da869f06621b2436a85d70c06320c2f58d0b06f22adc305848f093e1c0255bcb8b149a1e0455b460b8bae180c2f686d50d265e543058b6d16061e546578a0e976b2ed45224c43894e5dd2444ca3700f7049c67586930bae1b54364963b0ee61bac03d8c8918862ac424e860b18c22aca305c39d0c4e182c44486649913175c09386030bda083c4d0832f07ae1e541b08a0e988733ac36486d5024e175cb1d877300f6083c62186ab18c31c9c6854c4399d61b2436a81270bae58ec3b9807b0d4a5cbc19d85d70c0617b467586c90daa58ec3b9820f04262de45bd87950c4e0e74507836120cd2ed60348dbe96df191cac44b6b9bea0bbc6cd4a37946e3eb2567c5d92da928de2f28ca30f3a286c5da801b146e2b3c3c687d30ce6078c49f4ab780d203a46cd828d1be528de3ce972d176a328c55b8a1b214a2dac10e833d1b363d247a2871100d628da5b5d0a51412006c3ce8ca3156e310c3c786e9116e1adc35d8b65120e2d945218b6b155a2a8c24f8845155212942178ec5294634e25b5c33100d22dbc5b5849f0efa04fc5fa4c43875a2d9ca918a070f420bbc61dc2d91de12ed63ce8ca3156e179450d8127159e5cb45a54ab793421e3c45b832f976a0cf41978ab6976b2a841988b4e9697328c2f28127159e5cbc5a54b6596ca0cc49e34b6596da189c5b74b4b99420ed2567c5ab0baa18fc30185e915ed291e06595ce94373eb44ded65f1e520bac7a449bb85de3bd2167c27b059d26865678df8933742b47d049159c763c5c146902a921f23dc24248ed8aea15cc5a548a38c8e2f5243cc921175d216e2dd8da28fff162423247e995ce048459d421f9376087c4de47c78efa52223b0c2f52d31087e147821e8db322945d44497892e42521afc31306be07ba369c7c7122915660ee8d8a80a7156402995df00aa01f40798ce919c6103403c8ce08ab3014caef805100fa00f43b085588d4f12445da455980a61564aef805500f115662ac85a78dce156e36d8b668ab3014c03e80f32bbe015467e4553820e06bcbb945478d7a35320d1c1ab034607ba29cd47b15ee46b220fc2cf079a23120c6c18d21b10cce6ff8e5886331ddc13dc11119650996b578a471d41094618c885b09ce310a122caa3065a2a9a110ca8f154a1f045594213867a5a8203dc5db11e21c8c31f4053a75e094403e8053007e5bbc723807b289204d402a8051042609ec110850907da251c2538265078a091420f8cda84cb094472387ff01de03dc01f807b00a22254132427b8ffe0f5c0d988ec8443)) (q (ReplayFast.packedGroup 6 0x1256a4f84950b762402152cbbd17522ee41528b108b9f173c840405f842e017c0134afb95f6382c57c4d2d8cba37a2691cd231a59397e978963a9caf1d0450487489c9f1c147274e558df2566a450c1071142376a728d6b51751393e99093e09c430ed41d583670e8123e613d88f89c331a94b7e4e17a8065b624d7c56d260923e647c83cd138d099e1338e21081e26ba70acb9f070a2c32634c3bf2a1607046344e11876a0eac2c486fb2e592ff61028bfc9c1f079408d80d081c307340704e0d96b615ac5af4df986a63b9a33ed3510cf937266e4828284fb09f466f42db85b639e26cfc22d268536366bf8d2b9b1a371268ccb6521822722650c6350d8530e60f881b92cdd2ff61018c38916339f44588ef4938f34644e34bf189c6135c7f84ba5a432316415840d98112036257dc39b07062bea46cd52d1751218e4318a96907740dc1719000901b3284b9147978ca2467a359c94b1226236209ac043026919e68588df88a7704d4a00853a8c6f3fbc26e8ffa8c631e043fa4543878618c2288d38b167112de4068d9e88d31d6c35940b99b0a02e2210cbfd17490aae0589394854f0e8c961402f877e11a2016c77f2e7500ae1d28bf0800f18dc695400583be0a9a001c617055500060168029005e3824030802b1c1e17cc2888e1909fa384433c84d5000610cc706850d1c2a150c25b8797000200142248e17000e169441d84208e43086c3904b9384322e4a4fcc01b024e27e24e6c01b024e273248fc01b024e247a50bc01b024e285a4ccc01b024e26624b9c01b024e25ca61ac1e51869330685e89e0993f008c64f4a0da7a233024b4c92912d102ce10b8a0c815b02b40594a8180e62a024b8c78712e11fc63f894029a3717ac68d46318f1218c2668c21919a1001e26c80068d671d9c3594d258f0e3492476c8ed284d39363f18e3a94ff46fc2518a7e9c834ab44ad947a9c77554ca4d4ca183ba07946504e2985a2581a712c2b5173a077c8d64e0b870a2d42592c39b185a0e0c5924dffaa3607949ce4df9813237da5fec38f07060e745fe4df7825a04ac0134df58c22265a6ead593175d14ee084853a8f332c3458b8799147137263099623255936f64908ab89a0b34147dc4d5b9ab63d7a4dec1ff1379045616682cb022a466a155c2ab2b9d36b630995ce85bf0b7c7784da9845a556a360c5b50d8258926d2c8db21d514be01a9314848b0914bdf82eb05de3c9a122d7bf048a3c7a27cc4f90a5d27ee13d82c8939327244fd95dd1ccd05ce0f587750fc502660b9809893933abc4e48f289b471f8c2438657081136466bf8d8d85f236526c5d3cb0371360e7ed84111b89356e73682f91db113867f78e8b09c23fea6a6cdc51b8213646de4d4b84b6014a48cc44d123135060d3819f10ed34ee00795729a7303442454d379e0627fc7e64d359f8e27fc77e4d1987820b22688d04f13fe3c9a639c02701a231ca27bc4f71d11315e3ae8c5725fd17be2f794229a070344499848699c73f6cb8d8dc499b71b9cb6c4c5592363152202c4052855335e37396cc915f144c48284d2880b485c45740d7ae32034c06b8404915f22bcaa185a92acd32fe06f87a2996f3c1c7af82471b89272e0d289ca80b3016406c4905ad021472156d439120a0ab465b4cb5915e4faa297c6870a5d32ce34186850d3e59d25fccfc91fa213647e642dd85ba22c47784b6ba632441ca15497597f20e1459748afa42e550c4579709055d1fce0ef81d7036d0c063f9966b06010bde24f849d14950346068897483530bdca3981a885a31d7c16848e38eba238a0d4cb6b201906860d481a103dd153e0068cbe8a5f5d942a7852f16d1328604c8824992722843a24c89a6a6430434693a898df1be4a9942b3856608f25b4c687235d1d867548b6909c61d825b4cb6920f9224e44996ba98c31d7462b455f82ee157a484c4371211315e3b2876d0d8511f622e847d2e3d30ce1de97909127224c33249a389960f344d14bb585960f344824b6b9bee407a5b2cb6516d60b7c7564b6ba0420b6c7a44b65a0d2403c1718f2892033504166476189b241d217bc9010ec23d0417b8e6490eb08ec1c486fb044a310411d823918d20e2400a801710e91596494856496970054a47402584060092575c8a10e852b4e2818464956b04dc0f786af01a2009a4a4c09112912a960079520953f573c57f4a4381164ca2462c10d11890e5e5218397152d290e1ca8aea8523138c388829091772b0cafb8bb08e0f24845d84397872e2a7a1b4c3690e0d1266b5a8ab884c724845a942219472126458741438bf208841e18795128e1af4aad81dd03aa050c637824f0cde3f0a127c78d024e006c41c88c48443180411083bf0426336a110c6010442084c1314221844219cc131878d229e082456985f92d9a3f0c2b081330eae14f420442218c0201ec36782630f1a453c104824f15a617f42fc812700362a94247866f0f5620e43fe89d9053e0884521806911752a963c6867521f63f0ca69875716cd098e1278ad30c0201ec7d98a2d0cde1eac4ec8262849f18041278213154a1804127821315a61e34093801b00f61b3c55a866f107224148044ab58c021e3409390fb156a0a7c4d3968c95a7180455bc6db00f52ace7e08fbf0e223ef2124cf57049236d2557cd951b5209fc6b74aad8a7a30cc9a54aa99b82) (q (ReplayFast.packedGroup 6 0x5b12152c6cf0dc2140c27788f1194d09462ff85fb024e1844220893d228e25aca33801d2f46543ca54851b22a21b843434159ac3e0fb426a894727a2090c093817108be11943ff8d6b0ace519ca878ee7137e0ed417e8d1115ce55640ac8b3a848b0d5c2fd86c90daa060c49a861511e2117a0c1c6db2c3e251c9e885be81cb039436d801f2a2a33f2072c0b7003e5454029825b01c903fe04a853e81cb03c4075805327a2049c07f818315ce5564057833b0756178c1e08817134a09ec072418381fe03c40758d712d2225746468d5705c6341a07fc0af020e014c9e88127048a2b9caac8b3b06760e4459c8d131349025635d8504803f014c0388073019a007c04d80f1012a1b6c36480ff003a008c64f84ab2f0605ce36d8cfc81ff007c02989e3003e02dc029801f012a041c07f86d50d921b6c9e881730306049c64283b50e7a116a0c1d6e919f905ce08387f70e4e0ed207fc09b18da06bc9fb4095803e026c029807104b6025407f877502e631b42f297751266154c29e978281ff0a94029825b003e0254066807100e6583c07f84431b4614f40988b6681ff007cb0782a50dc2014c9e8809500e601c412d85fb01e203fc0138381020e086412c82510f2a0c640c1832108b61d9c310855d084d060eb07810701fe0334211844506e25dd43d5852b03de0d9c0c14371820e08643b383ab29720dc218cd4252ce2234c2228e20854b014c12d93d10bf6007c04a825100e601c407880ff004e041c2e180cd0486328c3ce977506425e0cbae86e90f0e0a94b9287f10886068c2ab844509a213542cc821913ea34da152c2190a6e07741bb80b70762041a128c0f10136086c3bb881701ff5d84abf8ca2812b007c078809b019a0c6402980cd00e2007c078801d0136327c03985ff004603fcbba9783277a20940a2975d064202dc370805300e601c42ff80cd01e20074011809b193e03fc12c93430bf602543b5869112150256029807101e2007404d8c9f00464f440f789a50ffa4ccc30a88ff012a16441d7844504a23dec15240ff8eda240c6d8401f819a014c2ff93d10bf601c4039825b29e6587c1ab80ff040e007c00e802311fa16ec47b8ca308fa130426187210a36162406b447d804623dc3b6801d019a03fc10394f300a601c4039853f26fe131cb748db10aca1c8423e845f0b221cfc59c45bb80a653ccb0f8357019a03fc103801f00465dd4bc18145123e16ec26393bd0dc204cc653491f8642242e212893c91fb008c2ff86c90daa23f4190867f0c2a24f247ec023196623da06bc3b51671007e029825b04b2587c4a393d100e201cc030801f004e086406b8ee712fe23f44cc8987027a0cd4ac040d780a601cc038801f004e033407f820703e2096c12c961f128e4f4431080d70846109e4858127084e288448f83351399242e142890b16de27e2510c10706f2109c51091de83a307442f145bf83a23eb2213c10706f20a1432396b081af014c0398071003e009c08385bf024e117439f8996803f033407f82072c3e53cc02985ff00e201cc12d801f085e539c213925118e6244cbc1845f08ba2ffc36d853d0262035c59c4bff8ebe1ba45ff85369c1f3e8c4ff8ef29c0327fc2e88f830f4638f268ccfa31de63ebc7d984e313fd329e011811b0d1224f263fcfd113fe3c1a62bc75f18fd2cae33787f6941301f403d49fb8baa27824acc0330445035e4ac873b01ae196c4ef811e81af503c4ac821919422bdc06b861304324e0cae7801518ae123206bc0d70e952566309895928f5209e413882f21ce1e9c68791e508ce512a46ec58f037d21e626a89fe82fb077c7074117aa5203e406588dc802705f408b86e7002603f405b845908ae582448281328027045c36886e311e21b9c2ff85fb02fa049c25388d9089254a44cb8d2d0196004ca7d81330eae57cc70b4117868e05f409389c9022e21e4103930b1ece1b9c3718d1916ca0f3408689c69357163c3a44879822e4f440be81332dfa1abe37382fd1f75045e4e4834727a205f408e832b13f6081c985819f1ece17ec37386d10dc654a407e86af2e46123c70a8ee71356045c43c49fba7a205f4708813293934f440be8043016e236409781330eae051470896fd05fa1b9ca018b2a90f3049c6de83eb10f1268e3ae95b091b3010c05b88d8920354a4a858207194e53ea475c5030a0e118a46cc0ed01ea1de23f4c61b04ed1b6618888d282fb05f437389c88317062c70088ea83173abc722818b20c905f69e882570656049c2fd85ff0dce1b44371817d0db223c43f480fd2a165c9c25383ab1a5a543c1ae811e8fd3114422b96cc8db31b9c19587e901fa542c24788d90ace163c22385890756047cb708a070db123666318a092e591fa637186e7016e0eac37d8e6d2e5a113cb66417d86f2049c1da83ad1906081c05b897b261605f40ba8f6701fa54a435784470b16123c70a97231dce268c38f88d88dff049c3f44495893a2c5a1bac9fb120205d437f849506e939b622b96e499431cd43958ca09c2b31d41a98772985f156444a4a058cfa28122d7c7670b5e48fa616c517088e1462592cc2d164a385238bc2cf065114a62948c2e8e2b1c5438b8ffc9cd73fe43898ffa86d31a241b487729ccf1d7c3b387429ccb0d744fd4e638b9a449c67f4b059a022c14141492392461022705d7a7222d) (ReplayFast.packedGroup 6 0x27dc1ea813300a6431c0d78117141a3b9a0b9c49d07d503fe5ae8f930c6103de01f804304164f441a28c69025a03dc105878f07ba0d149e880ff008600fc1df950b2a52246c07e848f0382002c08e832b02e60fec9578e151dce2a845a68b5515f22d3c94181f3027a49c4421417381ee04cc01f80432a520fb410593d1068a03fc1df950b1236070437393bf13dd03fe093820b0f1e28341ee40f7877e049c8b893d10102010c01f80f722e2082c1df832b0f1e0d148638c69022e3b9c07f812d8dce5b6a07fcb4f154235245af40f7807e04b40218047077e542c1059529123603f424781c10f1e0d141ee90c70366045c2318ee708362e5c5c88bb30b262d5a077cee7140e07a416440a785920b2c00e8c3c812f185442240819172265a01cc36d007101ce19e8b98803f014c12d807300e209649e8801f00324fe4253960f012e587c4a38080812f129c066843f015e368c190853d028a328c01394a1020d020602993d100e617fc00f80192c1e129c06693f900e2096cb0f80970b7e020204bc01927f2140436d853d0a0e5e0c6d1848b087a52e406b408181025e0c2458da10d3e328a040c1452be623dc639401f812e06440538081003e03cc02993d101de3b9c07b40ef803e025c0c880a7010203cc02993d101de340407bd5eb157103be00f80530bf617fc07980a7094e086417293d101de2f141d540ef8432007c07b80ef00a617fc12c83c106ba03fc25b893d04e2182c40b81730216280a07fc01f00a6086447f83c111be0d941ae85fb0bfe03cc05384a705ca025c07b80ef27a201c403981270d6e060c013814d04da0f343f287fd10261eac4d184c501fe0ed20c1c6b706ca0d741e0810b02261a4436d85e0812f064402993d104b2096caad801f091e091403089470276060cacb886b1066029c07980971dce129c11440978322014c9e8825904b6556c00f848f048a01844a3813b0306565c435883311ae03bc038807301ee151c3ca83c3014e17fc2fd809701ee03bc079848f00a64f440398061094e0b940e882291a02281c1d642299756489c5d341d18b1e30ac3bc853f1c2506461148245014e020400f805304b20cec3c280f3091e018412881d103222afc95283fd094e2aea128c48f024e0942172c07100e6118c04b91c128ce205c4e784c906d508a600f84a700a6096412d955b048a029c040801f01e60cec9e8812715aa1e1424781d1032208a455d41918f06448c0c84245803e014c9e884a7014e03cc2478259024e5ed410281ff0f02074456c8229a476492a07fc58b11964df450140a7803e03cc24780530bfe4f442fd825900e601840938621014e0e04b3788fb094e113421b951518725ed410281ff0f0207443308ad9111620cc4258add0d7614ec29e835117262032053c6210102007c247805304b2029c07f822904890a963c384df0c6a3322122c05327a205660938ad481ff029c040805327a2049c56a862100a6096407f958b23cd03fe00f805327a2188425380ff003e020431080a7094e123c19a815928f1029e3108081003e014c9e8825904b60184aad89470276029c19d93d10c42556c4a3813b014e1e142478127048a09462538af325490916310848f045351e40e8c6410c8e19148f384a7158d029e247818328f2029c320864723ce2b120c1c48f024e304c2538c0910620ff43a792a4814f123cad0864123ce129c07f4081803e129c029825b04b217ec2ff801f030603cc12180db2a2a020436d80a71e421b6c81d86db0bfe17ec12190350db6049c06d870b0faa1f6c3ef87a51c7e33ac7b2822913a6204c14b9151207d029e7908f8504a2174c7d14081803e014c12d82590bf617fc0c180f30486036c0e880a701023bcc15282511922387a053c0db00a6090c079824501ee03bc77982a504a2333c70f8f870216029c7008817030a1354bb942518f4638aa122cef3048a0a943d18250854b17442e99036848b3e1c17c8e7483a3007c029825b04b217ec2ff818301ee03bc03880730486036c10c81d1048a0a942a3802706320d9c1ab8c951e4a397473282e486af086418c870b13fe1f6c74e87a506ad0d9e6708e651d250d5e0898c9f2866274c68e431982160c246708c951a4627fa152c0f30102007404b846307c6173c09380db054a0db411187db0f4a20b40528e3d1c8644346fe42a59e4638147928f191e3a397433d88272219094672182f91bf909160e88219003e014c12d825901de03cc039824511fe2ce4804949325f6162c42c4245a32e53a4231801d1672165c50d41d180a6090c12d82590bf617fc00f8183089a34620c1c0f300a6090c09388ad13d2001ca3d8fa31eaa38ac10c8b930c26137c34e89e1094e11346968fb31b9e3ebc14b8fa50eb218aa0b9c6cf0dc2598c6e84159860a191c5e540ffab120c1445140e5824e2b9caac8335100d007e00f951502e6014c12d8259003e03940c181592a2a4f4403982451ae20744a00854f25f603fc6454245824e2b9caac833b19f507466b892fb0a45060eb0f894727a2060c0e8415980a6096c12c80e52c3e251c9e8824503a2014c12d8259003e5454072824502b2587c1f6835729e617fc093817104a211742c4947b01ca014c12c801f29e60d5cb0f951507da096c122815902e2094422e85890bfe4f442fd950f150226541528de11862)))) (q (q (ReplayFast.packedGroup 6 0x140c22d8569034a006c0588df70086272c0d792d90a1213cc15993991a7202244be876710e24ea40a386e70a210ace54182b327c255ec0d442b3a9b61dbc3d54211887215a41e585090a0e140c27984d50036010c37386e10d9e114415984ad0112182400a94612946272c438819d034a46543a5814700b60dd466289bb0421182600d80430c62042430480268c6315a40218871003a1826058812e8113006c2b481d703ca022406a8608856715a4228801b0c0217e433785fd028630fc4f58a0b15460acc0eb81e50112015c304cdf714850ace2b490eb0566005402d88708bcb180437085fb192615322f1cab30e2a39aa26bcfcb09ae3fb22f0c5cb0c1116ee0d887488b1b4b5462b87fc8ad3026c2dd87770ad232342c68cf48b7f090c02986628b77505467545999882089402994150b271b9c0a1458d85c633622b4c6db19d515967818e35051a3fe22aec7750ebe1db43368cbc81ff032c07f437781220dda2abd14314e9000e04880030fd2040a1b7c17519120dba2a9c4850006121a2a6c6e10d9e32f229dc1dd03c22bfa1ddc78b07750c160938305154d0f6e6ec82e31b8d0eee10583da876f0eec1db8b948a6f0484ae6430596f20c145ba45358d4a163428b453396fe2522297c75d062a271a1f9c78f068a0fca291c2252ab501e630080788a0b31842994079824e01f403c86730a0a379203cc12700f201ec282867308ae33ac338866d003617e436e8103038e1a5c21e868913ba14bc291834505422d92297d4cf2db6484c63c8a408a475cfc5a587008a0b33ac2ea807b0da219cc338866d024e006c08188f1120e1a2c291843d0a09148e2f5970319ba249a282c6732d99140612b86aa89d3011c28392fa899b00646c092bd003600fc69d8d388993007cbb644c7821e4e9c29384cd0dfa05fc23b87aa898b09640294303a65e28ba03cc30300f113068a28ca509d10cce67b89b9066512ce4b0973e892b184c4cb438d8de20e34bd6448b810a43bc96992be88fb236c8384443820e1e1c2fd85ff15d5109e323950087ff1a7449e43eb80fa050a1f1c1270036245a1eccd8b037d03ce01e80f311790f363a083c38dee1bd449e43af97f22fc431b43819f6238ac60e8fa286ff00cca0e895886ef5d3c001877286e3330c9698c4c86d70a0c055802e86cf07d4050921086cb00fcaba4357876633341d64351837e062c01742e5a2624f849b142a1824e006c6554191912a1c5a0c1c169239902fea6996d8805f2a440c18b17005e2c643be81ff093a553443588730f72208c05f819115f241b41228b092f6e2c320c8c0bf005e2c643be8183162e1274aa6887310464eb49e88b0c817f02fc0ff8a3903062c5c24e802f16321df4aa6886d0f5e01a41a8827129122c3c6cf8331161102fe51c8069005e2c643be8183162e1274aa6886d111a1ebc435883315f20a844c6866501d210641f080bf0a5d060e0178b19024e28e40c181910c022be403382718efa0dfc0e69378832318041b2407380ce01ca017c18305ca2be40178357161a0efc3c48191125a09c458986bb122e1dca138c92d032200bc0c182e515f20d5c58682710d4a0dac584836703fe05743da87b9100621ac2cd856712b65984585436b922e313a1b3c2e506cb0cf457c402f85ca2be4036818304e21c240ff8191125e24ac58b878112f2565c435886d10e61ee44198857111a208c8368419048a2c2458683450d7a5504017853d162a2c4c3329501027e0ffc2e58643096621f2172c2e5161a09c41df8191125a17fc2fd83d90ff90b9619d8601250a2c5a138c27103060b94586835715f2180419d879886af0cfc4904335827a0cc462f42e585ca2be41388183147207fc0348335162e4a04435886d0f721ebc1a8886516120cc49714351a19e2c1a19ac2e50c022be2172c3bf04e2060c58881ff032224b415082e5161241b43dc886b0b3615a458a863b06331be44b842e58f160b2e48b88b6854328e403381ff162e1e04940916522f62514433886d07f62c1c587950110ba1ebc3a58755131a106c21181cb162a15a42a64271830609c40938b170f024f4457c951700da0cf496b4271824e2c5c586825186764a12122c33f054108a6029807a82bb04fc0ae419183222a42110c1331d1106461148a39044201a458b864f03222c3c3e38b188453049c58b87810c8212548bc954c84431e0432092c0832307fc49681270c9e192c3268a3904422c3c061894b0c022be403380e70f5e21b4b18859a8307125424f8127147105ce02980fc81ff014c08040fb89e6500207bc6e700a603dc9cd80fb077e236207dc0fb089203dc9df818312a6064207bc18301f613f407b811d04160efc195812702e611243bc812f03be079406680ed045214d49df8aa101fe2d620b9c0f7025e454c0c180fb023a0cac00e80fd08ae0fd44db834505a605ca114c20b077e4ef462a4173824e2a845ae8b4f027a05ca07dc053030603dc10583bf024e230c2d5878f068a0f740f480fb0ef204bc11480cb019a573c0a2817f1a4103ee02980f7041604ac0c881af01f508a610583bf0ef204bc06580cd028a27ba0f4c12703a3014c4b796d88323014c07b820b077e04ac47788d901f1060eae980f7023a0cac093818315422d745ab8b5f0ef615cc24e87f52b962d645a79401220d060e10583bf024e) (ReplayFast.packedGroup 6 0x1c55b82190c161b5449e867f1952527a3b7c007055224da38dc8ed0ada15d42bb8c248e170794b45466383f64a6a08ac1152395181647a92ba8ba7108c3a545bf800e1b8404b4599adaa37920a8cdc302a23a322cbc0070b2d15a63b287d08aa7007c65444a18bfe27121e2c53d1c150f0615c97c4877f01a41e7439982420e44a4c94972a5a0724030848f224a372a108d2070e3502ae68080ab04210dc62b38dc51a9a139c2718dbf1afe36dc02380fa864713bcb47429b800e175436a86c90bf623c44a58c82851f4e644be855284fb193c9cc87bc80bf4c640a2805e84e7127452f4199808e524a070c1f503321f0c3e287b90f5e03840ab42699dce3fa47188efd1eea079e01985cd06e1078658180a116b90016003812703c2291c06580eb0b5609a409381e1148e16ac0f2800504ae392406581e1148e031c00282730192079a134c00304b9079e05a88f483c303acb6f80ed053603340eb894d082227f204fc09f02522a3a0ecc433091906de0fc95fb10c500d612d8de2800f00d46468d3f19b2001c98682e319e9020e1c28a6c800f020c0038ce107820f1466f8ccb2862339c956940904ea33cc62986050b960a3c1e083bf0b7e32341bf8e630732354a041c08304be001c0ec81e118da09f40db408383ce097c0038ce107820efc2b485bf04fa337c6468d9718a633cc2cc85d30e161e8c04187db0f4a1f2495f8cef030a099422684a119d1079e0f38569023a16fc310800704be349c6708c8d04d2314a0f3c62104be001c0ec81e118da3dec0dbc09b036e00bc3b78c6a800f001c01acc6b006a350c67a82f9191900d666c82e11919001e1e281d903ce1f5c6798663199615a46298ce1191a174c2df8035000e088c3ed87a5110e0c8a3ebcce1191a174c2df856918a600d400382230fae21fc08e83c1078a0efc1348ccb2862339c1bf93fd21dd09a62e9803504461f6c41683e10fae21fc3d287d521ca1e8c13483228b3318042cc8078826300fc2818d3b02611dee09383ea84d307d488f826919f20c8c62685790ef620dc9e193e48d3717b434d46c1842e22d432886c1186d1f7e1d78e508f97007c03b47c7aa16318a3ccc0d1090d1de60938ab081530a3c303808521c64b4c054477788ca118c25294668eeb25bc7e1476f8312337a088c127059259a45da811112351dae121876b1bc635fa3b5ce590496276a1bbc0531afd02b610380ac833717340cd41eb83d60dda3aec047188d14ee0ef853a8adf15a446c447d843211f2122c1fd0489060e2b78182897f16d425f47598bb2346a11ac573046914be3b6852e80730fc401c44698ed611a2038c12700e108e611f85b5042e16a46d282388177010c05d81a50ad2257a38bcaad0a391c560f38c3486ab175c1aa442d885a43a2387c5d519811bf60938a0c8de3007c4f246a7807a340a2d6c043139502b610b80ac897f16b425f42ada8760ab216ec37905b90e5e2f5970282bf0e5c0af469783ae4a440684171891e05c2335c0b7094e4c2c621973108c9176e2118d9289530d1caa0449592965cb2161c5c7085212a209dc86722be21cc1de87cb054604ec96f42a58d4a5cb2144c95726a108d60ff8d16816722ac1524071803e01c43098a47046a0a24a0782190d160754113863d0e561cd4059938504ee03f400a84a7089230a43358e16816708d43098a4705121a2c0ea82270c7a081c1d580b305860aa466840b380e2184c52382890bb6503c29c807b046a184c52382890d16075405982268513082c3454235892a45bc24a82890c26291c11a940f00e2176c29c80b300f514e6009834a85134ab49c285db092a03f437d844d1bb508d624a863d00e2176c309868b03a6081c11a80fd089a38a416182772f460a241a842c3856a08dc59e4235843231ec31e940f0bb64e148b9808d016a590c29c82c304691a2e6b680f88cf730642bb8b3280e3007c24a867b016601c233dc67b00e2086450a467b80e242f48f340b3878a176c309801304ba17540594671a2e65baa2b8cfeb1dfa0bbc7d440718c2601c44cb4441803e03f204ad02d0b8e08cc1664071a55a1bec4be8613281e01c42ed82190f0e376c2ea87ab0d9e22ac69684a70ae2154a038c5890c2609dc39f80710bb65254199407180e202548ce92ac812b01c42ed80950882081c10c9173015a0e9c16891e68883081c00f8f66812b163c038c6130ce201c44a08095089a262204ac0cb016e53ec06583c5016e318c44c8207043221dc44091a504da4f3c1d640718ce2081c309885b2e0e02dc9d880b70196081c10c858b11121134220807109124ebc723853f2a06523ca6a8095007e30ba338c613270a007cae794fa8cc7184ca078a9e80e301c44c482071231176e2ed872f0e46184c10c940f1156252a2edc5db28f51986306865c8c8712743534637824e2752318c65724b506ee0dd84590fe515c6241848913be1c3c6dc80152809066e0428cff0336181c146837f0ae2398a304c6e700f1165e3d5810300f51426121805287970b547cf436b837e0daa1bac6a515590ace69d8596842306fc01741a983ca0c9462c40898086213410885090a06006c2b48043035e069496c80b113960224b7f96430c7634e454183d10dea1bec0d440898ad206940ce801b016237dc4b08503035e4b6444085070b2615a42a682110a0e)) (q (ReplayFast.packedGroup 6 0x123c103812722e2007ca7d80cd0196032485883a7022e1d3c39a872b0c6a20c4b6c87e90b7a2654451474f86f2049c231841b1dce5ad45c78baf15722e9c3c08f8d2a9916ee0d785ba8d8f02dc220466b88f207ba32cc0b914ad176e3c68127003618042fc80790cda115c37386cf10721ff48b988450ef606a4875869a8b6f29840348ac28b5f17ac2e4817e80bb010c00b812f00ba005c021819d034a21c2249c8f30bae124c2e345158fd2171a249c60f1aa10efe00f936086fb090c0cd433f80d2198c3d68156861b392410942458b161614705853e840b049c0f9d50115a9020e0418a3a82232b2408881f306762f5a0f9cb9115920444195820523562c74090813303e602b4532839b1cfa0e945e8816700d20d9a102c78f02220cac5f3820523f62c745f38be5015a299493f8b90840b04441228205163909161958ccc840b07cc56480ad077e29920f9c0ad093e2992088c0ad14ca127c0568a65159201a4096928117ca180403e8dbf015a2994564806904e22f9c0888bd7025a4a045f2860100fa55343a781fb21be07cc5e6813d25c61ed43dd88030f5e0c348d18be10c9e227c15d8bd083e70d146d9412d80d207ec435886d0f721ebc9a04111815a264453240ff826e4682072c12d053d02b605680ff01ca04441028b8503e60e541be8b01233a2dc20f9c12717062aac0fe81f32485081655581fd024e2e0c0f9802c8223049c07f80ad040a04445778be5067e1e1489f806d103a2484a4693030f7212442b3811d20da057460d8bf71842196c2ed86c7184615ac2b68c27168602dc335884311b9044607f8205067203fc05696bb1042207c44682451592044424e865b114a19942b386210bb6364c3358aed0836145454c424581fe5aec40e87e701ca01b4470411189262b92072c0ff015a2d5c0938bbb0f062af40f98244815b03fc08880ad01ca0e2e36e82518db63eb2072c32b0aa608b412840ad822203fc142838b08820a1407f8111003e02b41c585af045a004c2db954301ca3ea46d984111f4903961e380e52d6916de2a98489087e28b22d7c01304a1154e19d832d15a10e2e0568363891e5ad2067c01304b902b61bc80ad06c60e2a056c3c7216e0e241bc80cf015a0e2e1c78393177902b610380cb015a0f9ca7d827b102d0e261c8838f005d0d8e06591e7055e01c473342518196479c2a982ae83e720844378992822303fc0938be504a22b2207fc0ff03e64f445b0878f04160d8c5c8821d07be0f748638bcd022216dc5e8436383e64f4407f8adb163a04840998b610ee22e4207fc1f315b60a1410580cb27a2014c07c878f07ba16bc07f83df2e5e237c05b844f08721a2c1c5836323ce196447743638196014c07c85af11be209c1c4880711de48fc40983632e5a0eca477c655092a3a2c888871a8717082c9e8805301961e3c1ef80f907ba16bc34580af01fe10e4225844f016e5cbcaeb85370716432c4778d20871754e41c583a5248e1c6a477d6cf020523b6403882691bf0c2c01f804301f107ce5eb8127181e2b6c5d488df165e04cca63839b1cfa0ed41d586fb0f021e1c0f9849d2a6e2fb445b88e98c82540246fcba9024e303c3c08adb093a553443587e711be2ddc036833d11c3087412948df824e303c24e8adb0f02032c46f95ff2a0a551c60695ed17d9237e56d832b06622fb4af68d9f12ae303429f89d718092366036833d1bcd233e1c28d669197189c6eb43519a020d42462cf011fea38cc7f9819b1fbd138677395d71d11136e12e807a89b3138426d8e8709b23a3a45ec2e11f3d0d660b383588a7344ec1ac8167168107de01781f703ea2952273c8bd2e9d136e27084db09ce3fc21b8c3711b81001e00385388167001c0594111800e0442001c00700050dd600383748a67001c299454d800e15322c6c0070b19179600385e4898f001c26348bf800e350245ec007129103ce00380f28323001c0c84081800e0202282c0070a090a8600382a08967001c2594097800e025a45cc0071941004e00380129157001c4e448a3800e27ea44cc00712450d7e003835e822f001c08b4895800e2402445c0071655222600388f88a53001c2944369800e0da2443c0071a5922060038c9690ff001c66245ad800e16b243ec00716d113e600384f88343001c0d0424f800e093a43bc00711891c5e003871690e3001c55a4863800e24521aac00706a90b3e00382ce8c17001c305427b800e09ea426c0071905107e003841e8347001c0d14615800e1852425c0071bd121160038ce487df001c1f74843800e2bda361c0070d851c3e003870e8e5b001c3964837800e22fa418c0071851209e0038c449027001c5e04811800e2782406c007144d201e00389608633001c18c4137800e04da3ffc007126d0fa600383e88ffb001c47847f7800e23a23f9c00711c10c2e003830a8f57001c3d547f1800e232a045c00701151a1e00386868fd3001c4554689800e1a223f2c0071131044e00381128faf001c44047d1800e21da3e4c0071021040e00381028f8b001c3fe4791800e1e42085c00702151dce003877283df001c0f747bd884616140bb845d08c251fc0dc47a582d226ba3d1c1270f1a43ec3d1860100a61e9430087bd154e01a46dd47bd80d636ea3d2c1270c0229140298a3100da37b4373833d1ba51e8e24f88ce8cff) (q (ReplayFast.packedGroup 6 0x1d7c00d870901aa02620d5c0270d4a163c0a585e7004e175c3b3875f0eda033400d80b1035606b422d861529b6537c2e341ad8bae5da20d5c88b0959052e01380cd003624320a3c7d12d11035632a86b2809b22c416e82db1cb1009e2c7804d004e2d9a04cc461232e36bc04c404d809a0354066801b026d042e3908d6081ab06b406a81ab0216009c02680cd0036051c0d3819f255a006c3b68ca3055606d46fb93610a7e21fc0a588a9090607ba0dac1a7033e22fc118887e835b009c42940d58356042c066801b25b60e9c9c2897d05a242c406a41ab819a06ac01381ad019a2a0a0d5c6010099042e2c78027009a042c3af94b9034206ac98e822d291e0034378825c8357042c013865b0ca203348b881958c822ff42568a8303e63ea2085c1950215068637d94a4832b163c013804d263e08b48e288e3074e2e72085c10b0b1e0134066801b026e051e26f8842826f1e1c1e6410b8b1e01343a4810b0b6a08bc71282b5218206ea085c58f009a17fc4504091893e09ca013c04d012203341a380270036096c2ff85fb0dce1b443e2858f05a20e9c08581370a6a505c08f4137a8fa003c3d6410b823e0b248a28017277a385a048c04d019a006c2ff85fb0da2163c4404027809a033400d80270121026671d82688123110c2ff85fb0da206cc440405180a24d82013c58f004e18f402685fb1141009e04c863d0c6a009c0668091009a0e9c0d3819f0e5607bc08581370fa2336a085c01b127a0d1c48993530e29026631e8635004e0334048804d003602641d381a7033e1cac3f287f103de50f449e834712261b9c9a9814d0d2214c4b6c40998b1e0334048801b05a2026421b945501ab051c24640998122026402181a5061502662c780270c7a18ec066804d0486006c04c8283021627442f28daa8133163c33886fb1bb5009ea3f8091089210f431d8453019a141c01382d10fc62a0c82f8f3f05ea426a013c4fd0122141c229863b08ae10f422480270c6a177402680cd00360e9c0d3819f0e6a1caca4792ad03de005499e88310a0a14cc116831318f61a4425b4027808e013412180cd0036061404c819501aa069c0cf87e5004e2a0c09b879881ab0b441418e4c8123024422980cd0c76115c85883a70e6a03520cac2991fd63bf47188fdd0ba20dfa06ac449008e077c00d947d0256247434b8a83083e19a2048c63b019a006c06a8091035e111411b84512c8645cc68281951505024606a863d0c6a18ec2c780cd003642c41d380910356117414c8a83090206820d5c63d0c6a033400d945508f60686489884281ab18f431d858f019a0134121801b22e2068485883790e6a06ac24794551316035423d8df7117221f43ef41ab88ba042c71d80d508fe4d847e141a18c76163c0268243019a006c0d7844508a2590c0858e3b032b12140a3c6350bd6228a085cfc71fd63f9c2718d34809b0134029810b08ae18ec22887748217013408581b50b1e1eec858410b836a042c02681ab019a45c41a586bd032a051c42182bc832b0d2c02981a10626065215ec0531bb61bd437d94730329051e0a382d0836b042c8b889a1019a042c02990431b65042e02681ab22e2042c0da82bd074e06bc0d3819f0e6a1cac4218877061a014c0f7807b0a5a0c5ca479213063e14ca18bc8ad21d6218c4dd430d857a0e9c0da81ab009a1cd443b81af021645c40f28091061a22b2048c091291d0af60858852846f010c1f392db021a0af49c241eb833a05d458241b5809a18343b3875f019a006c3f4870e835b12b42b8410b8216051e3dd804c8217042c2c782d0821701340d580cd003645c41a586bd0f0e313c42187f30df621dc08585430bb642c46af8dc8821745c43c381ab0696313c37d8877009a1af4421810b03aa069419482831b9208dc5db410ba2e21e1c0d5834b189e1bec43b804d0d7a210c066801b112e38941948dc903ca051c02180b10a8d01360d591710b7601344d581a7036652e40858ee70696313c3c384e7062e1daa085c1ab135606cca5c804d00a603348b8810b02560d2c6278469032b410c0ca410b93560de402980cd22e2042c5ab8ba914b24e0440c880b0ee206540338abc821706ac02989ab03660dc40669042809b26ac3c381ad22e2268406681ab0b760e9c0d991c5035a52e443b8741036a067c0d38185238a014c03d810b03ca0c94a0a80531de63464259804c8217014c03d810b28ae0e047d98faf09c63e8a0dac1b3034e465c0f5974f02160054850807b28ae118a0d6c1ab036647141d385bb1dce465c3c386e9282a118a0d5cb6722e20d2c3da8431066606d40d681ab0f761e1ca5c87410ed63b9a0dac6e706661b4440187870862207c0da84e705a506d63a08773036a37e240fc7bb0665200e19987bb08621b9c19983a703ca0b4ca74808d0b1e53723ddc72b217a040a3dac11f06222d9a3d6c2c9023d1dae3b28c7503d60ad226cc807047d10c608f8333074e451426c8333074e4514066917108622ea45a989c320861dac0298d2a88630ccc1bc83a7228a4e0440c880b0ee210c429a44d98b1e13623b8c3a717420de415c9145227643445dc474f8f0a03a208bc63b1505033605b858f019a081c00f94fb2a16032406381b9022e37dc2f94117803e53ec06480c7040e542c0dc80cd008e1c8401194570eba18ba066c58f0d8e) (ReplayFast.packedGroup 6 0x1ea05dc60106561e348fd80bb0226068a05dc32b0c02014c03d80d90d9e0cac3c691fb017617e43008053024e0a7c0f9845308aa43ec16e89a70f360cda0f9c0bb0c02014c195829f01b21b6c3c6812703e6176c87d89a706b507ce05d860106561e348fd94dd128e084a06cc0bb0c020cac337844b0ce6111c3d594dd037e251c66a8c751dce0cba05dc5f90f1a176430081270036009c19580bb0cde112c33980d90d7a22dc49481a3088e5374724868906d23b9c4d0820907b1036605d844b0cde17e42ec860100a60cac11d973f0e025d2400590db01b2505403d40d980a65814ba78596817717e43c68601004e02ec06c823b186e44bc5d2974900f2114ca0a87ab2e9e06fa06cc78d06561af406c81a3a82a4c3437440d9865618040938a090db61ed205dc5f90f1a1804093801b0bb65c8422a80452e6e43ec05881e301b243a442480bb126a0b6c0d185e282271af410940f5827e569a06bc9170f5502a6267955b22610296038923e814704349dd40858b265b32014c085005208bc1b5801f094e114422780b7015e15bc18780a311560972051c0ed01ea10e4117836b024e083c72f829724c202b4923851d0a3614f408984d2810b00a4117836b003e049caa28451010a129c22780b70ade0c3c0518e5f052e02b41dc851c814722ac5b34085845e00a42b785608053129c1b58381010a118c2b380290ebe0abc3739525045e123c32080a312ae091405292011cce035a052d5790ac1028e0938ad52cba1072042c029094e1d7c15786e72a4a049c00f848f0ece19043b685bf01965444b37820500520e04253875f055e1b9ca92801f2a520dac3b683272a36255c154826680530e04253875f055e1b9ca92822f06d6179c3b3876d003e049c1ff8fb31c5636cc7d18029010a10d42df8faf052e138c056853d03e65b1a042cfa31c563ecc06d84631f4e0214abc92010a4a3e840c287130915021671580851f6639ec054910d1f4220bc3d380a5014632c40c2945904990ffe1c082af07cf1b9c7d84381894e1d7c15786e72a4a049c00f822f06d6123c2f386410c425b4c038844d0cc2090c98e8f6703e20e044568d188703049c194d47915a90abe093801f045e328c00985ab0bce54a41b5876d094e19740e0800707020abc3da8328855f032c6518311055e0f9c2e4896506650f9e14b86bf1a9e02b21c0c22f003e179c09380130b56129c32e81c101965444b1d836b0ece1d7c1c087570d5253fc17e83e6879b02dc44a422f824e1b7436d801f06d61d9c3af83cd045d0f9e1da893e879b0974aa296d8870304cc10388de86d7179c3af876d003e049c711844b0bb24f44a8583810dba111c312930d18c6129c1e687910b8e1a1465488d306d50f3609383810dba1b6c00f8e230c4a179c225950b0bb210cc22389b5261a318c3b68021079a436c9ef93b91fe50f3630b83810db6007c224844b2a16111c9868c6307ee13821c0c4490eda1d7c093801f1c46004c374844708964f44a0a94b92a16318c00980d686ff5ad45d7426784ce268216ec32702935374295824481e72154341959e80bb113c225805d0f1a049c00d86010cde0e041bf814922fe43dc0ef81d701e6050c2cb86d1038e2a8a0a4c5db0f1a049c00d85fd0bf227ac30080530b2e1d940e3892902922a8c0eb805718b20f7c16e807b03520f148b1853f0112146a16ec5fd0bf218043c686e719720b74210893e86ff1804225805d06fe1b9c02996d886ff19bc22586010bfa17e43c6812700360e9c3d586cf038e0dfc3bd43a7824e28221c0c6db0dba28221bfc23b06e310b4362431f8c02014a06cc05701b105263c681270036194487588391545017618f86e7063e017422584a52a86052218fc4a52a86112c093891102850176252844f08961e34093801b00b9052636e9515028501762fc85fd0cde46840bf81030da2052449480170fee017438b42799a3e09e218ec7ff19690c5e027848c862b444c0289361009e02ea0a5c14b277d0c36202825c86173b9c52b42dd824e006c1d6856929d90b6e4e08dde857b00fc9b088bf025d0ad6176876285231a046bc85650f42104c000879b05de3c1468482911d66181c77d42ab93d2383a152c75704810a666ba8deb1b3637cc0cd8df0851725a4a23414b82964cac1694285aac25a220a3c03d22265524430814684e7343477e42698d461a7446d8c4e846f097c31082811305088641488c084370c5418e825c812f1c9c39d87310e7a1b6c15286a3012e22dc11082d3004e086a110c68506ba358c00e847c8437575c11040978d46009c39e87270e760a9436d86850e6242d4a848cc7059a44c4932835d001e005c44c90db0436025c69d8e272bae57e210dc2d32bae007cafc41ad884a243a04bc685004e2a9416687310e4e086c04b86a31ab9025e2eb81ad0d0a009c55282cd0e7a1cc4393821b0d7a22dc48688db012e49020d6c6a5035908be2eb87e90c0507ce23b84028377049c00d88b481330a5c14288da804f026402981bb00f61b6c01341bb8dba009a066ce591d1a0a2c73e4099804e0264066801b0c760a6a0dac7310e4e1dca04cc027019a026400d86f707fd026601380991aa106ae77381af1ef5052e68581af277d0356403825c813303340a580990cde12b204cc1ab0b1e55bc0a58027019a061430085d70ece))))) (q (q (q (ReplayFast.packedGroup 6 0xd24029800500e2082c680952909ce0d4c08140058692082c00f80ed1dce00140808f7b07aa0d142b784a702fa047c36f82d282fb049c44482392a1d03b600f80ed01fa115c09393d10ee903b600f820b0d1603b437e828281e31ed46ad40eb95060baa03bc01901e203ac0208433094e015403b40f181d611d422384a7089603c49fc8507062e419403e90671c8a416c1be8f2881e3111c1c340eba7f2041c194817d06e203ac1fa8041087e115447b86a101e2145c26184bb01a2368a078c43f0d421db402084fd1b720a1408685ef0d4d03ae1b8817d06524fe4020810709e20fd421f8db90d42014c03b80f1015e03aa1b8c329008210fc350837082fb0ca49fc8041020e4ffc98683f90bbe10fc350817d0c62508c142876d07010a1625580af05090e06083814518e50ca69fc83f527f20ca4283838108760e1e18b80aa86530e04194930d08760e1a194c38108760ca41c3c31706a10e06020831727f22a1435684611cfa142c2aa43719b2601da18bc0191f764ffc22985dd062e193c7144317887a11246c9976d090905f648784870d061a140be405580aa0c5a0ecc0d103b1046e12c811a85d70bac7f243378a1a4fea194c5d9008e007c26642eb85d61b6c7f542eb9dfa0bbc3738fa885c71f3c3fd826a820b1cbc391863d0c6a006c34e8514816718f431a87290e7e041c39980b318ba42f431e86350e521cfc08387330166317422684590b12160c31d82c9020a1ce417583291c16445c85d82c504ea0b8a194c7390e7e0414164863b08b2113405981070c7a18d4394873318ba0bac63d823111320ca4171c2e305060242194c28f2dd90bae6cf8a8305c73ee41758fea84cb127413240b38e7e5d6c05941b781220cda059c73f020e1ccc39480b30e520b242c781b70c76041431087ab0c822b5424e832885931164226844084f7531c73e41318266531c73d4105889a1cfc39c827b1946041400f802702622ce2082c27b0cda1ce4651858908a6163c0998e7b0a7e041424e8c70820b147ca1a8527020909ee39487ab1f5908fe03c866d01ad0776aeb81331cf5065617e8d5881d7205c075827a829b0cc45f641358ad6297208dc31f11a904260848b670b021b6c1908d1482132d9c02d85d7002e5cfc2f68241001e085c86d86d50d921a7c3b784fb126a0e043fe861511b6077c30f811b1936331a07cc5d30959016e11f810921e6075412c831b00b6079413d814d01f228141648d55080a0d7450d40f983aa079413d81dd10fe355407c853d026a2d9a07cc27b059a1a3430080f9279e1eac32d819482130b8c36d82e321e60dc408496a91cf5042611f825921e604243ae8d1486e3016c2f694032e4a441c19042e3847e096487985ed05c64124126810928ae14ac78d42e3a1e608fc12c8371049a04242f682e32092515c295899b081e40f2171d0f3047e09641b885ed05c60e1c801852b20910e1e126840f10765054824437187b6366211fc23f00a643cc55b423f8bda016c11f831b21e60dc412643818bae1dbc34f809921d50dc62f68d2900b608fc18d90f300f61b6c14e436b833e069c0f741c38b0a16546404187ab5604cc73e40e3838607240e5806901c6061c0ab4369a1ae198a1afc6db0dce0d6ea0a8b66866f293c2138a5e838f505422484470896361433787ab0dce245c0e3835701550cbe3c387b6837f18640df4327aa520fb2190d42b0ede1012167c35f059d0916752824520950c3e17783ca85bf2874a7c42dd903620aa157d721087e011422585d9135a0aa419087e3072e006c15742db890a1f8c1cb82af828a0342156d31904b90aa64d684848543011422580190d421f2a148c6e7049f1944093801b049e040c2fc860105222e9430d86d1107209e2148c651024e006c12786d110720fbc03c973700ba18041a28053054210846808267a08636d2127c601074d091617c8f2284772d6c5af8e0d24ce0e1a108c1b3168d052624e959681cb0524121805301c9081604085d52c76210a0a4c1490486014c3c7821123f6453c03d81d70db608145b34211848605243c783d304220e8c11c823b03be0814117423b848605241e984b284732764b3488ec842305241e9878f055a0844117c6dd023d0846121814907a61e3c108819f096508461568217076621d4108811f0eae5cfa108c6cd036a1a7435188da840b1d5cbd188272e9e08e20f9c2f505bd052649d824300a61b9cb6d893b0dba1e3c8f4973f0eae0cca089d525095903660b7877d042102ee3008053065602ec0a185ed024e006c50486cf03e617f41958ccd0c02014c05d814301b2044c36040d98c020cac0938a090d9e17f43c680530176050c2f6801b10720dc419580bb199a044c300832b024e2824367801b10721e3445b80d900a602ec0a185ed1c9206a4875861b297605220f9c23b186e1c04ba4859710724dba089c60100a60cac0a181271412044c98c86cf0f1a26847e1866f00ba19cc12788b704ce340400e974e82271e3430081130d120b1432785f10981044e2fe878d0bda1804093801b116a241c45b89290c3632d41e240d981b20cac3c691fb0c02014c05d81430bda049c00d8213287a153c35e823d02161944007824f06aa445cb0040d986561e348fd860100a602ec0a181270cbe036436d853d0a064c6404489a1052219cc7e140d98c02) (ReplayFast.packedGroup 6 0x58e1d187f8825309341d080d185de0b6204fc537013d02760e593da811f14f41b6407580ea28dc093849d16b901d603a8567011e2d4c8a1858305bd023e03a8583011e290403a8541005e07e44a889550ace2d7c3be929910d6219c434886d10a2457c4209159110a1ebc1cf87c102c62d442be8b570d6a1a6409491810eaa1bb418395ad0396059404e80e701a22d340b58b55249e0ee42578d8882d711b4a70975900961e4a068c89b262609aa047c075005e023c04dcb5f00122a82047c567024e2d744c7886922b22a842bf8b57119e03445a881c9074a56cc19583ba80eb00bc2b38b5b00ea023c5208aa1013616245ab40d1a6d60de48b7409b824e2d743c081690246471c434915925f25afc04d837922de0344247817281a32684131408f8ace00bc04780d116ba128c8b5886d0f5e2d5c06d8aa12086198c0e6840a81eb060c3a980f481a3159c0688b5324121c62068c49f005e01d40478b57025218ec5ad816903f2159c068816b0b36219c434885d22b2060ca588b5906f21aec57d87c90df6227c3268d2482d704a40fc874d0de615142cf8b5110d600ac428869309d50346094863b0f1205a40fc895301a2026c0c9859f02d613fc43588670dd61d541bc885110ba1d0c2a4869316b24d7c2768b5507e2193c25285d708be1094361419383f21d34a59914a81a305a40fc88b303261d34b17408f8b1201d65ad802f16be07e42b38aa11a2e21a48ac8074800702c400186e7035e041c0ce81a500861b4404795d5104a19ac07f408f8dba000c22586e7035e06c41ee851316ca10e41f24003816e000c013860105d6010c0d781a503620f7496c8107016216b45418d390c020a3c2ae8f7b0121000e0d783dd020e02dc1fa8043034a06740d7810703620f7496c83e10696023c17580031505023e3cc80d1011e21240f7400381620f841ee8609008606940ce81af020e06c496c82eb069621240f78697123a000c0d58a5687eb02c42d6421d934e087452b43e1835e38da1eec6dd0dce010c0d792fb16c90ade05e81cb22ba0ada1edc6dd06650b3e2398462859b0b3c16643c58d4a287a0f9c1f3215d03b61c280ec80eb0e7c03a4365803e0d9213ec60104f900e61e29350806300e4018432f8d4a0cba020c0410f950f660e9853a83ab07940ea43d58b8612fa1e9c5d50bc9025610b80948587361416143cfa94238421e5c1070cf109c624f82708773060472741d583aa14a216cc2d905e2396a1d3d0bd0a9a1b3c42143a19d1e3e7c16b824c832f1f8c3b39258804b009494c81cb032e21a21c3c49d06e10e0600289b081d30284074437daaf237021bacc5115610dc61d081f90aee189c46587552f590db635d896c86ab1c447f94353875a009c1d5434f85e20bbc734432989ae3fca192d34301d712b4075431798ee1e52081c6170c36040a14ec29d061e30ec78343038dba004a142c76518b621dc192423b8f1e1b2cbe288b706c221da11cc2f705d508ae7018efb1dee168c1f0420b884a12320ecc78709be1dca0dbc79d02fb17ec1aa415d9cae0ed209ac01b03b212b2018c36d1c1200c473040b98d3e23dc6a840638f0e0dd2004c77d03fe056c004834f025a00bc03197b7017221940be81b68173056c004834f005e018cbdb834520861df40968a411f5a02e4aad8225199a0244aa6931b10d502e68218a410efa07fc52d853f02ba54143dc809114ae21ac05c81350b39018e0ad806300cb0014b97406382b600241a7802f04121df409681ff14a204f4a368a5900c6127411c93cf14ba29042b5906d23de345a031c77d001204b409e946d14b2056c3c7834f005e5534adf886b208620141a48fad195e14f4529966114b500260ad8331067a00245a793d1060601a424f83cf251600ba004c15b062e00249e8820a80130c5c0ad93d102b60cac004802f199a0cf411d828503fe06da004c77d2a9a21a48ac886722be0c5c0ad832b067a08ec142833103fe0e7c09080752ad215dc1e787c109fe058c03280630396059419488c9119a293c52e8a530f1e1af400491350fc21fac32082a304d608ac2d2918c86534f440ad431782b60cf411d97b714810a16432972f148108ee19e815b0efa01a424f93d301d20f3c433886d013600bc40587af0cc6072c0e680c117ea047416b82e912724f6c5a888651719056e3be870902b601a424f931127a603a40969489079e21b404d832b13420cec5d3802f0f5e2e5433186bd039a03045fa8b8f023a196ca8d822d1bfe1564a2e879482b707fc0ad89a106620cec5ca8a55062e1274a8086410c8e229c5c7415b869e00bc11d849d145207fc0a48867108221ac3dc849d250a0d3c017877d0e120a145d6856b0652056c3fa95cb00c218e45d58b9526160d1c4ab83c51f590ca605b811d024a06fc2c58ba8850b05dc2c2897b10b204741d689f32492491c0e6932d174d08ee18b83932b82477ca96823b0ad608e41424317975e049c52a412d893e04b49e942859786049c52e423b94b2049c5dd4239933205c432c8a5e84171804048417d86863332080c32b2a5903de3528589026d03b60b39356800b0014105812727a2014c1a2878f01ca2a845ae80f7169e03b43c081ff2a6e00bc01390c716a225ec11d40ed824e123c9368642800b082c1a4800501da0d143c780e507ba03dc669822e81db)) (q (ReplayFast.packedGroup 6 0x104c557408784ae05ca040c193043e007411a81ef0102047ca91821108b9020610f801d046a064c0b983470dce44c4040873f08ba144c09181ca803b087c00d8a830bba07bc21e801d046e077c11a835308a6115c233809102e61b9c36886e30bf602043fe81a11862171c0cc8677010d08de10f8a83003617740c981ef087a1f8c47b86772c0e009c32b860d003a08d4229845708ce02441a982c723d6021e4ce811f1af6381caf282f91dc63bfc781808721c22f8a00ec21f03262a0c21e84890bba08d4309947b270656e4013800d003a04bc08f4235843e064c11a85dd08ae10f411b8a83012212242298e29050636b43f1423783260baa11ac21f01d6087c0c9817305d6024411a825526860ccc9b0831522260724141423599ae064e22486e70325087e0b9801f01ba004a10bc37903c21d120e8c0e5069505ce0b981d1040b19cc17541ef8dce05aa0e8c1730dce0a840e841cd876a0a0a0b9c48f02e617543048a8302de10f40e641e1964a1bec17e4173824e07840b9845700a6049c3ba41cd8c1207320f0c449039b1b9c0e841cb8bb62d9c22b86e70da2081412d96cc837304cc27a8e7a80d706e4036806b146506e652480691555064e0c98d4b2db1064e2ea81d1068e064c36e80810bf6352c36880cf109611dca2a4193842e17dcaa284050c2620320b5c0e700f205ac1a481d082df25bc154416b81ce00141a4834500f211240b1c0e5047103e647b89091b41039e11485ff279e075cb97801b0f1e03e407386110c1a18cc3fe975d091a03aa091c1af19e103e62ea96352e5e4f3c07381d70c22183431980f908921f8c07540f98f1e453c0eb95250baa58d407380f90c1a18cc30988c7061a242207cd14f03ae1754b1a80e70b66184430687fd0fc61aec2018de481cf03743c78768810301e404040dd8bae180406e86c90daa2132070d78305590376300873b020e0a6a061c21f013502f605880bd07520e8c1ab80b10c1202f405880c3075203743c6812700ba260417540dd9dce026a061c3a3041233341ef85f9020609e205ed2c9016302f455880b11706030c5b6813d066251b2061cb5d156202f40588b83046a21cc41193ad16f221a48ac81b914960e7416f80c316e6058c58140c38af20284add40bd971602c40138ab117062c0c05e91d116f102f65c580bd004e2c0c0588b830aea2ac409181b9149607ec1bc83a516e607840b381930fda59ec07083c90e9a1efc06e8b6d068a1af499240bd9716009c58180b11562061c1cd8b5c816302c40e580bc816302c405ec2f702d62e2c0dc8a4b040602f407387af10da05ba05ec1b906e902c60b5808f0372292c5c582f7004a2c0c183858b017a073406080c316c62df432d80b10ad62e24bbf92490846462407c8b730abe1bac1fd84af09722e1c98c8521102a0ada058c1b91496030c5be80c116c6196c05e816b011e2e2c17b802516060c1c2c5877d0406167c8a1886716f2202c10480b1171205dcbbf9249084646240f780f916e6157c375853126320ada058c16b17161df40dc8a4b0406167c434888510ce217440580c316fa03045b180251606162c4b986ef276e4954905871d083612bc34984890e9602c41538b73046e49aa058c58b0162112c2d6851a804b15dc01242f783720bda183c39d171505ae0dc8a4b12e61e1c1838b79011e009c58181e1072a1e949c08b8910421be419787b10d520764977816b16f90c1e0dc82f7004e1a942c4895b16e62c0c0b3808f070606e4525979706ea0d9a0dcc1b900ca2de216fc69926a906e618382df1705031e10381df018e03246fb81b8860f1de419d877923a25704581802717150b7e3bc8785067625cc0298399079a2c0a16cc6b70d2109f630093eb04f90a46373829084cf014c13342bd824e006c36888388523352c03c82910c02049c50742919ef6340415e8291293d0af60818f7a85431124175426b893e127451a41f9843e52ec7bd41dd9a760af20e4c97d2cc601520d8c43f054106ae512902883070e6c73e4171824e2b840908b3282cb0dac3ab4157804e00ba047c08f177e2b0409f81710f1e05940178183178e055c5d183a50356159c2c4858317762f0c0b4854b238e21ac433885710ba03d20d5c6fb005e2b040478bbf0e8a0f4434e8bbb2a2e04cc1b984cb298a2f0a0abc165005e05c40d587b902ad06ae0b2802f070a06ac3a68171101e03b41ac83c1173506ae0c18bc702ca00bc0b8878f158226643868bbb0d4a064c2b68bc30df2188c35481d902ae1ee4435954d0c8605ae2dc88f682af2b04090808f177e07fc09f815711b205aa0c9c1ff0b3a456c467418380122b020b2c165158105c60b88183175e009ca864171975e470c1bf81831332009c5e38573177605c40484183975e1e140478bbf158204fca4c802e82d701a45ae93d114bd023e560808f02cb00240b5408f811e00245e34155839a4812047c02f011e2eec8e88baf02aa0cac1988b9b1362297cae486ca82ab00bc0478bbb23a22ebc0ee834902a9023e0b28381011d05561a280e516b9023e0aa8165005e023c1bc838517461bec4a74155867a0cc45ae8b9b0a7a12a2047ca5f0242023c5e18a190f8614f435d93df0f720d241a28b5d02aa2e6a0b2c02f175e0cec0b2856d011e2f0a0b2d1df02ca54320b5c027178d05968ef80270711) (q (ReplayFast.packedGroup 6 0x112c00f95290f8e081c00293fb018e064400341a18052064c0028449091e06840d5806d152e038c2b6831915bd06ae0938da68343123c4904193832650547d6419388920e2c122418f8716112400f80131f5a505412240f38d7603ca0c6c1bf076906261d1836e815b01a405641839bc601ea0b1c5e90bce210cb8340cf803e161c0674159897a4d748b540e5893a0562068c0d1049901263c38048818700bc4d08fa1031e38aa035c06b127501d6373801d1ef6040c0fc406b800a352c1a283490dce01d407280c302c644c438f851900d636fa0b1c07501ca1b4a03ac07501cb1b7449d407582c624ec08680c3003a1b9c1a483451c6e4d4c89881332c12144c0728a0700e9058e80486e716c9030e49d829102c624ec37381830bb24fec36e801d2dfa0d141a4844b03a2030a0c1c93b003a06240c1844b0155060e0c1893a82c724ec00283450692058a0c4c93b088e060e1a28349000a0a440b1416796ce5a4414e415f82aa2a5c1968a9482ab0cec1988b20827b007c18a413b85aa3a62091c5fb0daa1b7436d82190c161282078c3b505fa04cc0d540e982be5ad4071cae315720dc454b40d9921a1f1205dc6010dba1b6c0a1824f0d35027e37b8d50810f175c2f586030cde0c740a140338066279a042c05702c9003600685ed010e0214093801b1296192c04e4087824e006c11f40858c0200342f68087024e006c2fe891713e20c7c2cb8651233e0214005858921b502163008d33130901f605d805a801b049c00d807d01ae01f40068601024e19b436d94b908aa0fac373807d824e006c48b85f900f20034043860100fa5dbc325849508aa021204ec1270036245c6a8400d810e049c00d87890c02027400e90fb0cea192c326894b2a3e188c006845f29b6005425a91a11f8500363c486750c9644bc87d8127281a003413b830b05d5027631d8087024e006c3c486750c9619344a580870f1219d487d86010c4602746f1878921f6049c14f89a705d50276093814308be12d4a6d40878ce619bc093801b0f12180448b82cb01ae093c1f780531aa21d048748447028501ce48681b480cf03c41e38adb01b200940338087167e04fc940886b0f7201cc580928110ce457c3c083c715b602749888b22810f03641e38adb00ce04cc0908086813b21946c78111044a191c44d40878a7e3a22033c0f1078e2b6c06c80250f02027403382bf02aa2c02033c09d01e2036409983c715b60afc033813316ae027c0c1406780a6009403380871b6a06240c6409d81e20f1c56d80d9137a038c1d2809d00122ef204ec02501b203c41bc83c715b626f407183a5013a1e04074409d968a00bc8c286270ace027438d40e3804a128c3c08133078e2b6c071806927a64c444358b2310660d1445483fb082d038e1bc802509461aec1e38adb0f1e048c1a288a9222e255c15c928110d6219c43687b910161ebc071816706b21bac3aa87730cb60444060813a81c70de4090806901c60d9c5d04123804a0f1c56d84a303262fac0908331027a2e8473d91fd0245064e1bc802509461e041e38adb02ce048427f81ed0ace064c0748b9683270f1c56d812106620aec73d8349010e39e41728b8082470d245b840f1804a036451e80f115120e1c52c40f181e20e9406c8a3d026613d473e839b14b103c606c8a6f147a04cc27a83851cfa048c6c797c5044a025c0784123878e2b6c535833103720d240e88a4881b308240918193004a009c3c083c715b608249e784a303f62e145ab806b0c4e0e7409680ad05e251e43aa80d8832700941e38adb0f0205566e6812c82474a2c1ef80e51491027692392490836199c59b404999461ba43ce81d9238900b60b480c10091009604e8025016200b45438aef18e204cc043c06706ed00960128c0f013a2d0c0168a87011e02843a78aee804b00b45438087093e0092043c349013a06840434025804a309c5778155069202745a1802d150e023c05081f50222064c06092b70f521ebc8af886d067e048c09e889b0a462fda0d0caef10ca0cc45fb419395de308409f8349013a2d0c0168a87011e02840fa81111866059c4a18c0082ab2bbc04e95aa804b02745a1802d150e023c0aa8024813b027457741778a7e3eb204ec02d013a303c5438027184e1dfc9d6882110de4f4a04ecaef0f1e009c613877d02aa00b4543954d00d209c4433886d015a0cac16b880b0f5e0ba46578663013a30020b9c2090f1e4a2c1ef91fb03a202c20aac02d093e2a1a091c787005a2a1c1018a170ea219042cf91870ace308c37c877303b21ae435b86bb092a10a472a40ad8406127caa6815517e9021e0998c711cf500b601680052e5e00b609180270246081c05b808702ee16140de808f15de303c0fe8c27005a0eb440c915f1042211c40e8801040e02dc0bb8585037a0de44bd811d015a0a5c5778a170e0a070c92493e1248e10aca1e82b91836258c184841b06760bec9628471259a09fc208840d1ae5048e0478aef181e07f45a18123184e00b4410886f12ed048e607808f16860e540438aef2d6a048c2488c1a8247160c92483ab030d021e0478c0f1846021c5a183950ada470a043cc23011e303c0438c01233a309c2b588d0810f48f4056408183fe540200ec1730c0205cc06e819305d605cc12d821f012200740408445010e2a0c9a1897d1a7a) (ReplayFast.packedGroup 6 0x49c0008c17002637545998a190ada56d2009c027000900060028027024e0044002832f004a049400386f9189e0194000801f1baa2ccc09981870aea0eac0c084a70b0604e4a648c49183d001e0028065003e004c00386a50dbe009c0998e128027002400280650052004c7d6802706620554025813317da160ca6440138052002400280650002007c24781270026009c198815515aa012c09994c717da0e6c3c0857509fe058409c85830a7e149c60f4013800a0194009404b80ca123c09380270662055456a8bef07362392014c0050d4a1e1c0328011004e162472b4009800a01942478127011e1e040048b952a6e055a004c127011e07fc032848f0012109c5c74013804e04c2004c0650012268401488a6801300a40328127011e07fc247959710ce202c43587e70f0200144538c4f16a618e437c86fb04a64b5c5d68b9f05c20bcc89d40058012004c002804b094e019409385c100da081c1958065003e123c09380b700de2b5457097b5181255347b3886717ba457c0628649109e0a8c2918c1280df01940088001091e189c0378ad90c8a1f4ca5e406f83fe019400f848f1ece03da036c065091e049c60c8ae3094e302c3228080809700141c78362800b0194025806d15860e4c002406d80120cec025c06500d9004e0328013009601b655c815b1761004e009804b891e019417e96b48027019417e83b52cde00241958001003e123c09385c1002601bc56a8ae1183219ec0c38171094e553402584ff03da30244ab886b17f6058460b893f10ae1ac4036406f80260194004848f06e2038c19e833116f62fcc0378080802701940938b3300262cd2004c0710022129c04f8f0f0011027e00f80712a160194000809f0329002624780651b7a0024383407180ca15bc05b8071076a0f6a04fd6c7040e03fa038c065016e0652037c1271832190432388a717bd00460148071014a049c04f8011094e18d42ea85fb0d9e221a008c09f003a0b24037807101ba0004482851d004e04bc0088048813f01c406e85d500de000400f812708a237d442d97070b621534253844d0a3a144c06795292a16550c1f6828a80e3019409396d30b5601c400e899708a2058c16480270506030a037c01f024e01bc86f853f0db600a437085bd0f561ff401485d5003a5cbc000801f024e265c44b880d0592009c42183c32ab617ac10b821315d101be093801d003e01bcb1a85fb005206dc228950b03b21134253972f091e027c42c813301e2062c0748a9c813f007ca9480710002089ca7680c92cca19f470b406f800207a2036c127182614fc09f857d08d5004e313801280970e3494c886922b215dc916828722d9004e247966f094e004c0258371092e302a025c497174d004e24b8b2c800b123c24c40018002001402380fb003e112ca948001089210cc00288eb0a7e437c62585a9094e259c385840729f644ca002c04b00de112c224800500263b9a002c0051671004e00f80130196544400f844b002607042238449031a01b43ad815c80db111c224972c802700140378447089610cc224801f18ea0f642b18c63002626c44f485650d02288c6bb401387b2318ca2c8128800b01bc00080c7088e112c2198449003e123c00286df0026027ca8585651a02227434087a108de318c3888c752e5a158c9dc806d1a5d027e00086df0dca01bc00284470896112400f80cb1a0253ec0ae406f80ca049c047800107e2123c03780130ab501be4d082631b7a01b420c883510da07fcacb404b8db60002009c001003e1b7c009400180020014195844b0892007c24781270dba140400993bf2db6098a000cfad088e012c00f96350896542c2fd844900525cbc0d5800100de033c1208017013e4c343ff967311a60d4204fc01f0896012c000806f019e17ec12084472c6a06ac3ab801f094e112c025800100de027ca0680cf0326111cb1a84332a1617642fd89b5185a458c094409f8016033c2fd824080df007c0659511089607040259635088e112401485d9013e0bf41da8fba80970004b9782128003007c03d8029114e11242238243003e129c144895705fe031c2258433091e036c14c8001026e053c025806f0f3e20241a086d710da22340938af30af62b2c563414f9c96420c845819b1e6d04de223844b0866007c1218449094e0a24b9786bd2c061764014809f0462229c09b85fb07ee05ec14c814f02a6123c00083f1024e17042d0886b10ce20cc42084150676129c247812702a22f7460485c5182505460638447089610cc253801f01b605441fe8c1517b230441de80c5079a27b459841519816301c313856b2122440472941378be600a422484470d7a580c2ec809f2e5e112c0c6835081ef0a4c24b8bd4813f17ec09b809f1021031e0be8191031e031c1958447089610cc224801f2a1658d40d580f70a7e231207bc32b2c6a3fe42ec85fb01ee26d49dc8151282a3fd20bec1910052031c224801f03420cacb1a85f31e0a05f415a41abaa160f342f98c62834314f47fa4193aa860c9a0c8c065031e049c058848f0cca224443784a70dae0c120c7c0c70656112400f812704861aac6ce40c7831e06440c980050716031cb3781270162129c247889306090646224801f1b86063c1c58193018e049c3558447089206847a582471ed5031e2ec81271186083c36886ab088e)))) (q (q (ReplayFast.packedGroup 6 0x2424f80a105d6114414a8e350ada300a02ac6212b0d013e0138009003a18f4059810500920e9c85e80530f5624ec37d800912de2354027848f00020994078404f8012007431082eb08925b1c02780b115fa031a027cb25049101061f48fac806b127c07140199bc6096400c93430c0206c401a843d086636bc04882ea806b4fe42648041009e176400c8de30bf6022c34f803500aa0d7c651408b822e058c10540738dce1804029941502861b3c37080730086022c8979493013d022e02185ed0c0206940ce807d09b2022c403810a80e71b843008053282a050c2f680730cea1944a1e823c80e75054569406da98e25d473e4001800201b2002c00500e5080e00089c083ff00041924059800201620fec001056507ee00089bc81f3000400280f880cf00040334049800a01220fcc0050785077600081dc83ef000410e41f5800209aa0f7c00104cd03ae00080ea83b300140ec41ad800a06b205cc005017104d60008134820b000408240d7800a035a0a3c001028d052e000814a83db00042db4051800201420f4c00103ed020e000808283c3001424941cf800a0a6a048c0010121072e002869682f300140bc41c38002155a044c00101110706002858c837f00141e941bd800a27c20dcc00117f906de0028df6836b000469d41ab800a34e20d1c0011549068600089a6832f00049954195800a0fba0c9c00114fd064600289ce831f000499d418d800a27120c5c00109e9061e0028838830700048214181800a24f20bec005126105ee002892882e30004bb3416f800a244a0b3c005120d058e00288f682c30004889415d8002548a0adc0012651055e00287d682ab00143e2407f800201fa0a9c0051091054600084ac829f0004106414d800229020a4c00114b105160008a60827f0004517413780022952093c00114e1045e00285c6820f000453140ff800229ca07ec001147903960008a7481c7000453d40db8002293206cc00114d1033e0008a3a816f000451f40b5800228aa057c001151901960008a66808b000453b401f800229f200dc001151500460008a78800b006c000c0e3008a007c181801f008a019405b834b0022000417e80ce800300040088065016a04cc00280db1cf90016022801d0dba0012000c0110002007cb10804500ca0d2c3f7801d01b20bf40f08005015e204a06cc045016e007c067c7b306221b740e740af921a399a008c04500ca0eac1da86fb1bde0d2c35e8001003e58849838011016e02bc0678d692db5033eb6786d8816f049c058849d019d02d6022801d000d0116022813727a202dc05a813727a204fa05ac01f000204dc46b8d4727a202d49858e4911ae0ed41d58787058a31f4329893c816b038c07280b507ae011408b86bd020e04dc2ff85fb0f8a036416882c90885039602283d7016d02d61eb8045016a02de07280ce816b02dc00f8db5019e104c20886bd020e000407f80fd1f6e3ed405a80af00be5c8209fc045022f18dc06740b787ae0bf2022c117026e007c00080fd04ba115c05b8d31008a033c0008127087e5c8432180af00be59c205bc1170002007c07e84572e5e5c8405b83ce822f3e8c067801f022d04e6a5d8617154504de008801f00f604be36d816710a5045e2098db281ff007c0008a9a81871b6c26d403b80761c4427180c281f71b7433f40f1adaa2802074c2ed1cf9039e36d822881c7000436340dd8aa6053456d40db8dfe033e00082ea81971bdc38183b0800b001417e40138b9620fc4418012819359bcb5a8b33018f199490e814880db002403640c38442223a052c009225d027ebe190e8810306ec03cc0090ce901d62c284230f7a075c0cb4071877a0b8a011d66f28f1002603c801d0c021b6c029835b040a123c0048fc2801716d411990c080131804029800900e20074aa18957028651f4005800f18ce008a004c071001201e2038c31f0c02193c03c801d0f56183c42283172196008c0a1406d8036123c00e806d022e10f43c384df034617740b780dd003a2d9a037c017028a1022036c5dd2c0e10f400d848f004601b4541845310b61774b809607087a243c3f19331072e0794b47854d24c901b600d848f07ee0b6c541402380da0074037930d201250549868453008e177400e879d0bea008c07394ec804700740248023004e04ba037c01d0252037436d818280db177400e807918961b6c094404b8e8227643a44029893a0092009c0010c5900460008440801314f40bf400586f2078450f4001800a009c000848f0012159c1c4914280130014013800100ca004424796b506f207845084001800a0194247812700022b842538ad90c8a009cb379500800f0f3c70c4001800a009c00287870022019400485671cae001c35e86a50266531c00981b50c8200040ff848f2a01004e3a381e11cf900260008007001207fc002870900ca0044247975710d6219c428915f1082004c1bc81e107060e6c0838a1f078a313c5978693121a09a4a6384ed165a03dc58d8ddd0bc24b12009c00500ca0044009832f0266531c2c180291da1004e24781ff0002001c35e8009000a004c0149201009623a4396404b800a01940088e7d1c32531a014c0050f0e019400886db1cad004e0028065091e3fcc00986a528ca04cc13d40138d7a1e1c37495010c82313c39686fb00e900060ff8065091e) (q (ReplayFast.packedGroup 6 0xc7c28180d119c500262fc85fd0f5605ec36781870dce035c00a878d00ba180400486150c36118c38080390a7e162c06583011a4e07ba007c05d063e17f42fc878d0c0200243438167001e01bc36786e70f5618540a1817b0c36118c27783230e020754724406f801e005418f96d8801f0c7c300801700f61e3434381670bfa17e43d584f10c365034007806e802f0af40ca8092802b17f42fc80730f1a46840bf8015002e1aec0aa8773030e06440bd80810d0e149c2689145010613ec3748093875a0a42041c78d00ba0c7c00480bb08c613e408f4081aa8605fc18f85f90b9202dc2c940738f1a01d202ec60100a6017403986e7049e0204300807327d609f417586dd001a00241018de5191e360c22a835481030bac30080812db60682040c601055e5b32039c08100ba01cc2ad408180ba02040a1878d0bfa17e4b9081e3031902063c68601014a17f4874809f0d7a1ba4342808080e318043cb406f80de1342033c0032f46056a02cc09300b101067d180191b6500ce2e680328053010ca0040118ca6187a002c7870d4a1a8c02080110db60004002874703821be42f580f318de0ca42f99721015500163648005018e03aa008c69d0d4602743928d5100221cf4020869d0d461a940138099026639f46be8041004e32b4352818b11ce575a008c73d00d60044038802703f60104092869d0d46019c0dd809902c6159c349870900520e441c295590b3621ac43387b910ae2144420885d066a13ac257808317ba2f3c5e48bd502b2522c20d83fb24fa32945ed80f517b1020e06083690b3500a60fd8b3b024a166c435886710da214442087af09da00a45968b33163603dc6ee92ef11ce122a008c0710d3a1a8c03381bb0132058c32085670082009c34980b50022033c59d802986762292008c1fb024a0e4407195590106041c07f87810b3654dc062886b10ce0364a70885110820fec275846d095e106c93e8ca50052004205ac73d00d501c60138071016a0e6c09f40718d3a1a8c03381bb0132009c0388a9d2f562a4a038c3910d3a1a8c03381bb0e7a01c40358ae080e3159c0338641289d01b63c080ac80cf1cf439288132eb6009c1c486a30e4a1e1c3b9816f0d76204c45b873d00821a743528027164a045412f861d04de5e14033839b02be04c2033c02f171e0edc09b81e9172a2eac5d680c1028205a43e6807110be20f2020c06d0f0e03243528067116e037403680c910260102064c6a30d3a058c000806d0f0e03242b387470d4a06ec0c989a90d4a1a7435181bb004a1e04033802701ca531c0568ada81931a94033869d0d4606ec01281630c8203240c9944f03850326352869d0d4606ec01280990222058c0338027019203f45978b3704021e0c24d917d0b3d032635280670d3a1a8c04c81bb004a04440b1839101ca301424d917d131d031e34e86a3013b06ec04e406d8df61a94033802700da03244ba406d8d4a019c01380c71016206437d8727270201b2063c6a5018e019e0068066818f1be437d87270dd61a94013813300da03240638e7d031603c429c82d70dba409c25183e3004901b6099806c818f123c01386a50df21bec39386eb019204040998e7d01e214e406380ed2c8e2b42078cad702422c9a076c2b905ae445c0bb40c986f60e4459340c781da4d645a0406f801201ba061c6dd018502e600a81c8816f1d642d740658eb60192059c19f03d5028600487a280e700240394075801243f2037c17b058501963b3828480ab0a040f3404f82f21812022c0090eed00d627984c6805b175c05c402989620112011c5130332145a00dc4a320d50006004801b2e0e216c2a689970baa37d40f0861301d600040168023091e024401a842f009e01546d5802880ab002400d97070a9a37d442d81e1132e184c075802d0046123c04885d5006a10bc0f2855d2e06499400e81f5009e116402a807529aa46ec0da802080ab002400d854d132e184c011809102d60732027c1df000201bc0e5804f08b20b02027c45d02b61472011c02d003600244cb861301d6485c000854d02d6216cb8381e105d611346d5804f0a265c94011404f83720024310802505260442011c02d001203ac1758479003611442268001132e184c42d970703c237d42a6851d00460dac95c83cb080222ba011c009003615340b583b50036002442d970703c2008a016c01b0012265c30980eb242e00042a6816b10b65c1c0f085d50c4206b407c848f089a07946d5802d2e4622bc01281110c8e06e4a3c4035801218fcb038cec805b002407c81df02f9000600082a080470074429401b809e00240fc80270c4207643208055003607a4ac3808e8037015402781f903b21904013862100361274011401b80aa013c00e8009039e07e40ec80eb0cb602cc02481bf06f218d40c08027001203ac31080652492006c064849f016d006e01696b52386127c2b6801a805b2f7401a8c1701c615b40164065801209d406380650142108c1ea80250aea47646438f7880cb2f745e98a1300c9031e59980b714262ca202ac04f003a00240e781f903b203ac32d80b3009206fc1bc86410baa009c9e7895b1c8207c40e9925300aa023c0638b49163e02dc54e8b29093e03049c795b70cc5031e00480a1159a2fa4032812100d205a424f8366814300240508127003609842b68f788143) (ReplayFast.packedGroup 6 0x11c086803b010206aa007d30d0bb2095ca0a879d2ed60b640c0803b0bda1094045874b03be075c0f28e49106d002600194150db600240fe8039000200ec2278435002e119c009904704563bec7838c9d1c0500260008035001e50540048062801f505436d80031a96014c12c8051077e090c4a38d19031e22fc8ca85e3004e22ea006c71103d900260008465059e0172003c00d0489001634a940a8007000400380091ef6000c01e87cb007602e432d89248007000c003800901f63dea001c009000a0ccc00380091ef602340348003011202cc09581a5036e08a40ab80d4800b001c0048f7b011a005c014800f00d205c42f1800500420eba002c00500360092014c00f0052001a007c333001301cc003807d0012003c00384d52a56024a004c007001e1354a958009089e01ac272407d889e0022007c00f000e05740384073800e00862258044801f001c0a386db000e057400b80050dba003c010802502460b4a035c44b000d00260048147000d01a668081971ef5001e03486db000d01a600280690f1e001c373806b23f60ecc503829c80d3001c3738ee71a02517414e406380263422022c0190011009657886270049001e00093be800b001c002811d00e1001e0028007008a1b747794045800a011400382f30dba3e82022c005000e047404b86dd0aa1001e16b82e905da3bd404b8ef0800b009c0228133000a001a022c0451cf6018c72c82d505ce39e404b8e7c80c72d9c022c027003a00ac00b86dd008a068c72c811f019a0a042978e7128b20d743c58138808b00746bb402b804e1b740038132803f485c01d401b804e011400d801f06564bcc01380728037009c022801b003e023c19d802a80371e04096832b25e600ec01380690f0204b400d833b01822f7c0318d6516f5018e0138d9f06622fca022c49f0089007e01380631242007c104928b0f1e0f7c8a781d101b5018e013807d011e018c096407d8f0204b2039c33b003d012e36e8133000e0ed43574045893a012a004c00905d601d400080730ab6008402240738072052a004c0990bb20bac03a803b000201cc0048cbb12fa01f400186ac80fb01cc36e807500020a3c03e95f10206527c077811e81335b3401c85a68123024401a8ff281271b6c73f40919e0600ec2338001002e38d42b28cff00ea1f5417590e70122343c7f04091886a11cc2198aa8801300240ff408f801205ca012c0090049021600480b0810700240474081801204d203fc009022501f60048ace80f300242cc407580120242039c0090a0101be00488d480db002410740638012170202cc00922a1012e00480ae8057002460c40239a02008c1998009023a00bc1cf808f0266001c0a2806d1585008e0118d01002e0ccc429802b00de009c5de8145030a0bd40f98e03021a4beca7280471b2a3bdc06f848b09c60bac77d84351e0500ae429832b0666005c01381851a0213542c5802b05ea380c780850711d63bdc2328d87091e3b8c8cb82a70e0d00ae03788528047214c00b871300dd001e01580230002162401380070f0e0d14025811e80572d9c011c02b0a0e13f42c48027004618ba015c58900b2144c37380010b120164bde94b900c600ac3c588770539018e0138001079e01d202cc07500c6043c896805880c7162400094b900e6009c94780790346018a03cc07100b31624279804909e60004615858908ca52e403a80730c5e043c0139163228a259408c868f0cfa0e941588473029e0164166407580025bf2039c001065d01c60388b670dce13da038cb6700df1b9c7fb405780123c1c00c85010896111c2198cb700ae38e202ec00902a1011600481f4807700240754039806a0004a0a801304e500d6373812e806727fc26a83648027005c01c80130d260bbc17a80331ade18a47158e2d09d255e47178e3509c600ec4ff8e1d048e028c70d4033802600e417780330dce36cc01a8243030500d6a0a8fa31c1e1374b6380351f5500cea0a801300720bd434980170b9a0bac022803300ba32fc2098f711a8a3ed4a098fc480bb33fc3ed882d1b6e36d4315837c808b505400982f505de28b4a0a84650a0655e4a1e81f303b61eca009c039002e011436d8dc5282a3f44009841305d5004e6e2801304961b9c7d94013a82a3f4467f8c7f0fba338c01a83af086a004c7f140579fc6066c7fd40458db638e201cc017051a1b6c3d082ef0c524f040018d011dce281c1a98345014d000e001804302ba01fc7bd40179fea3c1436d8ffd05de0f9a00acff51e0a005474682f90dbe3ff200acfb11d1a0bb4782400f8dba039a006c2b5069e3d32004c78d0012003c03a86d100d60d1400686010cbe074405e81a107660bac3378186801f180418f807b001e050ca0a855a801f002418f800f0c0201ec36d806b21d2027c92e831b00ae05945b3400f8c0201ec367806b001a1e3432881872ae100263008073063e002433782eb0342028419c800f0dce5b6c14886dd0c0230dc03890f3010a1ed2007c6010cde0bac0fb8ef28013002418f8601002e01ea004c31f0f1a1b9c004800f028500263c68009001f071c03c40098c0217e436786e701ae061c2fe87ab02f6002457a81a9013e003c00a805d2432011401c859100fa259a01cc05d0bf217f43d5817b0c021b3c37380d7030e002457a81a9013e486402286db002a))) (q (ReplayFast.packedGroup 5 0x214a002c00b003600149a9835d003d002e00d800526a60d7489890b5000600241bc800b065600440d981890a261d845d4808302920854a264011800a002c00881d100250046005801b0692012a005c01b000a59a4860800700da21fc0d3801b000a43042da8007054a0972002c01b0012001c002800b06225b6c009400b800a006c004800700f5001600d8009000e002c013800510ca367c116825d06260daca2e80d3017e0ac2002c0070036002c0d78c990366009c0c282430006002400080110dba0d0c2e782230fb221ec00b945d1b5634dc4ff8c7f000a3dc402a8e2e8023006c00581b3033e009c003821b00060024086825d04620c6c0328011074651d48a293650a260b747f94011800e097400d802700120434008835328ba00042ff8ca300764b3c04a400b8036001c010825d045a002a010c34300560ed2005c01b0266001c00d825d063601940058009000212a41da83f30476143c01680592d22118a00dc0710dba006a00ec007156d006e00d800300e21a1404b899f0f1e4bcc03a83b305d60d84016807e8037001c2d3807100f6004600080970d0a267c0c081230d921b5430a835300760d840084007800e008c01086dd003a000c284930d0066006a011c01d000e0132010c01d000e352c804401d803a008485a86dd00a2175c08d89468043007436e8007002a094200ec01d0002001c0108077027a008a010c01d007e4bec09e84d50002001c001850900c2008c4ff905305de352c020401d800e0cca00cc2f91179001e00c8d4b000e07742a882d505da39e2003c1b50a12004c0039673068e06d4003967302c2007401e8153098a251a00ec1b5000e59cc6b19463069a025c0ee800100620074284801304b2363a00ec3b5002e061400e8f6d18ca38aa00ec2ed1ce231946fd400783ba352c00085090026173c0018509056a39ec0e287db105a00dc12c80068037018402082e705aa402a003c50900c20ad400388790081005617380e8800f018409482b5000e02a40208e9d111d004e001809b004e000c04287810026053401781210159004e0018aa0801f3eb40048e7a801b000c03a82eb0036007400180130032030c007800d002a015c0c18d90801b004c00d84470006007400c80c3001e176412185fb002e06f40488057001a363200dc01300320d7c26d4013808a0d7c22485d900de111c225843304862312007c5d90026003c0374013a82a0064009806709b5004e00185d9066e505400c800100ea0bacb6d84331189003e2f985d92ed60cdc0239415261a095c024800f2a86038402f8b6b1b5205b490b826d0f1e0eb4288400fa82a4c3412b8ca3001e) (q (ReplayFast.packedGroup 3 0x2e003800504ba002c00782d50db600047ce400f8db60034000800700b6345472483208007001400586db0005002e000830f0032003a002c00b0dba0024002400b800208ba002c0010c5d000e00089b302763eb2000c00d00060014003800b00f60014000800704ba08b442990b52ce6005408440018002000e00286dd066600247dd82f51fed0006002800300020014013800b0026214c3429475133e06040ba8123257500060028001000700744294001800a001c005800104ba17b412180110d0a175c39b8117043608c40099475009e010c099800309aa0aac17389ff1f69004e00a8fac80230014429400b8db6) (ReplayFast.packedGroup 1 0x200242d340019e02003400280030012002c0008007053a175c03c80872db1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35028 : (runProg 6 (evenMask 217) (s35028,get4 s35028 0) p35028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h44 h48 h76 h82 h86 h88 h90 h100 h102 h112 h116 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s35028 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,Z7568,(R u1 Z4 1)⟩,⟨(R u15 Z766 15),Z4624,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1809,Z5690,Z1809,Z1809⟩,⟨(R u124 (R u116 Z2691 116) 124),(R Z6896 u44 44),(R u124 (R u116 Z2691 116) 124),(R u124 (R u116 Z2691 116) 124)⟩⟩,⟨⟨Z194,Z3814,Z7768,Z194⟩,⟨Z1083,Z4878,Z1083,Z1083⟩,⟨Z2019,Z6166,Z2019,Z2019⟩,⟨(R u113 Z2943 113),(R (R Z7086 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4062 u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1343,Z5066,Z1343,Z1343⟩,⟨Z2173,Z6412,Z2173,Z2173⟩,⟨(R u127 Z3164 127),(R (R (R (R Z7210 u24 24) u44 44) u82 82) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4264 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1504,Z5293,Z1504,Z1504⟩,⟨Z2381,Z6735,Z2381,Z2381⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7423,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3618,(R Z7626 u44 44),(R u65 Z30 65)⟩,⟨(R u26 Z882 26),Z4698,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1896 u38 38),Z5840,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2753,Z6935,Z2753,Z2753⟩⟩,⟨⟨Z261,Z3873,Z7839,Z261⟩,⟨(R Z1153 u24 24),(R (R Z4921 u76 76) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u36 Z2049 36),(R Z6198 u82 82),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2997,Z7112,Z2997,Z2997⟩⟩,⟨⟨(R u26 Z471 26),(R Z4112 u76 76),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1388,Z5116,Z1388,Z1388⟩,⟨(R (R Z2211 u44 44) u47 47),Z6468,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3203,(R (R Z7233 u44 44) u82 82),Z3203,Z3203⟩⟩,⟨⟨Z704,Z4318,Z704,Z704⟩,⟨Z1520,(R Z5356 u86 86),Z1520,Z1520⟩,⟨(R u48 (R (R Z2479 u44 44) u47 47) 48),(R (R Z6765 u24 24) u88 88),(R u48 (R (R Z2479 u44 44) u47 47) 48),(R u48 (R (R Z2479 u44 44) u47 47) 48)⟩,⟨Z3372,(R (R Z7501 u24 24) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,Z7667,(R u65 Z65 65)⟩,⟨Z969,(R Z4768 u86 86),Z969,Z969⟩,⟨(R u102 Z1958 102),(R Z6010 u44 44),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2806,Z6980,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z308 15),Z3978,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1261,(R (R Z4949 u76 76) u86 86),Z1261,Z1261⟩,⟨Z2116,Z6244,Z2116,Z2116⟩,⟨(R u127 Z3057 127),Z7144,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4164,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1419 u60 60),Z5173,(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨Z2295,(R Z6584 u44 44),Z2295,Z2295⟩,⟨Z3224,(R Z7277 u82 82),Z3224,Z3224⟩⟩,⟨⟨Z723,Z4426,Z723,Z723⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5407 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2537 113),(R (R Z6802 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3452,(R (R Z7521 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3739,Z7717,Z141⟩,⟨Z1025,(R Z4798 u86 86),Z1025,Z1025⟩,⟨(R u102 Z1974 102),(R Z6102 u82 82),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R Z2880 u52 52),(R Z7043 u82 82),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R Z374 u24 24),Z4018,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u26 Z1296 26),(R Z5009 u76 76),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2146,(R (R Z6362 u24 24) u88 88),Z2146,Z2146⟩,⟨(R u124 (R u116 Z3114 116) 124),(R Z7186 u82 82),(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩⟩,⟨⟨Z618,Z4206,Z618,Z618⟩,⟨Z1480,Z5215,Z1480,Z1480⟩,⟨Z2344,(R Z6684 u44 44),Z2344,Z2344⟩,⟨(R u127 Z3251 127),Z7321,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4494,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5481,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,(R Z6834 u44 44),Z2594,Z2594⟩,⟨Z3505,(R (R Z7542 u24 24) u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3585,Z7577,(R u1 Z18 1)⟩,⟨(R u79 Z787 79),Z4632,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1815 u100 100),Z5729,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2707 49),(R Z6907 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3827,Z7783,(R u65 Z221 65)⟩,⟨Z1093,Z4888,Z1093,Z1093⟩,⟨Z2027,(R Z6174 u82 82),Z2027,Z2027⟩,⟨(R u113 Z2953 113),(R (R (R Z7090 u24 24) u44 44) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4076 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1362,(R Z5075 u86 86),Z1362,Z1362⟩,⟨Z2178,Z6424,Z2178,Z2178⟩,⟨Z3177,(R Z7215 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z688,(R Z4272 u86 86),Z688,Z688⟩,⟨Z1508,Z5304,Z1508,Z1508⟩,⟨(R u102 Z2391 102),Z6740,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3292 127),(R Z7439 u44 44),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,(R Z7638 u44 44),(R u1 Z36 1)⟩,⟨Z940,Z4728,Z940,Z940⟩,⟨(R u102 Z1905 102),Z5856,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2771,(R (R Z6946 u24 24) u88 88),Z2771,Z2771⟩⟩,⟨⟨(R Z272 u38 38),Z3877,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1168,(R Z4929 u76 76),Z1168,Z1168⟩,⟨Z2066,(R Z6208 u82 82),Z2066,Z2066⟩,⟨Z3008,Z7120,Z3008,Z3008⟩⟩,⟨⟨(R u26 Z478 26),Z4124,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1393,Z5135,Z1393,Z1393⟩,⟨Z2219,(R Z6476 u44 44),Z2219,Z2219⟩,⟨Z3211,(R (R Z7243 u44 44) u82 82),Z3211,Z3211⟩⟩,⟨⟨Z710,Z4328,Z710,Z710⟩,⟨Z1542,(R Z5366 u86 86),Z1542,Z1542⟩,⟨(R u113 Z2525 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3392,(R (R Z7505 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3697,(R Z7681 u44 44),(R u1 Z91 1)⟩,⟨Z978,Z4777,Z978,Z978⟩,⟨(R u102 Z1962 102),Z6028,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u63 Z2826 63),Z6999,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z3985 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1282 u90 90),(R Z4959 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2128,Z6292,Z2128,Z2128⟩,⟨(R u124 (R u116 Z3099 116) 124),Z7157,(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩⟩,⟨⟨(R u79 Z556 79),Z4178,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u124 Z1438 124),Z5184,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R Z2317 u47 47),Z6608,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3228,(R (R Z7286 u44 44) u82 82),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z731 15),Z4444,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1627 u24 24),Z5432,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2546 49),(R Z6813 u44 44),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3458,(R (R Z7525 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3759,(R Z7726 u44 44),(R u36 Z159 36)⟩,⟨Z1046,Z4827,Z1046,Z1046⟩,⟨Z1978,Z6112,Z1978,Z1978⟩,⟨(R (R Z2884 u24 24) u52 52),(R Z7051 u82 82),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R Z379 u24 24),Z4030,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u26 Z1300 26),(R Z5035 u76 76),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2156,(R (R Z6374 u24 24) u88 88),Z2156,Z2156⟩,⟨(R u124 Z3120 124),(R Z7193 u82 82),(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u15 Z622 15),Z4224,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1491,Z5240,Z1491,Z1491⟩,⟨(R u48 Z2349 48),Z6713,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3255 127),Z7349,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4510,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5500,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6851 u44 44),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3517,(R (R Z7550 u24 24) u88 88),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3594,Z7584,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4648,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1825 36),Z5738,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2732 113),(R Z6911 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3831,(R Z7808 u44 44),(R u65 Z232 65)⟩,⟨(R Z1097 u24 24),(R (R Z4905 u76 76) u86 86),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u48 (R u36 Z2035 36) 48),(R Z6182 u82 82),(R u48 (R u36 Z2035 36) 48),(R u48 (R u36 Z2035 36) 48)⟩,⟨Z2961,Z7096,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z446 65),(R Z4092 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,(R Z5081 u86 86),Z1369,Z1369⟩,⟨Z2182,Z6448,Z2182,Z2182⟩,⟨Z3194,(R Z7220 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z692,(R Z4290 u86 86),Z692,Z692⟩,⟨(R u26 Z1512 26),(R Z5320 u86 86),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R Z2397 u112 112),Z6747,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3299 127),Z7459,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3652,Z7645,(R u1 Z40 1)⟩,⟨Z951,(R Z4740 u76 76),Z951,Z951⟩,⟨Z1923,Z5972,Z1923,Z1923⟩,⟨Z2781,(R (R Z6952 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u102 Z282 102),Z3881,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1177 u88 88),(R Z4934 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2084,(R (R Z6216 u44 44) u82 82),Z2084,Z2084⟩,⟨(R u63 Z3031 63),Z7124,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4128 u86 86),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u26 Z1397 26),Z5142,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2230,(R Z6516 u44 44),Z2230,Z2230⟩,⟨Z3216,(R (R Z7252 u44 44) u82 82),Z3216,Z3216⟩⟩,⟨⟨Z715,Z4348,Z715,Z715⟩,⟨(R Z1550 u86 86),(R Z5372 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2529 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3397,(R (R Z7510 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,(R Z7692 u44 44),(R u65 Z116 65)⟩,⟨(R (R Z995 u24 24) u52 52),(R Z4786 u86 86),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R u102 Z1966 102),Z6044,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u127 Z2841 127),(R Z7022 u44 44),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3990,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1287,(R Z4984 u76 76),Z1287,Z1287⟩,⟨Z2134,Z6304,Z2134,Z2134⟩,⟨(R u124 (R u116 Z3106 116) 124),(R Z7163 u44 44),(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨Z579,(R Z4189 u86 86),Z579,Z579⟩,⟨Z1464,(R Z5196 u86 86),Z1464,Z1464⟩,⟨Z2329,Z6632,Z2329,Z2329⟩,⟨(R u63 Z3234 63),Z7296,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4466,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1631 u24 24),Z5447,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2550 49),Z6820,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3465,(R (R Z7530 u24 24) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z173,Z3763,(R Z7749 u44 44),Z173⟩,⟨Z1069,Z4846,Z1069,Z1069⟩,⟨(R Z2003 u47 47),Z6122,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u116 Z2896 116),(R (R Z7068 u24 24) u88 88),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z390,Z4046,Z390,Z390⟩,⟨(R u26 Z1304 26),(R Z5041 u76 76),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2164,(R (R Z6388 u24 24) u88 88),Z2164,Z2164⟩,⟨(R u63 Z3128 63),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4236,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1495,Z5251,Z1495,Z1495⟩,⟨Z2358,Z6720,Z2358,Z2358⟩,⟨(R u127 Z3259 127),(R (R Z7401 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z758,Z4530,Z758,Z758⟩,⟨Z1712,Z5605,Z1712,Z1712⟩,⟨(R u113 Z2633 113),(R Z6874 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3530,(R (R Z7556 u24 24) u88 88),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R Z7600 u44 44),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4664,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z5751,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R u113 Z2743 113),(R Z6916 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z244,Z3848,(R Z7825 u44 44),Z244⟩,⟨Z1141,(R Z4914 u76 76),Z1141,Z1141⟩,⟨(R u48 Z2039 48),(R Z6190 u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u26 Z2984 26),(R Z7102 u44 44),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4098 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1376,(R Z5087 u86 86),Z1376,Z1376⟩,⟨Z2186,Z6456,Z2186,Z2186⟩,⟨Z3198,(R Z7228 u82 82),Z3198,Z3198⟩⟩,⟨⟨Z696,(R Z4302 u86 86),Z696,Z696⟩,⟨Z1516,(R Z5346 u86 86),Z1516,Z1516⟩,⟨(R u48 (R (R Z2475 u44 44) u47 47) 48),(R Z6752 u82 82),(R u48 (R (R Z2475 u44 44) u47 47) 48),(R u48 (R (R Z2475 u44 44) u47 47) 48)⟩,⟨Z3325,(R (R Z7491 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,Z7653,(R u1 Z44 1)⟩,⟨Z964,(R Z4752 u86 86),Z964,Z964⟩,⟨(R u102 Z1954 102),Z5996,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u102 Z2791 102),(R (R Z6958 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u102 Z291 102),(R Z3911 u86 86),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1235,(R (R Z4941 u76 76) u86 86),Z1235,Z1235⟩,⟨Z2110,(R Z6230 u82 82),Z2110,Z2110⟩,⟨(R u127 (R u124 Z3049 124) 127),Z7133,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4146,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 Z1405 26),Z5167,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2240,Z6566,Z2240,Z2240⟩,⟨Z3220,(R Z7263 u82 82),Z3220,Z3220⟩⟩,⟨⟨Z719,Z4366,Z719,Z719⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5398 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),(R (R Z6797 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3434,(R (R Z7515 u24 24) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3721,Z7701,(R u65 Z127 65)⟩,⟨(R u116 Z1006 116),(R Z4792 u86 86),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u102 Z1970 102),Z6076,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2850 127),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z349,Z4002,Z349,Z349⟩,⟨(R u26 Z1292 26),(R Z5004 u76 76),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2142,(R (R Z6350 u24 24) u88 88),Z2142,Z2142⟩,⟨(R u124 Z3110 124),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R Z588 u44 44),Z4194,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1470,(R Z5202 u86 86),Z1470,Z1470⟩,⟨Z2340,Z6652,Z2340,Z2340⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7313 u24 24) u88 88),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4482,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1654 u88 88),Z5458,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6828,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3493,(R (R Z7537 u24 24) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3771,Z7758,(R Z190 u100 100)⟩,⟨(R Z1074 u86 86),Z4854,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2010,Z6144,Z2010,Z2010⟩,⟨(R u49 Z2920 49),(R (R Z7082 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4054 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1308 26),(R Z5057 u86 86),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2169,Z6402,Z2169,Z2169⟩,⟨(R u127 Z3153 127),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4252,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1500,Z5265,Z1500,Z1500⟩,⟨Z2367,(R Z6731 u82 82),Z2367,Z2367⟩,⟨(R u127 Z3263 127),(R (R Z7407 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4542,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R Z1762 u100 100),Z5656,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u124 (R u116 Z2678 116) 124),(R Z6884 u82 82),(R u124 (R u116 Z2678 116) 124),(R u124 (R u116 Z2678 116) 124)⟩,⟨Z3539,(R (R Z7562 u24 24) u88 88),Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,Z7569,(R u1 Z5 1)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4626,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R Z1812 u100 100),Z5699,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u116 (R Z2696 u100 100) 116),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨(R u1 Z200 1),Z3817,(R Z7771 u44 44),(R u1 Z200 1)⟩,⟨Z1084,Z4880,Z1084,Z1084⟩,⟨Z2022,Z6168,Z2022,Z2022⟩,⟨(R u113 Z2946 113),(R (R Z7087 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4064 u76 76),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1350,Z5070,Z1350,Z1350⟩,⟨Z2175,Z6416,Z2175,Z2175⟩,⟨(R u127 Z3165 127),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z669,(R Z4266 u86 86),Z669,Z669⟩,⟨(R u26 Z1505 26),Z5295,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u102 Z2382 102),Z6736,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3273 63),Z7424,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,Z7633,(R u65 Z31 65)⟩,⟨Z887,Z4706,Z887,Z887⟩,⟨(R u102 Z1899 102),Z5844,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2755,Z6936,Z2755,Z2755⟩⟩,⟨⟨(R Z269 u38 38),Z3874,(R Z7845 u44 44),(R Z269 u38 38)⟩,⟨(R Z1154 u24 24),(R Z4924 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u48 Z2050 48),(R Z6200 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u124 Z3002 124),(R Z7113 u44 44),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z472,(R Z4118 u76 76),Z472,Z472⟩,⟨Z1389,Z5120,Z1389,Z1389⟩,⟨(R (R Z2212 u44 44) u47 47),Z6470,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3208,(R Z7236 u82 82),Z3208,Z3208⟩⟩,⟨⟨Z705,Z4320,Z705,Z705⟩,⟨Z1529,(R Z5360 u86 86),Z1529,Z1529⟩,⟨(R u49 Z2510 49),Z6773,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3375,(R (R Z7502 u24 24) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3683,(R Z7668 u44 44),(R u65 Z66 65)⟩,⟨Z970,Z4771,Z970,Z970⟩,⟨(R u102 Z1959 102),(R Z6012 u44 44),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2808 63),Z6981,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3980,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1273,(R (R Z4951 u76 76) u86 86),Z1273,Z1273⟩,⟨Z2119,Z6246,Z2119,Z2119⟩,⟨(R u127 Z3061 127),(R Z7147 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4168,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1425,Z5175,Z1425,Z1425⟩,⟨Z2300,Z6598,Z2300,Z2300⟩,⟨Z3225,(R (R Z7278 u44 44) u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z726 15),Z4428,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5409 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2538 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3454,(R (R Z7522 u24 24) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3745,(R Z7718 u44 44),(R u36 Z150 36)⟩,⟨Z1031,Z4802,Z1031,Z1031⟩,⟨(R u102 Z1975 102),(R Z6104 u82 82),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z7044 u82 82),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨Z375,Z4020,Z375,Z375⟩,⟨(R u26 Z1297 26),(R Z5011 u76 76),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2153,(R (R Z6366 u24 24) u88 88),Z2153,Z2153⟩,⟨(R u124 (R u116 Z3115 116) 124),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩⟩,⟨⟨(R u15 Z619 15),Z4208,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1481,Z5219,Z1481,Z1481⟩,⟨Z2345,(R Z6686 u44 44),Z2345,Z2345⟩,⟨(R u127 Z3252 127),Z7332,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4496,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5489,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2608 49),Z6842,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3506,(R (R Z7545 u24 24) u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,Z7578,(R u65 Z19 65)⟩,⟨(R u79 Z792 79),Z4638,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1817,Z5731,Z1817,Z1817⟩,⟨(R u49 Z2719 49),(R Z6908 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3828,(R Z7787 u44 44),(R u65 Z225 65)⟩,⟨Z1094,Z4895,Z1094,Z1094⟩,⟨Z2028,(R Z6176 u82 82),Z2028,Z2028⟩,⟨(R u113 Z2955 113),(R (R Z7091 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4078 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1363,(R Z5076 u86 86),Z1363,Z1363⟩,⟨Z2179,(R Z6432 u44 44),Z2179,Z2179⟩,⟨Z3186,(R Z7216 u82 82),Z3186,Z3186⟩⟩,⟨⟨Z689,(R Z4282 u86 86),Z689,Z689⟩,⟨Z1509,Z5311,Z1509,Z1509⟩,⟨(R u102 Z2392 102),Z6742,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3294 127),Z7440,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,Z7641,(R u1 Z37 1)⟩,⟨Z941,(R Z4733 u76 76),Z941,Z941⟩,⟨(R u102 Z1906 102),Z5956,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2774 u38 38),(R (R Z6947 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z273 u38 38),Z3878,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1171,(R Z4930 u76 76),Z1171,Z1171⟩,⟨(R u102 Z2072 102),(R Z6210 u82 82),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z3016 u90 90),Z7121,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z492,(R Z4125 u86 86),Z492,Z492⟩,⟨Z1394,Z5137,Z1394,Z1394⟩,⟨Z2224,Z6488,Z2224,Z2224⟩,⟨Z3212,(R Z7244 u82 82),Z3212,Z3212⟩⟩,⟨⟨Z711,Z4338,Z711,Z711⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5367 u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2526 113),Z6782,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3393,(R (R Z7506 u24 24) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3701,Z7687,(R u1 Z92 1)⟩,⟨Z984,Z4781,Z984,Z984⟩,⟨(R u102 Z1963 102),Z6032,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u127 Z2834 127),(R Z7004 u44 44),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z3986 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1283 u90 90),(R Z4960 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2130,(R (R Z6294 u24 24) u88 88),Z2130,Z2130⟩,⟨(R u124 Z3100 124),(R Z7158 u44 44),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u79 Z557 79),Z4180,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5186,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R Z2318 u47 47),(R Z6612 u44 44),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3229,(R Z7288 u82 82),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z732 15),Z4448,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1628 u24 24),Z5435,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2547 49),Z6817,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,(R (R (R Z7526 u24 24) u44 44) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3760,Z7729,(R u36 Z160 36)⟩,⟨Z1048,Z4831,Z1048,Z1048⟩,⟨(R Z1998 u47 47),(R (R Z6114 u24 24) u88 88),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z7052 u82 82),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨Z380,Z4032,Z380,Z380⟩,⟨(R u26 Z1301 26),(R Z5036 u76 76),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R Z2159 u44 44),(R (R (R Z6382 u24 24) u44 44) u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3124,(R Z7195 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z630 15),Z4228,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1492,Z5241,Z1492,Z1492⟩,⟨(R u48 Z2351 48),(R Z6714 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3256 127),Z7393,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4522,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5591,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6858 u44 44),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3524,(R (R Z7551 u24 24) u88 88),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,Z7587,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4652,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1831 36),Z5740,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2733 113),(R (R Z6912 u44 44) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3832,(R Z7818 u44 44),(R u65 Z233 65)⟩,⟨(R Z1098 u24 24),(R Z4906 u76 76),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u36 Z2036 36),(R Z6184 u82 82),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2965,Z7097,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),(R Z4094 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,(R Z5082 u86 86),Z1370,Z1370⟩,⟨Z2183,Z6450,Z2183,Z2183⟩,⟨Z3195,(R (R Z7222 u44 44) u82 82),Z3195,Z3195⟩⟩,⟨⟨Z693,(R Z4292 u86 86),Z693,Z693⟩,⟨(R u26 Z1513 26),(R Z5326 u86 86),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6749 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3321,(R Z7481 u44 44),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3654,Z7646,(R u1 Z41 1)⟩,⟨Z952,(R Z4744 u76 76),Z952,Z952⟩,⟨(R u102 Z1951 102),(R (R Z5974 u24 24) u88 88),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u102 Z2782 102),(R (R (R Z6954 u24 24) u44 44) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z284,Z3885,Z284,Z284⟩,⟨(R Z1179 u88 88),(R Z4936 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2095,(R Z6218 u82 82),Z2095,Z2095⟩,⟨(R u63 Z3036 63),Z7127,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4130,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1399,Z5145,Z1399,Z1399⟩,⟨Z2236,Z6532,Z2236,Z2236⟩,⟨Z3217,(R Z7255 u82 82),Z3217,Z3217⟩⟩,⟨⟨Z716,Z4350,Z716,Z716⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5390 u86 86),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2530 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3399,(R (R Z7511 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,Z7696,(R u65 Z117 65)⟩,⟨(R (R Z996 u24 24) u52 52),(R Z4787 u86 86),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨(R u102 Z1967 102),(R (R Z6046 u24 24) u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2846 127),(R Z7027 u44 44),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3992,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1289 26),(R Z4985 u76 76),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2135,(R Z6332 u44 44),Z2135,Z2135⟩,⟨(R u124 Z3107 124),(R Z7166 u44 44),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨Z582,(R Z4190 u86 86),Z582,Z582⟩,⟨Z1465,(R Z5197 u86 86),Z1465,Z1465⟩,⟨Z2331,(R Z6636 u44 44),Z2331,Z2331⟩,⟨(R u63 Z3237 63),(R (R Z7307 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4468,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1644,Z5451,Z1644,Z1644⟩,⟨(R u49 Z2551 49),Z6822,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3467,(R (R Z7532 u24 24) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z179,Z3764,Z7750,Z179⟩,⟨(R Z1070 u86 86),Z4851,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2004,Z6124,Z2004,Z2004⟩,⟨(R u116 Z2897 116),Z7069,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z392,Z4048,Z392,Z392⟩,⟨(R u26 Z1305 26),(R Z5044 u76 76),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2166,(R (R Z6394 u24 24) u88 88),Z2166,Z2166⟩,⟨(R u63 Z3140 63),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4242,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1496,Z5255,Z1496,Z1496⟩,⟨(R u48 Z2360 48),Z6721,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3260 127),(R (R Z7402 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4532,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1737 u38 38),Z5607,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2634 113),(R Z6876 u44 44),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3531,(R (R (R Z7557 u24 24) u44 44) u88 88),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,Z7604,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4672,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,Z5820,Z1871,Z1871⟩,⟨(R u113 Z2744 113),(R (R Z6918 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z247,Z3854,(R Z7826 u44 44),Z247⟩,⟨Z1142,(R Z4916 u76 76),Z1142,Z1142⟩,⟨Z2040,(R Z6192 u82 82),Z2040,Z2040⟩,⟨(R Z2986 u60 60),Z7106,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z455,(R Z4100 u76 76),Z455,Z455⟩,⟨Z1381,Z5091,Z1381,Z1381⟩,⟨Z2187,Z6460,Z2187,Z2187⟩,⟨Z3199,(R Z7229 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z697,(R Z4304 u86 86),Z697,Z697⟩,⟨(R u26 Z1517 26),(R Z5349 u86 86),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u48 (R (R Z2476 u44 44) u47 47) 48),(R (R Z6759 u44 44) u82 82),(R u48 (R (R Z2476 u44 44) u47 47) 48),(R u48 (R (R Z2476 u44 44) u47 47) 48)⟩,⟨Z3326,(R (R Z7494 u24 24) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3666,(R Z7655 u44 44),(R u1 Z45 1)⟩,⟨Z965,Z4757,Z965,Z965⟩,⟨(R u102 Z1955 102),Z6000,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u102 Z2793 102),Z6971,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z294 u86 86),Z3922,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u26 Z1236 26),(R (R Z4944 u76 76) u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2112,(R Z6232 u82 82),Z2112,Z2112⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7136,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z512,Z4148,Z512,Z512⟩,⟨(R u26 Z1406 26),Z5169,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2241,Z6568,Z2241,Z2241⟩,⟨Z3221,(R Z7264 u82 82),Z3221,Z3221⟩⟩,⟨⟨Z720,Z4368,Z720,Z720⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5400 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),(R (R Z6799 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3436,(R (R (R Z7517 u24 24) u44 44) u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3724,(R Z7707 u44 44),(R u65 Z128 65)⟩,⟨(R u116 Z1016 116),(R Z4793 u86 86),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R u102 Z1971 102),Z6080,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u127 Z2852 127),(R Z7040 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z353,Z4004,Z353,Z353⟩,⟨(R u26 Z1293 26),(R Z5005 u76 76),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2143,(R (R Z6354 u24 24) u88 88),Z2143,Z2143⟩,⟨(R u124 (R u116 Z3111 116) 124),(R Z7175 u82 82),(R u124 (R u116 Z3111 116) 124),(R u124 (R u116 Z3111 116) 124)⟩⟩,⟨⟨(R Z589 u44 44),Z4196,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1471,(R Z5203 u86 86),Z1471,Z1471⟩,⟨Z2341,(R Z6656 u44 44),Z2341,Z2341⟩,⟨(R u127 Z3248 127),(R (R (R Z7315 u24 24) u44 44) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4486,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1655,Z5459,Z1655,Z1655⟩,⟨(R u113 Z2572 113),Z6829,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3495,(R (R Z7538 u24 24) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3773,(R Z7759 u44 44),(R (R Z191 u76 76) u100 100)⟩,⟨Z1075,Z4856,Z1075,Z1075⟩,⟨Z2013,Z6148,Z2013,Z2013⟩,⟨(R u49 Z2921 49),(R (R Z7083 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z401,(R Z4056 u76 76),Z401,Z401⟩,⟨(R u26 Z1309 26),Z5061,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2170,Z6404,Z2170,Z2170⟩,⟨(R u127 Z3154 127),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4254 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1501 26),Z5267,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2373 u38 38),Z6732,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3266 63),(R (R Z7409 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4544,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1765,Z5660,Z1765,Z1765⟩,⟨(R u124 (R u116 Z2682 116) 124),(R (R Z6887 u24 24) u88 88),(R u124 (R u116 Z2682 116) 124),(R u124 (R u116 Z2682 116) 124)⟩,⟨Z3540,(R (R Z7563 u24 24) u88 88),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3575,Z7571,(R u1 Z6 1)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4628,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R Z1813 u100 100),Z5725,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2700,(R Z6905 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z201 1),Z3823,(R Z7777 u44 44),(R u1 Z201 1)⟩,⟨Z1085,Z4882,Z1085,Z1085⟩,⟨Z2024,(R Z6170 u82 82),Z2024,Z2024⟩,⟨(R u113 Z2947 113),(R (R Z7088 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4070 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1355,Z5072,Z1355,Z1355⟩,⟨Z2176,Z6420,Z2176,Z2176⟩,⟨(R u127 Z3166 127),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z671,(R Z4268 u86 86),Z671,Z671⟩,⟨(R u26 Z1506 26),Z5297,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u102 Z2383 102),Z6738,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7429 u44 44),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,Z7634,(R u65 Z32 65)⟩,⟨Z917,Z4708,Z917,Z917⟩,⟨(R u102 Z1900 102),Z5846,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2762,Z6937,Z2762,Z2762⟩⟩,⟨⟨(R Z270 u38 38),Z3875,(R Z7848 u44 44),(R Z270 u38 38)⟩,⟨Z1155,(R Z4925 u76 76),Z1155,Z1155⟩,⟨(R u102 Z2059 102),(R Z6202 u82 82),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u124 Z3003 124),Z7116,(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4120 u76 76),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1390,Z5127,Z1390,Z1390⟩,⟨(R (R Z2214 u44 44) u47 47),Z6472,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3209,(R Z7237 u82 82),Z3209,Z3209⟩⟩,⟨⟨Z708,Z4322,Z708,Z708⟩,⟨Z1530,(R Z5362 u86 86),Z1530,Z1530⟩,⟨(R u49 Z2514 49),(R Z6774 u44 44),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3378,(R (R Z7503 u24 24) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3684,Z7672,(R u65 Z68 65)⟩,⟨Z972,Z4773,Z972,Z972⟩,⟨(R u102 Z1960 102),Z6024,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2814 63),(R Z6987 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3982,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1274,(R Z4955 u76 76),Z1274,Z1274⟩,⟨Z2121,(R Z6276 u44 44),Z2121,Z2121⟩,⟨(R u127 Z3062 127),(R Z7153 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4170,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u124 Z1427 124),Z5177,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2312,Z6600,Z2312,Z2312⟩,⟨Z3226,(R (R Z7283 u44 44) u82 82),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z727 15),Z4438,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5411 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2539 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3455,(R (R Z7523 u24 24) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3756,(R Z7723 u44 44),(R u36 Z156 36)⟩,⟨Z1032,Z4806,Z1032,Z1032⟩,⟨(R u102 Z1976 102),Z6106,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z7046 u82 82),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R Z377 u24 24),Z4024,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u26 Z1298 26),(R Z5029 u76 76),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2154,(R (R Z6368 u24 24) u88 88),Z2154,Z2154⟩,⟨(R u124 Z3116 124),(R Z7191 u82 82),(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R u15 Z620 15),Z4210,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1482,Z5236,Z1482,Z1482⟩,⟨Z2347,(R Z6688 u44 44),Z2347,Z2347⟩,⟨(R u127 Z3253 127),(R Z7338 u44 44),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4502,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5491,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6843 u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3508,(R (R (R Z7547 u24 24) u44 44) u88 88),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,Z7581,(R u65 Z20 65)⟩,⟨(R (R Z810 u76 76) u112 112),Z4640,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u36 Z1819 36),Z5732,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2727 113),(R Z6909 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3829,(R Z7789 u44 44),(R u65 Z226 65)⟩,⟨Z1095,Z4902,Z1095,Z1095⟩,⟨Z2029,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2029,Z2029⟩,⟨(R u113 Z2956 113),(R (R Z7093 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4080 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1364,(R Z5077 u86 86),Z1364,Z1364⟩,⟨Z2180,Z6444,Z2180,Z2180⟩,⟨Z3188,(R Z7217 u82 82),Z3188,Z3188⟩⟩,⟨⟨Z690,(R Z4284 u86 86),Z690,Z690⟩,⟨Z1510,(R Z5315 u86 86),Z1510,Z1510⟩,⟨Z2393,(R Z6743 u44 44),Z2393,Z2393⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7442,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,Z7642,(R u1 Z38 1)⟩,⟨Z948,(R Z4734 u76 76),Z948,Z948⟩,⟨Z1911,(R Z5962 u82 82),Z1911,Z1911⟩,⟨(R Z2776 u38 38),(R (R Z6948 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z275,Z3879,Z275,Z275⟩,⟨Z1174,(R Z4931 u76 76),Z1174,Z1174⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6212 u82 82),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z3018,Z7122,Z3018,Z3018⟩⟩,⟨⟨Z503,(R Z4126 u86 86),Z503,Z503⟩,⟨(R u26 Z1395 26),Z5140,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2225,Z6490,Z2225,Z2225⟩,⟨Z3213,(R Z7246 u82 82),Z3213,Z3213⟩⟩,⟨⟨Z713,Z4340,Z713,Z713⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5368 u86 86),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2527 113),Z6786,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3394,(R (R (R Z7507 u24 24) u44 44) u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3703,Z7688,(R u1 Z104 1)⟩,⟨(R Z991 u24 24),Z4783,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u102 Z1964 102),(R Z6034 u82 82),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u127 Z2837 127),Z7007,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z3987 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1285 u90 90),(R Z4963 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2131,Z6300,Z2131,Z2131⟩,⟨(R u124 Z3101 124),Z7159,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z562 u76 76),Z4186,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1447,(R Z5193 u86 86),Z1447,Z1447⟩,⟨(R Z2319 u47 47),Z6624,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3232 63),(R Z7292 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4458,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1629,Z5436,Z1629,Z1629⟩,⟨(R u49 Z2548 49),Z6818,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3462,(R (R Z7527 u24 24) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3761,(R Z7736 u44 44),(R u36 Z161 36)⟩,⟨Z1063,Z4838,Z1063,Z1063⟩,⟨(R Z2001 u47 47),Z6118,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u116 Z2886 116),(R (R Z7054 u24 24) u88 88),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z383,Z4038,Z383,Z383⟩,⟨(R u26 Z1302 26),(R Z5037 u76 76),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2162 u44 44),(R (R (R Z6384 u24 24) u44 44) u88 88),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3126 63),(R (R Z7197 u44 44) u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4232,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1493,Z5244,Z1493,Z1493⟩,⟨(R u48 Z2352 48),Z6716,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3257 127),(R (R Z7399 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4524,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5601,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6864 u44 44),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3527,(R (R (R Z7552 u24 24) u44 44) u88 88),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R Z7592 u44 44),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4656,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z5742,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R u113 Z2738 113),(R Z6913 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3842,Z7819,(R u65 Z237 65)⟩,⟨(R Z1102 u24 24),(R Z4908 u76 76),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u36 Z2037 36),(R Z6186 u82 82),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u26 Z2972 26),Z7098,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4095 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1371,(R Z5083 u86 86),Z1371,Z1371⟩,⟨Z2184,Z6452,Z2184,Z2184⟩,⟨Z3196,(R Z7226 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z694,(R Z4294 u86 86),Z694,Z694⟩,⟨Z1514,(R Z5341 u86 86),Z1514,Z1514⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3323,(R (R Z7489 u24 24) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3656,(R Z7647 u44 44),(R u1 Z42 1)⟩,⟨Z960,(R Z4748 u76 76),Z960,Z960⟩,⟨(R u102 Z1952 102),Z5980,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u102 Z2787 102),(R (R Z6955 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 Z286 102),Z3886,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1180 u88 88),(R (R Z4937 u76 76) u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2107,(R Z6220 u82 82),Z2107,Z2107⟩,⟨(R u63 Z3037 63),Z7131,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4140,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1400,Z5147,Z1400,Z1400⟩,⟨Z2237,Z6536,Z2237,Z2237⟩,⟨Z3218,(R Z7256 u82 82),Z3218,Z3218⟩⟩,⟨⟨Z717,Z4358,Z717,Z717⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5394 u86 86),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2531 113),(R (R Z6795 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3432,(R (R Z7512 u24 24) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3718,Z7698,(R u65 Z118 65)⟩,⟨Z1004,(R Z4788 u86 86),Z1004,Z1004⟩,⟨(R u102 Z1968 102),Z6056,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2847 127),(R Z7029 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3998,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1290 26),(R Z4988 u76 76),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2136,Z6344,Z2136,Z2136⟩,⟨(R u124 (R u116 Z3108 116) 124),Z7169,(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩⟩,⟨⟨Z586,(R Z4191 u86 86),Z586,Z586⟩,⟨Z1468,(R Z5200 u86 86),Z1468,Z1468⟩,⟨Z2338,Z6648,Z2338,Z2338⟩,⟨(R u63 Z3238 63),(R (R Z7308 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4470,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1645,Z5456,Z1645,Z1645⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6824 u44 44),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3488,(R (R (R Z7534 u24 24) u44 44) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3765,(R Z7754 u44 44),(R Z188 u76 76)⟩,⟨(R Z1071 u86 86),Z4852,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2006,Z6136,Z2006,Z2006⟩,⟨(R Z2909 u88 88),Z7070,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z394,(R Z4050 u76 76),Z394,Z394⟩,⟨(R u26 Z1306 26),(R Z5046 u76 76),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2167,(R (R Z6398 u24 24) u88 88),Z2167,Z2167⟩,⟨(R u127 Z3151 127),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4244,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1497,Z5260,Z1497,Z1497⟩,⟨(R u48 Z2361 48),(R Z6726 u44 44),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3261 127),(R (R Z7404 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4534,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1755 102),Z5629,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2635 113),(R Z6877 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3536,(R (R (R Z7559 u24 24) u44 44) u88 88),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3616,(R Z7613 u44 44),(R u65 Z28 65)⟩,⟨(R u26 Z875 26),Z4684,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1886,Z5827,Z1886,Z1886⟩,⟨(R u113 Z2745 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z258,Z3861,(R Z7833 u44 44),Z258⟩,⟨(R Z1150 u24 24),(R Z4918 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u48 (R u36 Z2047 36) 48),(R Z6194 u82 82),(R u48 (R u36 Z2047 36) 48),(R u48 (R u36 Z2047 36) 48)⟩,⟨(R u124 Z2992 124),Z7108,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨Z459,(R Z4104 u76 76),Z459,Z459⟩,⟨Z1382,Z5095,Z1382,Z1382⟩,⟨Z2188,Z6462,Z2188,Z2188⟩,⟨Z3200,(R Z7230 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z702,(R Z4310 u86 86),Z702,Z702⟩,⟨(R u26 Z1518 26),(R Z5351 u86 86),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R Z6762 u82 82),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨Z3328,(R (R (R Z7496 u24 24) u44 44) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3668,Z7659,(R u65 Z62 65)⟩,⟨Z966,Z4761,Z966,Z966⟩,⟨(R u102 Z1956 102),Z6004,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2796 102),Z6972,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z300,(R Z3974 u76 76),Z300,Z300⟩,⟨(R u26 Z1241 26),(R (R Z4945 u76 76) u86 86),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2113,(R (R Z6240 u24 24) u88 88),Z2113,Z2113⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7140 u44 44),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4158,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u26 Z1408 26),Z5171,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u124 Z2271 124),Z6580,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3222,(R (R Z7267 u44 44) u82 82),Z3222,Z3222⟩⟩,⟨⟨Z721,Z4422,Z721,Z721⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5402 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),(R (R Z6800 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3437,(R (R Z7518 u24 24) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,Z7708,(R u65 Z129 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4794 u86 86),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u102 Z1972 102),Z6096,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2855,(R Z7041 u82 82),Z2855,Z2855⟩⟩,⟨⟨Z360,Z4006,Z360,Z360⟩,⟨(R u26 Z1294 26),(R Z5006 u76 76),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2144,(R (R Z6356 u24 24) u88 88),Z2144,Z2144⟩,⟨(R u124 (R u116 Z3112 116) 124),(R Z7177 u82 82),(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩⟩,⟨⟨(R Z590 u44 44),Z4202,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1478,(R Z5205 u86 86),Z1478,Z1478⟩,⟨Z2342,Z6668,Z2342,Z2342⟩,⟨(R u127 Z3249 127),(R (R Z7316 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4488,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1656 u88 88),Z5461,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2573 113),Z6830,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3496,(R (R Z7539 u24 24) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3810,(R Z7762 u44 44),(R (R Z192 u76 76) u100 100)⟩,⟨Z1081,Z4858,Z1081,Z1081⟩,⟨Z2015,(R Z6152 u44 44),Z2015,Z2015⟩,⟨(R u49 Z2932 49),(R (R Z7084 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4058 u76 76) u86 86),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u26 Z1310 26),Z5062,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2171,Z6408,Z2171,Z2171⟩,⟨(R u127 Z3162 127),(R (R (R Z7208 u24 24) u82 82) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4256 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1502,Z5289,Z1502,Z1502⟩,⟨(R u102 Z2379 102),Z6733,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7410 u24 24) u88 88),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4550,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1770 36),Z5662,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u124 (R u116 Z2684 116) 124),Z6889,(R u124 (R u116 Z2684 116) 124),(R u124 (R u116 Z2684 116) 124)⟩,⟨Z3542,(R (R Z7566 u24 24) u88 88),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3577,(R Z7573 u44 44),(R u1 Z12 1)⟩,⟨(R u79 Z786 79),Z4630,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1814 u100 100),Z5727,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2706 49),(R Z6906 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3826,(R Z7782 u44 44),(R u1 Z213 1)⟩,⟨Z1086,Z4886,Z1086,Z1086⟩,⟨Z2025,(R Z6172 u82 82),Z2025,Z2025⟩,⟨(R u113 Z2952 113),(R (R Z7089 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4072 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1356,(R Z5073 u86 86),Z1356,Z1356⟩,⟨Z2177,Z6422,Z2177,Z2177⟩,⟨Z3175,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3175,Z3175⟩⟩,⟨⟨Z676,(R Z4270 u86 86),Z676,Z676⟩,⟨(R u26 Z1507 26),Z5300,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2384,Z6739,Z2384,Z2384⟩,⟨(R u127 (R u124 Z3291 124) 127),Z7433,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z7636,(R u65 Z34 65)⟩,⟨Z922,Z4726,Z922,Z922⟩,⟨(R u102 Z1901 102),Z5851,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2768,(R Z6941 u44 44),Z2768,Z2768⟩⟩,⟨⟨(R Z271 u38 38),Z3876,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1167,(R Z4926 u76 76),Z1167,Z1167⟩,⟨(R u102 Z2060 102),(R Z6204 u82 82),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u124 Z3005 124),Z7117,(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨(R u26 Z476 26),Z4122,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1392,Z5131,Z1392,Z1392⟩,⟨Z2217,(R Z6474 u44 44),Z2217,Z2217⟩,⟨Z3210,(R Z7241 u82 82),Z3210,Z3210⟩⟩,⟨⟨Z709,Z4326,Z709,Z709⟩,⟨Z1536,(R Z5365 u86 86),Z1536,Z1536⟩,⟨(R u49 Z2524 49),Z6777,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3380,(R (R Z7504 u24 24) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3686,Z7677,(R u65 Z70 65)⟩,⟨Z973,Z4776,Z973,Z973⟩,⟨(R u102 Z1961 102),Z6026,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u63 Z2815 63),Z6990,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3984,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1280,(R Z4958 u76 76),Z1280,Z1280⟩,⟨Z2125,Z6290,Z2125,Z2125⟩,⟨(R u127 Z3063 127),Z7154,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4172,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u124 Z1429 124),Z5182,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2313,Z6604,Z2313,Z2313⟩,⟨Z3227,(R (R Z7285 u44 44) u82 82),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z728 15),Z4440,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1606,(R Z5416 u86 86),Z1606,Z1606⟩,⟨(R u113 Z2540 113),Z6806,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3456,(R (R Z7524 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z158,Z3758,(R Z7725 u44 44),Z158⟩,⟨Z1037,Z4810,Z1037,Z1037⟩,⟨Z1977,Z6108,Z1977,Z1977⟩,⟨(R Z2883 u24 24),(R (R Z7048 u44 44) u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z378 u24 24),Z4028,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u26 Z1299 26),(R Z5033 u76 76),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2155,(R (R Z6370 u24 24) u88 88),Z2155,Z2155⟩,⟨(R u124 (R u116 Z3117 116) 124),(R Z7192 u82 82),(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩⟩,⟨⟨(R u15 Z621 15),Z4212,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1483,Z5239,Z1483,Z1483⟩,⟨Z2348,Z6712,Z2348,Z2348⟩,⟨(R u127 Z3254 127),Z7341,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4504,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5493,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6844,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3510,(R (R Z7548 u24 24) u88 88),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R Z7583 u44 44),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4646,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1822 36),Z5735,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2731 113),(R Z6910 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3830,Z7793,(R u65 Z227 65)⟩,⟨Z1096,(R Z4904 u76 76),Z1096,Z1096⟩,⟨Z2030,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2030,Z2030⟩,⟨(R u113 Z2958 113),(R (R Z7094 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4090 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1366,(R Z5080 u86 86),Z1366,Z1366⟩,⟨Z2181,Z6446,Z2181,Z2181⟩,⟨Z3189,(R Z7218 u82 82),Z3189,Z3189⟩⟩,⟨⟨Z691,(R Z4288 u86 86),Z691,Z691⟩,⟨(R u26 Z1511 26),(R Z5316 u86 86),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u102 Z2394 102),Z6744,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 (R u124 Z3297 124) 127),Z7451,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,Z7643,(R u1 Z39 1)⟩,⟨Z950,(R (R Z4735 u76 76) u86 86),Z950,Z950⟩,⟨Z1913,(R Z5964 u82 82),Z1913,Z1913⟩,⟨(R Z2778 u38 38),(R (R Z6949 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u102 Z277 102),Z3880,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1176 u88 88),(R Z4932 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2083,(R (R Z6214 u44 44) u82 82),Z2083,Z2083⟩,⟨(R u63 Z3030 63),(R Z7123 u44 44),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4127 u86 86),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1396 26),Z5141,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2229,Z6492,Z2229,Z2229⟩,⟨Z3214,(R Z7247 u82 82),Z3214,Z3214⟩⟩,⟨⟨Z714,Z4344,Z714,Z714⟩,⟨(R Z1549 u90 90),(R Z5370 u86 86),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2528 113),Z6791,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3395,(R (R Z7508 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3706,Z7690,(R u65 Z115 65)⟩,⟨(R (R Z992 u24 24) u52 52),(R Z4784 u86 86),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨(R u102 Z1965 102),(R Z6036 u82 82),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u127 Z2840 127),(R Z7017 u44 44),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z3988 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1286 u90 90),(R Z4980 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2133,Z6302,Z2133,Z2133⟩,⟨(R u124 (R u116 Z3105 116) 124),Z7162,(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨Z573,Z4188,Z573,Z573⟩,⟨Z1452,(R Z5195 u86 86),Z1452,Z1452⟩,⟨Z2327,Z6628,Z2327,Z2327⟩,⟨(R u63 Z3233 63),(R (R Z7293 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z736 15),Z4460,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z1630 u24 24),Z5443,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2549 49),Z6819,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3464,(R (R Z7529 u24 24) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z162,Z3762,(R Z7743 u44 44),Z162⟩,⟨Z1064,Z4842,Z1064,Z1064⟩,⟨(R Z2002 u47 47),Z6120,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u116 Z2891 116),Z7057,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z386,Z4040,Z386,Z386⟩,⟨(R u26 Z1303 26),(R Z5039 u76 76),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2163,(R (R Z6386 u24 24) u88 88),Z2163,Z2163⟩,⟨(R u63 Z3127 63),(R Z7198 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4234,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1494,Z5246,Z1494,Z1494⟩,⟨Z2355,(R (R Z6717 u24 24) u88 88),Z2355,Z2355⟩,⟨(R u127 Z3258 127),(R (R Z7400 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4528,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5603,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),Z6870,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3528,(R (R Z7553 u24 24) u88 88),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,Z7596,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4662,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z5744,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R u113 Z2739 113),(R Z6915 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3847,(R Z7823 u44 44),(R u65 Z239 65)⟩,⟨Z1129,(R Z4910 u76 76),Z1129,Z1129⟩,⟨(R u48 Z2038 48),(R Z6188 u82 82),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u26 Z2983 26),Z7100,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4096 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1375,(R Z5085 u86 86),Z1375,Z1375⟩,⟨Z2185,Z6454,Z2185,Z2185⟩,⟨Z3197,(R Z7227 u82 82),Z3197,Z3197⟩⟩,⟨⟨Z695,(R Z4296 u86 86),Z695,Z695⟩,⟨Z1515,(R Z5345 u86 86),Z1515,Z1515⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6751 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,(R (R Z7490 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,Z7651,(R u1 Z43 1)⟩,⟨Z961,(R Z4750 u76 76),Z961,Z961⟩,⟨(R u102 Z1953 102),Z5982,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2790,(R (R Z6957 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u102 Z288 102),Z3895,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1181,(R (R Z4939 u76 76) u86 86),Z1181,Z1181⟩,⟨Z2108,(R Z6228 u82 82),Z2108,Z2108⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7132 u44 44),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4142,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1402,Z5165,Z1402,Z1402⟩,⟨Z2238,(R Z6552 u44 44),Z2238,Z2238⟩,⟨Z3219,(R (R Z7260 u44 44) u82 82),Z3219,Z3219⟩⟩,⟨⟨Z718,Z4360,Z718,Z718⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5396 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2532 113),(R (R Z6796 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3433,(R (R Z7513 u24 24) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R Z7700 u44 44),(R u65 Z126 65)⟩,⟨(R u116 Z1005 116),(R Z4791 u86 86),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u102 Z1969 102),Z6072,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2849 127),(R Z7038 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4000,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1291 26),(R Z4995 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2141,Z6348,Z2141,Z2141⟩,⟨(R u124 Z3109 124),(R Z7173 u82 82),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4192 u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1469,(R Z5201 u86 86),Z1469,Z1469⟩,⟨Z2339,Z6650,Z2339,Z2339⟩,⟨(R u63 Z3241 63),(R (R Z7309 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4472,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1653 u88 88),Z5457,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6827,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3491,(R (R Z7535 u24 24) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3769,Z7755,(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1072 u86 86),Z4853,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2009,Z6140,Z2009,Z2009⟩,⟨Z2912,Z7081,Z2912,Z2912⟩⟩,⟨⟨Z397,(R Z4052 u76 76),Z397,Z397⟩,⟨(R u26 Z1307 26),(R Z5050 u76 76),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2168,(R (R Z6400 u24 24) u88 88),Z2168,Z2168⟩,⟨(R u127 Z3152 127),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4250,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1499,Z5261,Z1499,Z1499⟩,⟨(R u48 Z2364 48),Z6729,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3262 127),(R (R (R Z7406 u24 24) u44 44) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4536,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1756 102),Z5635,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2636 113),Z6880,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3538,(R (R (R Z7560 u24 24) u44 44) u88 88),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3617,Z7617,(R u65 Z29 65)⟩,⟨(R u26 Z881 26),Z4692,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R Z1894 u38 38),Z5831,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2750,Z6934,Z2750,Z2750⟩⟩,⟨⟨Z259,Z3866,(R Z7836 u44 44),Z259⟩,⟨(R Z1151 u24 24),(R Z4920 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u48 (R u36 Z2048 36) 48),(R Z6196 u82 82),(R u48 (R u36 Z2048 36) 48),(R u48 (R u36 Z2048 36) 48)⟩,⟨(R u124 Z2994 124),Z7111,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4110 u76 76),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1387,Z5099,Z1387,Z1387⟩,⟨Z2189,Z6464,Z2189,Z2189⟩,⟨Z3201,(R Z7231 u82 82),Z3201,Z3201⟩⟩,⟨⟨Z703,(R Z4312 u86 86),Z703,Z703⟩,⟨(R u26 Z1519 26),(R Z5352 u86 86),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z6763 u82 82),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3355,(R (R Z7500 u24 24) u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,(R Z7662 u44 44),(R u65 Z63 65)⟩,⟨Z967,Z4765,Z967,Z967⟩,⟨(R u102 Z1957 102),Z6008,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2801 u86 86),(R Z6977 u44 44),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z302 15),(R Z3976 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u26 Z1242 26),(R (R Z4946 u76 76) u86 86),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2115,Z6242,Z2115,Z2115⟩,⟨(R u127 Z3056 127),Z7141,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4160,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1411,Z5172,Z1411,Z1411⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z6582 u44 44),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3223,(R (R Z7273 u44 44) u82 82),Z3223,Z3223⟩⟩,⟨⟨Z722,Z4424,Z722,Z722⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5405 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2536 113),(R (R (R Z6801 u24 24) u44 44) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3451,(R (R Z7520 u24 24) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R Z7713 u44 44),(R u65 Z130 65)⟩,⟨Z1023,(R Z4796 u86 86),Z1023,Z1023⟩,⟨(R u102 Z1973 102),Z6100,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2859,(R Z7042 u82 82),Z2859,Z2859⟩⟩,⟨⟨Z366,Z4008,Z366,Z366⟩,⟨(R u26 Z1295 26),(R Z5007 u76 76),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2145,(R (R Z6358 u24 24) u88 88),Z2145,Z2145⟩,⟨(R u124 Z3113 124),(R (R Z7183 u44 44) u82 82),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R Z591 u44 44),Z4204,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1479,(R Z5207 u86 86),Z1479,Z1479⟩,⟨Z2343,Z6672,Z2343,Z2343⟩,⟨(R u127 Z3250 127),(R (R Z7319 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4490,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1657 u88 88),Z5463,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2575 113),Z6832,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3498,(R (R (R Z7541 u24 24) u44 44) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3813,Z7765,(R (R Z193 u76 76) u100 100)⟩,⟨Z1082,Z4876,Z1082,Z1082⟩,⟨Z2016,Z6164,Z2016,Z2016⟩,⟨(R u113 Z2940 113),(R (R Z7085 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4060 u76 76) u86 86),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1341,Z5065,Z1341,Z1341⟩,⟨Z2172,Z6410,Z2172,Z2172⟩,⟨(R u127 Z3163 127),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4262 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1503,Z5291,Z1503,Z1503⟩,⟨Z2380,(R (R Z6734 u24 24) u88 88),Z2380,Z2380⟩,⟨(R u63 Z3268 63),Z7412,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4552,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u36 Z1773 36),Z5688,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u124 (R u116 Z2688 116) 124),Z6891,(R u124 (R u116 Z2688 116) 124),(R u124 (R u116 Z2688 116) 124)⟩,⟨Z3561,Z7567,Z3561,Z3561⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35028 ok35028)
