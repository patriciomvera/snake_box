import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s33806 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195173) (lf 7748479277853414228004) (lf 155653)) (node (lf 303139) (lf 426008) (lf 134153975529546) (lf 303139)) (node (lf 98530627489893313900199942) (lf 860268902083624972) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778560549) (lf 846751500763267080) (lf 6778560549) (lf 6778560549))) (node (node (lf 109962438189190) (lf 3539287) (lf 6789203553321033809962) (lf 109962438189190)) (node (lf 92919873962120) (lf 9150539916047970631720) (lf 92919873962120) (lf 92919873962120)) (node (lf 12249124504285802479684) (lf 12819136548) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 17181819088) (lf 8117306059743079727116) (lf 17181819088) (lf 17181819088))) (node (node (lf 12013707411) (lf 10940022812) (lf 1062960569982206000) (lf 12013707411)) (node (lf 63225878470707) (lf 7822239238048180518958) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135043605) (lf 990896933328093234) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956283577) (lf 7674755338759085572108) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 33537050976269) (lf 783712100156669968) (lf 12617023548) (lf 33537050976269)) (node (lf 16644513974) (lf 117661569302606) (lf 16644513974) (lf 16644513974)) (node (lf 139103053766813) (lf 14966997074) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056439) (lf 945837291111743508) (lf 2056439) (lf 2056439)))) (node (node (node (lf 7158066364012550996100) (lf 3244337) (lf 9002902910864219226148) (lf 7158066364012550996100)) (node (lf 1026913085091496068) (lf 10469343260) (lf 16375513192) (lf 1026913085091496068)) (node (lf 44535120453701) (lf 909804096918732812) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 7305757404690416893960) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624369291) (lf 3195235) (lf 936842187961401386) (lf 13624369291)) (node (lf 1053937981793255562) (lf 116553870114860) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8781650092566125297806) (lf 1099000915765919782) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16309182643) (lf 8707628891700623392780) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980840614172431630340) (lf 548908) (lf 129749620686896) (lf 83418980840614172431630340)) (node (lf 64325524299827) (lf 9298140893534214635566) (lf 64325524299827) (lf 64325524299827)) (node (lf 12618104422856248573974) (lf 1004413780195098684) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315707) (lf 8707854071681992327180) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914654638229) (lf 109955994976272) (lf 134153036005436) (lf 103914654638229)) (node (lf 138001260109995) (lf 8265069196502723313736) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843423) (lf 16376389748) (lf 1843423) (lf 1843423)) (node (lf 17249050849) (lf 134150351650836) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11074117765) (lf 3195205) (lf 765703199339659302) (lf 11074117765)) (node (lf 127005875364007) (lf 8265096193911231774748) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 105013292957716) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 114358336749576) (lf 15906726091) (lf 15906726091))) (node (node (lf 85771370446980) (lf 3506553) (lf 891813885987192880) (lf 85771370446980)) (node (lf 33538393350157) (lf 14362001452) (lf 33538393350157) (lf 33538393350157)) (node (lf 15101206735) (lf 1099000916034355242) (lf 15101206735) (lf 15101206735)) (node (lf 139104933028053) (lf 97865930522636) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5838921751) (lf 900819991971561526) (lf 1098976173398753330) (lf 5838921751)) (node (lf 31339772796967) (lf 981894675969933364) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439131) (lf 1826884) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067180253) (lf 6936741465019331723284) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 270359) (lf 14227767312) (lf 114356189265988) (lf 270359)) (node (lf 68723570810909) (lf 9150593984532266614870) (lf 68723570810909) (lf 68723570810909)) (node (lf 1153045214564843680) (lf 76974940848136) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3293449) (lf 765702103586127908) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3457357) (lf 8707709970787567370278) (lf 1122313)) (node (lf 57727112241161) (lf 900812289283096616) (lf 57727112241161) (lf 57727112241161)) (node (lf 6241738821) (lf 14966489108) (lf 6241738821) (lf 6241738821)) (node (lf 7449731119) (lf 666609715228344332) (lf 7449731119) (lf 7449731119))) (node (node (lf 26940249612301) (lf 10939170832) (lf 1098981670956531760) (lf 26940249612301)) (node (lf 131403384971431) (lf 1117005965339246636) (lf 131403384971431) (lf 131403384971431)) (node (lf 120410953375891) (lf 120952655151152) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130791) (lf 103363488743436) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946378251) (lf 16644595832) (lf 9002902921859335503928) (lf 1946378251)) (node (lf 9076653869361651925142) (lf 136351656640566) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869853) (lf 1004418179181199434) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513899808129212) (lf 7674647256766074994708) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1269903) (lf 1117015860944044048) (lf 114362497499206) (lf 1269903)) (node (lf 1564855) (lf 860285394489851912) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 738665110243147784) (lf 1990887) (lf 1990887)) (node (lf 3490073) (lf 7305712384087305895972) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 8707709969688055742500) (lf 1204357)) (node (lf 1351843) (lf 13825064984) (lf 13959495760) (lf 1351843)) (node (lf 118211393167559) (lf 860280996711710732) (lf 118211393167559) (lf 118211393167559)) (node (lf 134156258156708) (lf 990866690986606600) (lf 134156258156708) (lf 134156258156708))) (node (node (lf 2885804043) (lf 3473755) (lf 8707691958588081111082) (lf 2885804043)) (node (lf 32438747504683) (lf 95661001654316) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535523139655) (lf 990882084351082532) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679251) (lf 6272640659568023879692) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013756563) (lf 1008895937198424092) (lf 1062963868517138480) (lf 12013756563)) (node (lf 133603213631667) (lf 109962840309806) (lf 133603213631667) (lf 133603213631667)) (node (lf 134705007206611) (lf 1098983324385181746) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905708437688) (lf 8707773006888699510796) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 85837127537679366701088780) (lf 954848888546885648) (lf 1098981670956597308) (lf 85837127537679366701088780)) (node (lf 1531963) (lf 138552290541646) (lf 1531963) (lf 1531963)) (node (lf 139103053717661) (lf 1062964968028889170) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023647) (lf 108861583835156) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 114360215797796) (lf 2483101701)) (node (lf 30239321546759) (lf 95667980976156) (lf 1099008059235991656) (lf 30239321546759)) (node (lf 44535120453641) (lf 9396019212) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273269289) (lf 846751503716155400) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1140957195) (lf 3211625) (lf 134151828045866) (lf 1140957195)) (node (lf 33538393350187) (lf 138546787024940) (lf 33538393350187) (lf 33538393350187)) (node (lf 5436465225) (lf 860290894329774122) (lf 5436465225) (lf 5436465225)) (node (lf 68727329415253) (lf 846753699786522636) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 117108525670533) (lf 119857706909740) (lf 9002839868166017318962) (lf 117108525670533)) (node (lf 33538930286629) (lf 900822184887795764) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568553951430) (lf 105015977771068) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298289549712696230074) (lf 6272631656766815633428) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121508719763613) (lf 123151745122320) (lf 9003074060844199149628) (lf 121508719763613)) (node (lf 9224227824150620029082) (lf 8265123239698251857992) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 134153237332072) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 6789149506826970382372) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 828753594659766310) (lf 4764803079)) (node (lf 8486322021408760414342) (lf 92362466754600) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7181393995) (lf 828743701672427540) (lf 7181393995) (lf 7181393995)) (node (lf 16846250187) (lf 120955406614536) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301739535) (lf 3391869) (lf 990893079265738800) (lf 5301739535)) (node (lf 59927477723173) (lf 16912449580) (lf 59927477723173) (lf 59927477723173)) (node (lf 50033618231379) (lf 103360468844592) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863588) (lf 7305739392490930634764) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14429642887) (lf 13422362691) (lf 103366441533496) (lf 14429642887)) (node (lf 93696104730989123407757334) (lf 981901273039798324) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191345281055680184474) (lf 129755190755396) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719069) (lf 846758097833033748) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 221199) (lf 16643981328) (lf 990907372917112900) (lf 221199)) (node (lf 139100906021021) (lf 12818645087) (lf 139100906021021) (lf 139100906021021)) (node (lf 876647) (lf 6051198663690790535176) (lf 876647) (lf 876647)) (node (lf 3408145) (lf 828752495148138532) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40133852274697) (lf 3457359) (lf 11140923430) (lf 40133852274697)) (node (lf 31338833158153) (lf 109962437656616) (lf 31338833158153) (lf 31338833158153)) (node (lf 6241738765) (lf 1062930883168428052) (lf 6241738765) (lf 6241738765)) (node (lf 1958063) (lf 8707529812508821061644) (lf 1958063) (lf 1958063))) (node (node (lf 82209907356971112272592904) (lf 113260637044752) (lf 557104) (lf 82209907356971112272592904)) (node (lf 1071961176664260750) (lf 1117009263874179116) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929206032956583854226) (lf 134153237332016) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880247) (lf 9002857861673805905932) (lf 16577880247) (lf 16577880247))) (node (node (lf 85232590957988797898440714) (lf 981894680869027912) (lf 114361557975096) (lf 85232590957988797898440714)) (node (lf 31339772813337) (lf 119859250413626) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332555767837) (lf 990902975072010314) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056887) (lf 6936804515414115024916) (lf 1056887) (lf 1056887))) (node (node (lf 1564823) (lf 10469212184) (lf 13288407110) (lf 1564823)) (node (lf 581699) (lf 122604673859592) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 8707601867903835865096) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 9002812838871671652388) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 11006410788) (lf 1204359)) (node (lf 1351717) (lf 16912449560) (lf 1098992666073170000) (lf 1351717)) (node (lf 127008023109831) (lf 860285394758287372) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274535) (lf 97865662087176) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033517067) (lf 3375457) (lf 103365502009386) (lf 5033517067)) (node (lf 58827831894059) (lf 954858784151683116) (lf 58827831894059) (lf 58827831894059)) (node (lf 100949364644900102929432590) (lf 1099000915631702052) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577896691) (lf 765688905688498188) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 11275624488) (lf 1098993765584617520) (lf 1220629)) (node (lf 1089973376418857106) (lf 119858445107246) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134155184283858) (lf 1004413779926663224) (lf 134155184283858) (lf 134155184283858)) (node (lf 8389615707) (lf 8707800028486463782924) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736230924) (lf 92362466721808) (lf 8117477222917199183932) (lf 85837127663781805736230924)) (node (lf 94905178124558541550665754) (lf 138552693194836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232520860) (lf 14967079004) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1827007) (lf 8117504222524730900500) (lf 1827007) (lf 1827007)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 9002947946860493013028) (lf 4630618117)) (node (lf 88859811120685952419553314) (lf 954848888547082268) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259970569) (lf 105012756545548) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751456828358694338600) (lf 945830694041976840) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1946296333) (lf 3482023) (lf 828760191729549360) (lf 1946296333)) (node (lf 24741897609229) (lf 954863182198259756) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412305) (lf 1004413778987139114) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727329169461) (lf 936825693676109836) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 116558232961156) (lf 102265520603188) (lf 9002857882564526833714) (lf 116558232961156)) (node (lf 64325255864357) (lf 14227767348) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798001593970114710) (lf 111063492804676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419804) (lf 6936714443421567451156) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121508719730829) (lf 100059182432272) (lf 108858631045188) (lf 121508719730829)) (node (lf 33539064504365) (lf 9150539936938691559502) (lf 33539064504365) (lf 33539064504365)) (node (lf 106390194929471084095471648) (lf 6051162634893771505672) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3227907) (lf 747687705076613156) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134560903) (lf 3342663) (lf 91266444820518) (lf 10134560903)) (node (lf 31338833174565) (lf 954855485616783400) (lf 31338833174565) (lf 31338833174565)) (node (lf 981897982089117834) (lf 891817739512496148) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8389501035) (lf 1098953083654569992) (lf 8389501035) (lf 8389501035))) (node (node (lf 11745222791) (lf 3539325) (lf 103358656905264) (lf 11745222791)) (node (lf 1433647) (lf 981894675969933356) (lf 1433647) (lf 1433647)) (node (lf 102158438020455122562727954) (lf 108864469516336) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982748884) (lf 828739304229896204) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 31337759285257) (lf 14228676692) (lf 909828284765208632) (lf 31337759285257)) (node (lf 101717107859607) (lf 1008926169741606964) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 1004413780866187334) (lf 1810525) (lf 1810525)) (node (lf 141304224522429) (lf 9932505108) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 778255) (lf 1008916274136809488) (lf 15838576708) (lf 778255)) (node (lf 138551150198940) (lf 666607518017028104) (lf 138551150198940) (lf 138551150198940)) (node (lf 942115) (lf 7748299118475156291592) (lf 942115) (lf 942115)) (node (lf 3178773) (lf 11006246948) (lf 3178773) (lf 3178773)))) (node (node (node (lf 79791760605869319544422404) (lf 3195219) (lf 828755793683021866) (lf 79791760605869319544422404)) (node (lf 57728186064937) (lf 119858042454056) (lf 57728186064937) (lf 57728186064937)) (node (lf 5436383245) (lf 90166329212964) (lf 5436383245) (lf 5436383245)) (node (lf 16040911023) (lf 6567779557548658819084) (lf 16040911023) (lf 16040911023))) (node (node (lf 82209907429036952849055752) (lf 92369915805720) (lf 134148203774000) (lf 82209907429036952849055752)) (node (lf 26941189365777) (lf 1117012562409111596) (lf 26941189365777) (lf 26941189365777)) (node (lf 64327672045651) (lf 105015306387506) (lf 64327672045651) (lf 64327672045651)) (node (lf 9150697582724241866934) (lf 9395798028) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698127515) (lf 2952986640) (lf 120958627840056) (lf 14698127515)) (node (lf 66524279136281) (lf 8043735281518988918842) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389369941) (lf 1098989372571549770) (lf 8389369941) (lf 8389369941)) (node (lf 1007711) (lf 101165002326036) (lf 1007711) (lf 1007711))) (node (node (lf 2214830105) (lf 11274616856) (lf 114362765934666) (lf 2214830105)) (node (lf 1663171) (lf 12818907144) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 765686706665242632) (lf 7315726437) (lf 7315726437)) (node (lf 3522845) (lf 7674674287159932289060) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335435) (lf 3408175) (lf 1098968476817063972) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 7822176177757792567324) (lf 14764802140) (lf 88255274414891845003001860)) (node (lf 8486430125394151096454) (lf 846753702135431180) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 828737105206640648) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624254603) (lf 3490145) (lf 936842186350690346) (lf 13624254603)) (node (lf 102816082649227) (lf 102258474123308) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405666967751) (lf 12819152934) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577880275) (lf 7305676342096147333132) (lf 16577880275) (lf 16577880275))) (node (node (lf 29138736029701) (lf 100066497314860) (lf 16375513136) (lf 29138736029701)) (node (lf 31339638579221) (lf 7822320302841473335342) (lf 31339638579221) (lf 31339638579221)) (node (lf 134155184283796) (lf 105015709335608) (lf 134155184283796) (lf 134155184283796)) (node (lf 16980599019) (lf 9396092940) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914386186381) (lf 95660598984720) (lf 115461338054716) (lf 103914386186381)) (node (lf 138001394393267) (lf 138553498501216) (lf 138001394393267) (lf 138001394393267)) (node (lf 794719) (lf 15839256684) (lf 794719) (lf 794719)) (node (lf 8658067553) (lf 9002956945263654748180) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9463472261) (lf 3277117) (lf 134151425392676) (lf 9463472261)) (node (lf 96218610196615) (lf 136349911810076) (lf 96218610196615) (lf 96218610196615)) (node (lf 13960290502) (lf 1099000914021089292) (lf 13960290502) (lf 13960290502)) (node (lf 7315742763) (lf 1098953083654275080) (lf 7315742763) (lf 7315742763))) (node (node (lf 85771370446980) (lf 3252619) (lf 1062947375842476080) (lf 85771370446980)) (node (lf 59926403964941) (lf 954865381221548076) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750363153) (lf 990896932791222314) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104933028083) (lf 1062926485121531916) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1677910035) (lf 1597492) (lf 9002902918560800620594) (lf 1677910035)) (node (lf 64325524299797) (lf 16643981364) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357961242) (lf 115461539381316) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792886373586534460) (lf 90169885884436) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8117414157133615939724) (lf 1116992771199516688) (lf 990902974870536260) (lf 8117414157133615939724)) (node (lf 68723570860077) (lf 8265105231896812109908) (lf 68723570860077) (lf 68723570860077)) (node (lf 1153045214564942032) (lf 6936606350433440595976) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326211) (lf 6936741473815424745508) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355835527) (lf 3244363) (lf 828753597881057318) (lf 13355835527)) (node (lf 26940786663433) (lf 1134999473395957800) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436432453) (lf 945860935041040404) (lf 5436432453) (lf 5436432453)) (node (lf 16980484325) (lf 666609713886167052) (lf 16980484325) (lf 16980484325))) (node (node (lf 26939175854093) (lf 1597475) (lf 12616958000) (lf 26939175854093)) (node (lf 91277957943850287122169870) (lf 954876376337989676) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 118211795902611) (lf 115455096930352) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147479) (lf 7305757406889440149516) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330428896601853558792) (lf 14631329882) (lf 101162049634360) (lf 10330428896601853558792)) (node (lf 135801968418983) (lf 7822257256844736544822) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555816989) (lf 990900776048754758) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104127525053) (lf 6789203541226405904404) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1319055) (lf 1117005965339246608) (lf 1098999263142838340) (lf 1319055)) (node (lf 516155) (lf 860280996443275272) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 738665108900970504) (lf 1990885) (lf 1990885)) (node (lf 3375385) (lf 1098968476816900132) (lf 3375385) (lf 3375385)))) (node (node (node (lf 92368171745412) (lf 3424597) (lf 11408900138) (lf 92368171745412)) (node (lf 92919941079177) (lf 7600959370658021179432) (lf 92919941079177) (lf 92919941079177)) (node (lf 7315628101) (lf 909832139095752740) (lf 7315628101) (lf 7315628101)) (node (lf 140753462198480) (lf 7305649320498383061004) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 5570207763) (lf 109962102112280) (lf 1098987168514752560) (lf 5570207763)) (node (lf 11215841098488869093392) (lf 837765192095268910) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 64327135158293) (lf 945860937054306354) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872496543863466164280) (lf 1098955282677530636) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14698111115) (lf 196624) (lf 1062950674377801784) (lf 14698111115)) (node (lf 66524279021593) (lf 119860189937736) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103322218715) (lf 14966980688) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105591) (lf 103364025614356) (lf 2105591) (lf 2105591))) (node (node (lf 6509830169) (lf 116553870049304) (lf 945866979402203210) (lf 6509830169)) (node (lf 97926681115941660810297348) (lf 74773770788872) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 765686710423339016) (lf 7315693637) (lf 7315693637)) (node (lf 3473695) (lf 9002839860469435924516) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 103365099356196) (lf 77978150488493595035746308)) (node (lf 319523) (lf 109955995041816) (lf 8707854105766852788298) (lf 319523)) (node (lf 98531217785703672605851654) (lf 860277698176778252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443613413) (lf 74771354484744) (lf 16443613413) (lf 16443613413))) (node (node (lf 109962438189188) (lf 3359067) (lf 6936777505910978658346) (lf 109962438189188)) (node (lf 101166412513416) (lf 9298113868637915480104) (lf 101166412513416) (lf 101166412513416)) (node (lf 12249124504285802479628) (lf 11006631972) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 17181802704) (lf 738667311682322444) (lf 17181802704) (lf 17181802704))) (node (node (lf 14161191059) (lf 13087506460) (lf 13959299120) (lf 14161191059)) (node (lf 92487031301390908245950482) (lf 9150404811357684154414) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544200348022960848916) (lf 105015306682418) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140754200477940) (lf 111060070252556) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 51129237020685) (lf 85765396856848) (lf 990895278289092668) (lf 51129237020685)) (node (lf 136351858475176) (lf 119860592590926) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103322218709) (lf 990907373118521426) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056431) (lf 9932668948) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1089541) (lf 3162419) (lf 7748542328248197529636) (lf 1089541)) (node (lf 125355399856260) (lf 900805692213264412) (lf 134156257230956) (lf 125355399856260)) (node (lf 57729259987013) (lf 945860934504169484) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108016365720617126) (lf 7674692286165279014920) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 13624500363) (lf 3309923) (lf 8707800044979138199594) (lf 13624500363)) (node (lf 1053944578863022218) (lf 117653515960364) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8781650092566125265038) (lf 105014769352746) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224480056519836713138) (lf 9002776796880513089548) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980840616371454885892) (lf 1597484) (lf 134148204068912) (lf 83418980840616371454885892)) (node (lf 29140480991253) (lf 12214255668) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164807) (lf 12819333180) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250203) (lf 9003001976861882023948) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506840682645) (lf 113254932512784) (lf 990895279094595644) (lf 121506840682645)) (node (lf 138001260109979) (lf 9150539933640156676168) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827035) (lf 120959097700444) (lf 1827035) (lf 1827035)) (node (lf 2105593) (lf 9003001981259928535060) (lf 2105593) (lf 2105593)))) (node (node (node (lf 11074183301) (lf 3260741) (lf 6936741474914936373286) (lf 11074183301)) (node (lf 6715398561535624495238) (lf 9298113862040845713436) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6107553867) (lf 81370236190740) (lf 6107553867) (lf 6107553867)) (node (lf 15906726059) (lf 936823496263729160) (lf 15906726059) (lf 15906726059))) (node (node (lf 10470137988) (lf 3187075) (lf 909828284765110320) (lf 10470137988)) (node (lf 59927477755949) (lf 14630469676) (lf 59927477755949) (lf 59927477755949)) (node (lf 15101206729) (lf 105015306240048) (lf 15101206729) (lf 15101206729)) (node (lf 136905641205973) (lf 8117369110137863028748) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12282159251) (lf 12483584058) (lf 846777889579302968) (lf 12282159251)) (node (lf 65424633258023) (lf 1008916274136809524) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139083) (lf 120959097602116) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067180221) (lf 93468420816916) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 270351) (lf 14362001424) (lf 1062963868517138500) (lf 270351)) (node (lf 68723570745373) (lf 9298167937122211463254) (lf 68723570745373) (lf 68723570745373)) (node (lf 843877) (lf 630578721601978376) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 8707628904894762926116) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13745036271623) (lf 3359055) (lf 936839987327434790) (lf 13745036271623)) (node (lf 31339370061861) (lf 954855485616848936) (lf 31339370061861) (lf 31339370061861)) (node (lf 7315480645) (lf 990896931314827284) (lf 7315480645) (lf 7315480645)) (node (lf 1958123) (lf 7748299120674179547148) (lf 1958123) (lf 1958123))) (node (node (lf 44533509398541) (lf 1335312) (lf 108856349327408) (lf 44533509398541)) (node (lf 131403384938639) (lf 1135020364117164076) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929206034056162730178) (lf 12818645040) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130775) (lf 8117414146134136815628) (lf 16712130775) (lf 16712130775))) (node (node (lf 3959660571) (lf 16912769148) (lf 7674755362948341383224) (lf 3959660571)) (node (lf 9076653869361651826838) (lf 138550679928886) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605853) (lf 13557555274) (lf 68725718605853) (lf 68725718605853)) (node (lf 9335178535360133824700) (lf 97866467393556) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1564827) (lf 1135030259721961488) (lf 936857581124190278) (lf 1564827)) (node (lf 1564847) (lf 860288693024784392) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 7674584199774221926408) (lf 1892515) (lf 1892515)) (node (lf 3522841) (lf 7674647265562168016932) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 9002857874867945439268) (lf 1335429)) (node (lf 1368227) (lf 14227767320) (lf 134154378182736) (lf 1368227)) (node (lf 113812943986823) (lf 765688908842614796) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892455) (lf 74773770403848) (lf 1892455) (lf 1892455))) (node (node (lf 5033287691) (lf 3490139) (lf 9002839863767970807850) (lf 5033287691)) (node (lf 32438613270539) (lf 819750793317302316) (lf 32438613270539) (lf 32438613270539)) (node (lf 61028197556295) (lf 1004423674189283364) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679219) (lf 6936723446222775697420) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161240211) (lf 92369915838504) (lf 1098992666072973360) (lf 14161240211)) (node (lf 837769598262853778) (lf 113261375242286) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510330785941) (lf 860290895269298232) (lf 121510330785941) (lf 121510330785941)) (node (lf 140754200477880) (lf 114358605185036) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 85837127663781805736280084) (lf 1008892084880637968) (lf 108864268189756) (lf 85837127663781805736280084)) (node (lf 33539064487979) (lf 119860995244116) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135030266232520916) (lf 1098993770618060882) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2023615) (lf 9002902902068126203924) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 8117504231320823922724) (lf 4630585349)) (node (lf 56628540153895) (lf 837755296490618908) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729259986953) (lf 14966423564) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196222757368004680) (lf 8707709954294892953608) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1946263563) (lf 3309929) (lf 8707854088174666743850) (lf 1946263563)) (node (lf 26941055131661) (lf 12214255660) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223439) (lf 105014769516586) (lf 6510223439) (lf 6510223439)) (node (lf 68727597867093) (lf 76970377740300) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85771907383428) (lf 123156241842220) (lf 7674692309255023198258) (lf 85771907383428)) (node (lf 33538930286613) (lf 954865381221548084) (lf 33538930286613) (lf 33538930286613)) (node (lf 999917328870719638) (lf 1098983325056270396) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072701) (lf 738671705970737172) (lf 2072701) (lf 2072701))) (node (node (lf 103914386137229) (lf 136347495268368) (lf 909835981346619460) (lf 103914386137229)) (node (lf 9224227824150619963546) (lf 9150593976835685220424) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12987084341976450695248) (lf 1099008064269221996) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3187075) (lf 6936723459416915230756) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617368583) (lf 3211591) (lf 846767993437683750) (lf 2617368583)) (node (lf 8486322024707295297670) (lf 819747494782402600) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 860290892853379092) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250155) (lf 9127657480) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301985295) (lf 3416479) (lf 101162049536048) (lf 5301985295)) (node (lf 59926403915789) (lf 927851479636181036) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438020456222141603906) (lf 12818350128) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135043461982863572) (lf 7453313345080875483148) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14429905047) (lf 13423370312) (lf 846777891995222072) (lf 14429905047)) (node (lf 101717107957927) (lf 1008922871206674484) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 129749620613188) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719037) (lf 81368424251412) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 778267) (lf 16912449552) (lf 1098993765584617540) (lf 778267)) (node (lf 12685099164) (lf 134153237332063) (lf 12685099164) (lf 12685099164)) (node (lf 942183) (lf 6567707497755597504520) (lf 942183) (lf 942183)) (node (lf 3440913) (lf 846766893926055972) (lf 3440913) (lf 3440913)))) (node (node (node (lf 40134926016521) (lf 3490127) (lf 134151559610406) (lf 40134926016521)) (node (lf 57728185999397) (lf 113260972589096) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315480589) (lf 1098983322371915796) (lf 7315480589) (lf 7315480589)) (node (lf 16040943823) (lf 9002677717688710758412) (lf 16040943823) (lf 16040943823))) (node (node (lf 82209907429028706310520840) (lf 119857706909712) (lf 120952453627952) (lf 82209907429028706310520840)) (node (lf 1071961176664227982) (lf 1135023662652096556) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929206034056095482002) (lf 134155384815664) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 909804095509397516) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361555) (lf 1135017068199903304) (lf 9002947957855609290808) (lf 10537361555)) (node (lf 66524279136309) (lf 123157785346106) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389402717) (lf 1004423676739420234) (lf 8389402717) (lf 8389402717)) (node (lf 1056879) (lf 828743699860488212) (lf 1056879) (lf 1056879))) (node (node (lf 1826967) (lf 900805692213133336) (lf 9003002008747719229510) (lf 1826967)) (node (lf 614467) (lf 891817738707189768) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 9002749773083725561864) (lf 1990819) (lf 1990819)) (node (lf 3440925) (lf 6936804524210208047140) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335431) (lf 3195179) (lf 990882084149559332) (lf 1335431)) (node (lf 29140078370853) (lf 756690502795198492) (lf 120960372670546) (lf 29140078370853)) (node (lf 118211393151111) (lf 801717705861644300) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449927751) (lf 9002812823478508863496) (lf 7449927751) (lf 7449927751))) (node (node (lf 9597722763) (lf 3408225) (lf 846770195413827626) (lf 9597722763)) (node (lf 90067113590792198824411146) (lf 1008901980485435436) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912858300615) (lf 122606686961702) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846332147) (lf 6789167508031340363788) (lf 16846332147) (lf 16846332147))) (node (node (lf 46730922074131) (lf 927833893154439208) (lf 14764703792) (lf 46730922074131)) (node (lf 8929061901273685835922) (lf 123156980039726) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120960574963860) (lf 12819300408) (lf 120960574963860) (lf 120960574963860)) (node (lf 8389615675) (lf 9002947933666353479692) (lf 8389615675) (lf 8389615675))) (node (node (lf 86322065875085) (lf 11274616848) (lf 8707773033276978577468) (lf 86322065875085)) (node (lf 94905178124558541550600218) (lf 123159932829786) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135028616763703452) (lf 1564776) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445859000902036996286) (lf 9002947938064399990804) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2483200005) (lf 3440955) (lf 120957285662756) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 102265050841116) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874249) (lf 1062954524816015372) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196222757367775272) (lf 9127362568) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 3020038157) (lf 3195253) (lf 846774590507466800) (lf 3020038157)) (node (lf 59926403964965) (lf 1135007169977434156) (lf 59926403964965) (lf 59926403964965)) (node (lf 6510223433) (lf 945860936517435434) (lf 6510223433) (lf 6510223433)) (node (lf 112434528969722038816768052) (lf 9395634188) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 954848892909928580) (lf 426019) (lf 11945934898) (lf 954848892909928580)) (node (lf 64325255864341) (lf 14362001460) (lf 64325255864341) (lf 64325255864341)) (node (lf 1794139) (lf 111057050353732) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419772) (lf 738671707312914452) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6936696433977169445004) (lf 426000) (lf 1098987168514752580) (lf 6936696433977169445004)) (node (lf 33539064504349) (lf 8043744299713359953998) (lf 33539064504349) (lf 33539064504349)) (node (lf 12987084341976450596896) (lf 6272523563778688778248) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3285391) (lf 765702099828031524) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208302727) (lf 3424585) (lf 1098969576328527910) (lf 11208302727)) (node (lf 22542605918217) (lf 963862685005742120) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053955576127045770) (lf 909832138022010900) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8389501029) (lf 9003074032256896827400) (lf 8389501029) (lf 8389501029))) (node (node (lf 13892706439) (lf 3359103) (lf 891816085010481200) (lf 13892706439)) (node (lf 26941189349415) (lf 1008916274136809516) (lf 26941189349415) (lf 26941189349415)) (node (lf 102158438020456222074355730) (lf 108858027065392) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2023543) (lf 8707691942095406694412) (lf 2023543) (lf 2023543))) (node (node (lf 84626873552489231146975240) (lf 14362632278) (lf 936849882932084792) (lf 84626873552489231146975240)) (node (lf 135802102669479) (lf 1135026961187029044) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555817045) (lf 13289119814) (lf 53332555817045) (lf 53332555817045)) (node (lf 139104664527069) (lf 990873288056373268) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 86441664369572614215221262) (lf 1117002666804314128) (lf 16375513156) (lf 86441664369572614215221262)) (node (lf 138551150198940) (lf 1004384089891045384) (lf 138551150198940) (lf 138551150198940)) (node (lf 106994141370981130044981282) (lf 9002677715489687502856) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 990882084149395492) (lf 3277077) (lf 3277077)))) (node (node (node (lf 79791760605869320014209028) (lf 3277139) (lf 846770192460939306) (lf 79791760605869320014209028)) (node (lf 57727649128457) (lf 123156577386536) (lf 57727649128457) (lf 57727649128457)) (node (lf 7315628113) (lf 860290893927120932) (lf 7315628113) (lf 7315628113)) (node (lf 16040714415) (lf 6789140486433576091660) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 10939105304) (lf 936857579513495600) (lf 1204243)) (node (lf 26941189333009) (lf 1117015860944044076) (lf 26941189333009) (lf 26941189333009)) (node (lf 51132995624981) (lf 891817741525762098) (lf 51132995624981) (lf 51132995624981)) (node (lf 2039929) (lf 990868890010025996) (lf 2039929) (lf 2039929))) (node (node (lf 12550627475) (lf 3489857552) (lf 12348883000) (lf 12550627475)) (node (lf 31339638497305) (lf 113263120072776) (lf 31339638497305) (lf 31339638497305)) (node (lf 6241820701) (lf 1099000918181838922) (lf 6241820701) (lf 6241820701)) (node (lf 974959) (lf 9002839851673342902292) (lf 974959) (lf 974959))) (node (node (lf 2214830097) (lf 3490021400) (lf 8117504252211544850506) (lf 2214830097)) (node (lf 1728707) (lf 9127583752) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 6936741458422261956616) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 101166076067876) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597579) (lf 3457327) (lf 7674737337554715590692) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 8043537106642709839900) (lf 129757136912476) (lf 88255274414894044026257412)) (node (lf 8486466154191170060422) (lf 105012756250636) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 8707691939896383438856) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3514795) (lf 93465468239914) (lf 11476787339)) (node (lf 129205167055019) (lf 426028) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912858267791) (lf 11140849702) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880243) (lf 7674611223571009454092) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801155093) (lf 102265520603180) (lf 120953259130928) (lf 46732801155093)) (node (lf 64325255864371) (lf 8265069182209072152622) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 105015977476156) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 129751768203276) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572230797) (lf 3490021392) (lf 120958896275516) (lf 121506572230797)) (node (lf 103916399583387) (lf 138555109113976) (lf 103916399583387) (lf 103916399583387)) (node (lf 778331) (lf 15838576735) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 120956211920916) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 8707854084876131860516) (lf 10000343173)) (node (lf 127005338443943) (lf 138548935098396) (lf 127005338443943) (lf 127005338443943)) (node (lf 114362699792520) (lf 860277698713649172) (lf 114362699792520) (lf 114362699792520)) (node (lf 7181262891) (lf 7674737322161552801800) (lf 7181262891) (lf 7181262891))) (node (node (lf 85771370446980) (lf 3375481) (lf 1098976173398310960) (lf 85771370446980)) (node (lf 33538393350181) (lf 13422362668) (lf 33538393350181) (lf 33538393350181)) (node (lf 12396644407632502259728) (lf 990885382885965866) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 136905641320661) (lf 1098955282677366796) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1677910023) (lf 116553870237748) (lf 9002947954557074407474) (lf 1677910023)) (node (lf 64324987297813) (lf 16912449588) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608357357895706) (lf 122609640030276) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245805) (lf 738671709728833556) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8117414155484147122316) (lf 12482723856) (lf 1062960569982206020) (lf 8117414155484147122316)) (node (lf 68723570860061) (lf 9150593983432754987092) (lf 68723570860061) (lf 68723570860061)) (node (lf 1013431976714698912) (lf 630578719186059272) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3350935) (lf 7305676355290286866468) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3342667) (lf 9002839861568947552294) (lf 11208417415)) (node (lf 57727649128487) (lf 95668786282536) (lf 57727649128487) (lf 57727649128487)) (node (lf 6241787979) (lf 945837291984273428) (lf 6241787979) (lf 6241787979)) (node (lf 138554371817700) (lf 6567707499954620760076) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 26939175854089) (lf 89620666875920) (lf 990895278289027120) (lf 26939175854089)) (node (lf 91277957943850287122137102) (lf 963883575726948396) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 133605361361107) (lf 1564720) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147447) (lf 7453331359479384997900) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330428900450345598984) (lf 15033720928) (lf 1062950674377506872) (lf 10330428900450345598984)) (node (lf 135801968418967) (lf 109963377180726) (lf 135801968418967) (lf 135801968418967)) (node (lf 6241869909) (lf 1004423676470984774) (lf 6241869909) (lf 6241869909)) (node (lf 9445872513900345131228) (lf 6936777493816350752788) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1564833) (lf 1117009263874179088) (lf 129749620686916) (lf 1564833)) (node (lf 516151) (lf 105012487651336) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 6567779555349635563528) (lf 1876163) (lf 1876163)) (node (lf 3408153) (lf 6789203550022498926628) (lf 3408153) (lf 3408153)))) (node (node (node (lf 109960357789828) (lf 3359063) (lf 93465468076074) (lf 109960357789828)) (node (lf 101716168335497) (lf 9150485872852442087464) (lf 101716168335497) (lf 101716168335497)) (node (lf 6241689613) (lf 909817291058266148) (lf 6241689613) (lf 6241689613)) (node (lf 17181819116) (lf 7453223273088327909388) (lf 17181819116) (lf 17181819116))) (node (node (lf 5570453523) (lf 756694358065217564) (lf 936859778536783920) (lf 5570453523)) (node (lf 1466419) (lf 11677368366) (lf 1466419) (lf 1466419)) (node (lf 64327672045637) (lf 12819251250) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710259417144) (lf 7453376395475658784780) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14698373275) (lf 116553869885456) (lf 9003074058645175894072) (lf 14698373275)) (node (lf 136901614297257) (lf 123158724870216) (lf 136901614297257) (lf 136901614297257)) (node (lf 123709890977949) (lf 114356189388880) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105583) (lf 8707709960891962720276) (lf 2105583) (lf 2105583))) (node (node (lf 6509830161) (lf 123151745122328) (lf 120959835799626) (lf 6509830161)) (node (lf 1630279) (lf 1062924286098661384) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 8707628889501600137224) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 846766894463025188) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 1106053) (lf 3260709) (lf 8117414159328276348964) (lf 1106053)) (node (lf 352291) (lf 12214255640) (lf 1062960569982451786) (lf 352291)) (node (lf 98531217821732469624815622) (lf 738667311078342668) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 936823494652854280) (lf 15906676901) (lf 15906676901))) (node (node (lf 1138699) (lf 3391835) (lf 6936804527508742930474) (lf 1138699)) (node (lf 101166412497032) (lf 9298167911833444024360) (lf 101166412497032) (lf 101166412497032)) (node (lf 12249124504285802430476) (lf 14966620196) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1990771) (lf 8707601870102859120652) (lf 1990771) (lf 1990771))) (node (node (lf 12013723795) (lf 900809546141335580) (lf 990906273405468720) (lf 12013723795)) (node (lf 92487031319405306755432466) (lf 102266258800686) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12544308438262509879316) (lf 1062954527366152242) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153058410315284664) (lf 8117477196528920117260) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51131384569877) (lf 10469212176) (lf 103361072889916) (lf 51131384569877)) (node (lf 136351858475176) (lf 123159127523406) (lf 136351858475176) (lf 136351858475176)) (node (lf 123709890928797) (lf 1004423677276291154) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056383) (lf 990873288056537108) (lf 2056383) (lf 2056383)))) (node (node (node (lf 872488965) (lf 3195187) (lf 111061680865316) (lf 872488965)) (node (lf 1368103) (lf 954848888547016732) (lf 1062970465587101788) (lf 1368103)) (node (lf 40136939708425) (lf 945832893937762316) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755017) (lf 103363220307976) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7453250302387237781643) (lf 3342691) (lf 11409358890) (lf 7453250302387237781643)) (node (lf 8633913991695749628042) (lf 119852807651372) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092016033906830) (lf 93464864096298) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 801717702841729036) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840616371656237060) (lf 113260637044780) (lf 6936804531906789441586) (lf 83418980840616371656237060)) (node (lf 64324987412517) (lf 954863182198259764) (lf 64324987412517) (lf 64324987412517)) (node (lf 118211661586583) (lf 12617244732) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250171) (lf 1062926485121990668) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914654638221) (lf 116553870049296) (lf 8707854098070271393852) (lf 103914654638221)) (node (lf 7010609527555859234970) (lf 9298113886230101524552) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827031) (lf 1062970465587028060) (lf 1827031) (lf 1827031)) (node (lf 17249018081) (lf 1098959680724336660) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1105927) (lf 3293509) (lf 8707628905994274553894) (lf 1105927)) (node (lf 8486322024707362447522) (lf 8265105201110486532124) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7181295691) (lf 860285395295158292) (lf 7181295691) (lf 7181295691)) (node (lf 16040943819) (lf 9002947931467330224136) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 3219847) (lf 936849882931986480) (lf 1171471)) (node (lf 59926672416781) (lf 15033172012) (lf 59926672416781) (lf 59926672416781)) (node (lf 123159329751240) (lf 105015708942384) (lf 123159329751240) (lf 123159329751240)) (node (lf 139104664461525) (lf 6936804511016068513804) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14429642899) (lf 13087752250) (lf 7305757431078695960632) (lf 14429642899)) (node (lf 65424633258007) (lf 1135017065582231604) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510733373595) (lf 120952655151172) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067049149) (lf 801722100888240148) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 778273) (lf 14630469648) (lf 1098992666072973380) (lf 778273)) (node (lf 95509714816837451367415836) (lf 105012756471820) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 876645) (lf 8707493781512778776584) (lf 876645) (lf 876645)) (node (lf 3293453) (lf 9002776810074652622884) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13745036271621) (lf 3408207) (lf 91266444984358) (lf 13745036271621)) (node (lf 26940786647049) (lf 100066832859176) (lf 26940786647049) (lf 26940786647049)) (node (lf 5033730061) (lf 105013293416468) (lf 5033730061) (lf 5033730061)) (node (lf 1958119) (lf 81373255860236) (lf 1958119) (lf 1958119))) (node (node (lf 44533509398537) (lf 1597456) (lf 111055641018416) (lf 44533509398537)) (node (lf 855780147877691534) (lf 981901273039798316) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8043744303020015894674) (lf 6980100144) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130743) (lf 846753702739410956) (lf 16712130743) (lf 16712130743))) (node (node (lf 6107144219) (lf 16913031292) (lf 111063023042616) (lf 6107144219)) (node (lf 9076653868811560468630) (lf 109963645616186) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321749) (lf 13556768842) (lf 6510321749) (lf 6510321749)) (node (lf 9445872510601273245884) (lf 801722104512135188) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1826971) (lf 756690501989793816) (lf 9002947965552190685254) (lf 1826971)) (node (lf 1597507) (lf 860290892048072712) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 90169080578056) (lf 1990891) (lf 1990891)) (node (lf 3244315) (lf 97867541135396) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 909817289648930852) (lf 1597573)) (node (lf 1400995) (lf 15033171992) (lf 9003002014245277368400) (lf 1400995)) (node (lf 127008023060679) (lf 105012756086796) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986815079) (lf 1098953083654111240) (lf 7986815079) (lf 7986815079))) (node (node (lf 2885902347) (lf 3539291) (lf 846770192997908522) (lf 2885902347)) (node (lf 58827831877675) (lf 837765192095219756) (lf 58827831877675) (lf 58827831877675)) (node (lf 100948774286038799349235726) (lf 105014367158308) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8255332403) (lf 91268860657676) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161436819) (lf 92369915904040) (lf 14093533232) (lf 14161436819)) (node (lf 1089973376620322978) (lf 116559910174766) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134704470319253) (lf 105015709040696) (lf 134704470319253) (lf 134704470319253)) (node (lf 140754200461496) (lf 8117504218126684389388) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 85837127663781805736280076) (lf 1116978477548142608) (lf 891816087292264508) (lf 85837127663781805736280076)) (node (lf 32439015923739) (lf 123159530176596) (lf 32439015923739) (lf 32439015923739)) (node (lf 1008927827197329564) (lf 14765514844) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1958111) (lf 111060607123476) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1409392645) (lf 3522871) (lf 936838889426518052) (lf 1409392645)) (node (lf 30239724199943) (lf 10469408796) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729796874309) (lf 990896930777956364) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196222757368004648) (lf 891787497708224520) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1140957189) (lf 3342697) (lf 1062942977796407338) (lf 1140957189)) (node (lf 59926672416811) (lf 900819985864507436) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436465169) (lf 122606955561002) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867061) (lf 891789696731316236) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 954848892909928580) (lf 11678277678) (lf 103366038880306) (lf 954848892909928580)) (node (lf 64325524332597) (lf 13422362676) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108007568553951382) (lf 108864469516356) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926889558125) (lf 6567779561946705330196) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121506572181645) (lf 138546786959376) (lf 936857579513495620) (lf 121506572181645)) (node (lf 9224227823600260169882) (lf 9298276015816687157320) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944728738600452128) (lf 1099008066416705644) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3195139) (lf 747687702660694052) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4765048839) (lf 3227975) (lf 891803990382477350) (lf 4765048839)) (node (lf 1384489) (lf 11274649640) (lf 1384489) (lf 1384489)) (node (lf 120410416439435) (lf 105013293121556) (lf 120410416439435) (lf 120410416439435)) (node (lf 15772246187) (lf 129751499767816) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222795) (lf 3441021) (lf 1062950674377408560) (lf 11745222795)) (node (lf 59927477723149) (lf 954873077803057196) (lf 59927477723149) (lf 59927477723149)) (node (lf 102157552558725185994768402) (lf 6375899184) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1117027414004498644) (lf 7674674273965792755724) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 963870385950048390) (lf 13825761358) (lf 8707709980683172020280) (lf 963870385950048390)) (node (lf 101717107957911) (lf 1135023662652096564) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029609626) (lf 134153237332036) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224653533) (lf 909808493555744788) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 188431) (lf 927851479636181008) (lf 14764703812) (lf 188431)) (node (lf 16912982202) (lf 860264503768612872) (lf 16912982202) (lf 16912982202)) (node (lf 942187) (lf 6789068426640514777096) (lf 942187) (lf 942187)) (node (lf 3457297) (lf 90164517273636) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40134926082057) (lf 3211601) (lf 1062940778773151782) (lf 40134926082057)) (node (lf 57727112224777) (lf 116559507521576) (lf 57727112224777) (lf 57727112224777)) (node (lf 6241787973) (lf 860280998322323492) (lf 6241787973) (lf 6241787973)) (node (lf 16040943791) (lf 6272631652368769122316) (lf 16040943791) (lf 16040943791))) (node (node (lf 82209907429036952849072140) (lf 123156241842192) (lf 6979878960) (lf 82209907429036952849072140)) (node (lf 8781505959233624260750) (lf 1008923970718318636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1744981) (lf 860288695843356722) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 936825693676273676) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361547) (lf 1008919577168183374) (lf 115461069619256) (lf 10537361547)) (node (lf 31339772715033) (lf 138550948364346) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321693) (lf 1062960575552520266) (lf 6510321693) (lf 6510321693)) (node (lf 1007735) (lf 7674674278363839266836) (lf 1007735) (lf 1007735))) (node (node (lf 1826959) (lf 92361929850904) (lf 1062958370959196230) (lf 1826959)) (node (lf 680003) (lf 909832137216704520) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 91268592222216) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473693) (lf 828752495953510436) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597575) (lf 3391789) (lf 90166933356580) (lf 1597575)) (node (lf 88255274414894044227608610) (lf 6715371533333206204444) (lf 134154512400466) (lf 88255274414894044227608610)) (node (lf 8486466157489772093634) (lf 860288693293219852) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7986798631) (lf 6936804508817045258248) (lf 7986798631) (lf 7986798631))) (node (node (lf 10403029131) (lf 3440993) (lf 8707709972986590625834) (lf 10403029131)) (node (lf 90068884478223274941366282) (lf 1135002771930857516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131405666967755) (lf 122606687125542) (lf 131405666967755) (lf 131405666967755)) (node (lf 16443662547) (lf 6936741460621285212172) (lf 16443662547) (lf 16443662547))) (node (node (lf 29139004497941) (lf 1116985077504344104) (lf 852016) (lf 29139004497941)) (node (lf 33538930286643) (lf 136351119769646) (lf 33538930286643) (lf 33538930286643)) (node (lf 134154714497172) (lf 12348809272) (lf 134154714497172) (lf 134154714497172)) (node (lf 8255135803) (lf 9002956940865608237068) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914386186389) (lf 900812289282998288) (lf 936852083566051388) (lf 103914386186389)) (node (lf 103916399648939) (lf 138553095848026) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135030266232471708) (lf 852063) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2105473) (lf 115458653700116) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 11006705700) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 109961632350236) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12101424440460528091144) (lf 1062926485121916940) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 13282196222757233557544) (lf 74773770567688) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 3020136461) (lf 3277173) (lf 97861098684464) (lf 3020136461)) (node (lf 33538124898317) (lf 12482723884) (lf 33538124898317) (lf 33538124898317)) (node (lf 5436416017) (lf 12819185706) (lf 5436416017) (lf 5436416017)) (node (lf 112434676543674628493180980) (lf 990868890009862156) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 116558702747780) (lf 1335348) (lf 990889780730953778) (lf 116558702747780)) (node (lf 33538661720085) (lf 14630469684) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133398278219) (lf 122609103093828) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658288700) (lf 7305649324896429572116) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117288054694580748428) (lf 109955995041808) (lf 936859778536783940) (lf 8117288054694580748428)) (node (lf 68723570860085) (lf 8265105228598277226574) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345474257) (lf 630578717843881992) (lf 141302345474257) (lf 141302345474257)) (node (lf 3293443) (lf 6567806592340562624548) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3162443) (lf 6789203551122010554406) (lf 13355786375)) (node (lf 57727112241189) (lf 1008898681950535720) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053962173196812426) (lf 909808494965243924) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8389500973) (lf 6051198665889813790732) (lf 8389500973) (lf 8389500973))) (node (node (lf 13892968591) (lf 3383707) (lf 909830483788398640) (lf 13892968591)) (node (lf 61026184060971) (lf 1117002666804314156) (lf 61026184060971) (lf 61026184060971)) (node (lf 120410953392339) (lf 111057050353712) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147507) (lf 9002839847275296391180) (lf 8121147507) (lf 8121147507))) (node (node (lf 10330320810210796666888) (lf 14362894422) (lf 945857082321043512) (lf 10330320810210796666888)) (node (lf 135802102669463) (lf 1135030259721961524) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321755) (lf 13288333382) (lf 6510321755) (lf 6510321755)) (node (lf 139104664527037) (lf 1062930883168043028) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1319067) (lf 963883575726948368) (lf 120953259130948) (lf 1319067)) (node (lf 16912982172) (lf 860277697908342792) (lf 16912982172) (lf 16912982172)) (node (lf 1892581) (lf 6125057697579801018376) (lf 1892581) (lf 1892581)) (node (lf 3293461) (lf 90166933192740) (lf 3293461) (lf 3293461)))) (node (node (node (lf 110512261111943) (lf 3293523) (lf 93463052156970) (lf 110512261111943)) (node (lf 57728185999369) (lf 136350717116456) (lf 57728185999369) (lf 57728185999369)) (node (lf 6241787917) (lf 105014366863396) (lf 6241787917) (lf 6241787917)) (node (lf 16040960209) (lf 6936714439023520940044) (lf 16040960209) (lf 16040960209))) (node (node (lf 1812111379) (lf 1335320) (lf 13288128560) (lf 1812111379)) (node (lf 26941055115281) (lf 1135030259721961516) (lf 26941055115281) (lf 26941055115281)) (node (lf 64327135158341) (lf 909832140035276850) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306077753) (lf 76972793823244) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698111123) (lf 100059182202896) (lf 129754720993336) (lf 14698111123)) (node (lf 66524279119913) (lf 116561655005256) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389369885) (lf 13960208464) (lf 8389369885) (lf 8389369885)) (node (lf 115457138689183988937637950) (lf 846758098370002964) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6509830173) (lf 360472) (lf 8707800062571324244042) (lf 6509830173)) (node (lf 5704851525) (lf 14966390792) (lf 5704851525) (lf 5704851525)) (node (lf 7047258181) (lf 765686708007419912) (lf 7047258181) (lf 7047258181)) (node (lf 3408159) (lf 828752498369429540) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335443) (lf 3506479) (lf 108862657576996) (lf 1335443)) (node (lf 92370051022980) (lf 9150341751067296202780) (lf 134155183489116) (lf 92370051022980)) (node (lf 8486466157489704943750) (lf 891817738975625228) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 9002839845076273135624) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624270987) (lf 3539297) (lf 1062942977796112426) (lf 13624270987)) (node (lf 837765199679471754) (lf 109955995041836) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 113813078204559) (lf 14966636582) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315731) (lf 93467883945996) (lf 16846315731) (lf 16846315731))) (node (node (lf 46732801187861) (lf 360483) (lf 1062970465587003440) (lf 46732801187861)) (node (lf 33538661834789) (lf 8043735274921919152174) (lf 33538661834789) (lf 33538661834789)) (node (lf 12617996332616565440534) (lf 122608163520572) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980598971) (lf 134149814779916) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719730843) (lf 102258474057744) (lf 12617318460) (lf 121508719730843)) (node (lf 138001394393259) (lf 7822347338732888768584) (lf 138001394393259) (lf 138001394393259)) (node (lf 778327) (lf 16376127604) (lf 778327) (lf 778327)) (node (lf 17249050873) (lf 9932963860) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 1062939679261524004) (lf 11074084997)) (node (lf 100616656707719) (lf 9150485866255372320796) (lf 100616656707719) (lf 100616656707719)) (node (lf 13490503816) (lf 738671709124853780) (lf 13490503816) (lf 13490503816)) (node (lf 16040960235) (lf 108860778528776) (lf 16040960235) (lf 16040960235))) (node (node (lf 9463480452) (lf 3424633) (lf 846777889042399280) (lf 9463480452)) (node (lf 26941055082509) (lf 13825065004) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573321) (lf 105014769811498) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104664576213) (lf 6936777489418304241676) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3691192343) (lf 12215148598) (lf 120958225186866) (lf 3691192343)) (node (lf 93091568025198314593222676) (lf 954873077803057204) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510733439179) (lf 1564740) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245789) (lf 9002749779680795328532) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8117414157133615890572) (lf 13422362640) (lf 13959299140) (lf 8117414157133615890572)) (node (lf 33538661785629) (lf 9298167936022699835476) (lf 33538661785629) (lf 33538661785629)) (node (lf 1153045214564941984) (lf 7305541231908302716936) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178761) (lf 7674611236765148987428) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355901063) (lf 3375437) (lf 846767993974652966) (lf 13355901063)) (node (lf 31338833174537) (lf 819747494782468136) (lf 31338833174537) (lf 31338833174537)) (node (lf 7315529803) (lf 12819005460) (lf 7315529803) (lf 7315529803)) (node (lf 1957999) (lf 6789068428839538032652) (lf 1957999) (lf 1957999))) (node (node (lf 26939175837705) (lf 92369915805712) (lf 103361072824368) (lf 26939175837705)) (node (lf 91277957943849737030778894) (lf 981897974504865836) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 120410819158163) (lf 778288) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986667575) (lf 7674692288364302270476) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330428900450345582600) (lf 15033983072) (lf 1098979471933341752) (lf 10330428900450345582600)) (node (lf 7010591510958326464662) (lf 116560447045686) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398294557) (lf 108864469794886) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345131196) (lf 801722102096216084) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1826977) (lf 1008926169741606928) (lf 134148204068932) (lf 1826977)) (node (lf 516143) (lf 74773166424072) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 6789140484234552836104) (lf 1876131) (lf 1876131)) (node (lf 3424537) (lf 6936777502612443775012) (lf 3424537) (lf 3424537)))) (node (node (node (lf 900812293645844612) (lf 3408215) (lf 1062942977795948586) (lf 900812293645844612)) (node (lf 101716168319113) (lf 9298059825442386935848) (lf 101716168319113) (lf 101716168319113)) (node (lf 7315431437) (lf 1004413778584485924) (lf 7315431437) (lf 7315431437)) (node (lf 15973843152) (lf 7674584201973245181964) (lf 15973843152) (lf 15973843152))) (node (node (lf 10134659219) (lf 89620667007004) (lf 13556596784) (lf 10134659219)) (node (lf 32439284441139) (lf 954858784151732270) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995510293) (lf 11946156082) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710125199416) (lf 108861046964236) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1286173) (lf 136347495104528) (lf 909830483788464188) (lf 1286173)) (node (lf 12416630952) (lf 136352864600136) (lf 12416630952) (lf 12416630952)) (node (lf 139103053766869) (lf 14094426194) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105567) (lf 9002857866071852417044) (lf 2105567) (lf 2105567))) (node (node (lf 15100813469) (lf 138546786959384) (lf 13556842570) (lf 15100813469)) (node (lf 47834058006599) (lf 1098983321566609416) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564549) (lf 801715503818473480) (lf 7852564549) (lf 7852564549)) (node (lf 3522847) (lf 7305757420083579682852) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 1138821) (lf 3309861) (lf 846766896878944292) (lf 1138821)) (node (lf 417827) (lf 13422362648) (lf 120960238452816) (lf 417827)) (node (lf 98531217821735768159698950) (lf 1004392886252634124) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443547813) (lf 9127198728) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885787659) (lf 3440987) (lf 101166478721066) (lf 2885787659)) (node (lf 1400875) (lf 9298275998224501112872) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 990896932388569124) (lf 1695823) (lf 1695823)) (node (lf 8255348851) (lf 9002749775282748817420) (lf 8255348851) (lf 8255348851))) (node (node (lf 14161207443) (lf 927831143905607708) (lf 114356189265968) (lf 14161207443)) (node (lf 102816619585683) (lf 7822257252446690033710) (lf 102816619585683) (lf 102816619585683)) (node (lf 12544308438262509764628) (lf 1062972119552196658) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1153058410315284664) (lf 909804097522712588) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85835946946058649289785356) (lf 900805692213133328) (lf 1062952873400762428) (lf 85835946946058649289785356)) (node (lf 16644513960) (lf 136353267253326) (lf 16644513960) (lf 16644513960)) (node (lf 139103322218653) (lf 115461539561554) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023663) (lf 1098959680724041748) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409359877) (lf 3424565) (lf 8117477209723059650596) (lf 1409359877)) (node (lf 30239724216359) (lf 1008892084880769052) (lf 1098999263142936668) (lf 30239724216359)) (node (lf 57729796874311) (lf 12818939916) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500754985) (lf 8117414143935113560072) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1155085) (lf 3178857) (lf 129753781469226) (lf 1155085)) (node (lf 26941055131685) (lf 123151745187884) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 860285396771553322) (lf 1712209) (lf 1712209)) (node (lf 68727597867123) (lf 828739301008605196) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 117108525670547) (lf 117658683621420) (lf 101167015591986) (lf 117108525670547)) (node (lf 64324987412501) (lf 12482723892) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 14966816828) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846119099) (lf 9003074034455920082956) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506840682637) (lf 119852807585808) (lf 1062952873401057340) (lf 121506840682637)) (node (lf 9224227824150620029098) (lf 8265105225299742343240) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827023) (lf 129755190755432) (lf 1827023) (lf 1827023)) (node (lf 2105569) (lf 747687701318516772) (lf 2105569) (lf 2105569)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 801731996492890150) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 9298167905236374257692) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302214667) (lf 828743699524943892) (lf 5302214667) (lf 5302214667)) (node (lf 16040943787) (lf 9002956938666584981512) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154255887) (lf 3375485) (lf 12348489776) (lf 3154255887)) (node (lf 33538124849165) (lf 16643981356) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728595) (lf 105015977410608) (lf 1728595) (lf 1728595)) (node (lf 9298276040563618513108) (lf 828739301813977100) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12282159239) (lf 13422362659) (lf 7674692312553558081592) (lf 12282159239)) (node (lf 93696104730989123407855638) (lf 981897974504865844) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 12818645060) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719085) (lf 828743699055116308) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 221207) (lf 15033171984) (lf 14093533252) (lf 221207)) (node (lf 11658900734476825231388) (lf 1826879) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 942181) (lf 9002641686692668473352) (lf 942181) (lf 942181)) (node (lf 3375377) (lf 801730896981262372) (lf 3375377) (lf 3375377)))) (node (node (node (lf 22541666230281) (lf 3440975) (lf 114360350015526) (lf 22541666230281)) (node (lf 57727649128485) (lf 102265856147496) (lf 57727649128485) (lf 57727649128485)) (node (lf 7315628107) (lf 1062954525352886292) (lf 7315628107) (lf 7315628107)) (node (lf 1958095) (lf 8117234002149041668108) (lf 1958095) (lf 1958095))) (node (node (lf 82208726765350394861289480) (lf 109962102112272) (lf 114354578554928) (lf 82208726765350394861289480)) (node (lf 1071961176664260774) (lf 1008922871206674476) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929188018558074372242) (lf 129755190755376) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880279) (lf 8707709956493916209164) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107389979) (lf 954873083104755784) (lf 8707773031077955321912) (lf 6107389979)) (node (lf 1515577) (lf 116560715481146) (lf 1515577) (lf 1515577)) (node (lf 68725987057749) (lf 14966931530) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056891) (lf 9002812830075578630164) (lf 1056891) (lf 1056891))) (node (node (lf 1237135) (lf 85764859985944) (lf 120959567364166) (lf 1237135)) (node (lf 565315) (lf 105012487815176) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 738665112659066888) (lf 1925283) (lf 1925283)) (node (lf 3375389) (lf 801730900605157412) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 936838887815807012) (lf 1138823)) (node (lf 1466531) (lf 16643981336) (lf 1062963868517335120) (lf 1466531)) (node (lf 118210990497927) (lf 76972189679628) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 801715505026449416) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033385995) (lf 3318163) (lf 7305757423382114566186) (lf 5033385995)) (node (lf 32438747488267) (lf 11677319212) (lf 32438747488267) (lf 32438747488267)) (node (lf 100949364644900102929465358) (lf 1098983323445657636) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7718199347) (lf 8707610877302113878028) (lf 7718199347) (lf 7718199347))) (node (node (lf 7748434236364146507923) (lf 837761900606865448) (lf 990907372917112880) (lf 7748434236364146507923)) (node (lf 1089971177395601554) (lf 117659421818926) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134705007206549) (lf 891817741928415288) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056315) (lf 936825695286984716) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663780156267462668) (lf 92361929850896) (lf 111063291478076) (lf 85837127663780156267462668)) (node (lf 67623924949035) (lf 136353669906516) (lf 67623924949035) (lf 67623924949035)) (node (lf 9298167940976811344028) (lf 14764728412) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1958079) (lf 114359142055956) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 8707800041680603316260) (lf 2483134469)) (node (lf 56628540203047) (lf 900805692213329948) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120437257) (lf 990868890211549196) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282128667113555558440) (lf 936823494653018120) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 24740957921293) (lf 3285391) (lf 9003074050948594499626) (lf 24740957921293)) (node (lf 33538124898341) (lf 927841584031383596) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535523123217) (lf 891817740988891178) (lf 44535523123217) (lf 44535523123217)) (node (lf 66528305913909) (lf 909804095509233676) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 116558702747794) (lf 13087653934) (lf 8117414167024857743410) (lf 116558702747794)) (node (lf 31339638464533) (lf 13825065012) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553853078) (lf 122608834625604) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68726792364093) (lf 6789140490831622602772) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121508719730837) (lf 11677319184) (lf 13288128580) (lf 121508719730837)) (node (lf 1548349) (lf 7896161339924160348238) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450695200) (lf 5460866824533992112136) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3219847) (lf 91270471270436) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597689991) (lf 3293511) (lf 11140464678) (lf 9597689991)) (node (lf 26940786663461) (lf 900812289283031080) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053962173398212802) (lf 122605479165972) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1941613) (lf 134149546344456) (lf 1941613) (lf 1941613))) (node (node (lf 13892706443) (lf 3506557) (lf 1098979471933243440) (lf 13892706443)) (node (lf 90673421238059478307602444) (lf 963880277192015916) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 102158438002440724053245970) (lf 14965833776) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135041812513980628) (lf 101164465455116) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 13745439023113) (lf 13826023502) (lf 9002857885863061717048) (lf 13745439023113)) (node (lf 135802102669491) (lf 1008923970718318644) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 134155384815684) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224653501) (lf 936830091722620948) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 778263) (lf 954873077803057168) (lf 852036) (lf 778263)) (node (lf 138551150198940) (lf 860268901815189512) (lf 138551150198940) (lf 138551150198940)) (node (lf 942147) (lf 666607516205088776) (lf 942147) (lf 942147)) (node (lf 3490065) (lf 936838887815643172) (lf 3490065) (lf 3490065)))) (node (node (node (lf 79791760605864921497911300) (lf 3162451) (lf 801734195516145706) (lf 79791760605864921497911300)) (node (lf 31339370061833) (lf 117659019165736) (lf 31339370061833) (lf 31339370061833)) (node (lf 7315529797) (lf 105014366699556) (lf 7315529797) (lf 7315529797)) (node (lf 16040911055) (lf 738667307924226060) (lf 16040911055) (lf 16040911055))) (node (node (lf 82209907429036952849072136) (lf 138549404860432) (lf 129749620391984) (lf 82209907429036952849072136)) (node (lf 26941189365801) (lf 1008926169741606956) (lf 26941189365801) (lf 26941189365801)) (node (lf 51132995625029) (lf 860290894866645042) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577650871) (lf 945832893065232396) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550643867) (lf 85763786211344) (lf 9002956965054864048184) (lf 12550643867)) (node (lf 66524279136297) (lf 7822320309438543102010) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057693) (lf 1062960569982378058) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007727) (lf 7748461254658811691028) (lf 1007727) (lf 1007727))) (node (node (lf 8191210140627507527822) (lf 92362466721816) (lf 1098987168515031110) (lf 8191210140627507527822)) (node (lf 1630403) (lf 936823495659749384) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 747672311913824264) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 7305739405685070168100) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204363) (lf 3359023) (lf 1062939679261229092) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 92369446043676) (lf 9003002015344788996178) (lf 88255274378863047984037892)) (node (lf 7896134315035445444742) (lf 860290892316508172) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6912794663) (lf 101164197019656) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 3473761) (lf 9002857878166480322602) (lf 11476770955)) (node (lf 90068884532266470469812234) (lf 100059182432300) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912858300559) (lf 1004413778718703654) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443662515) (lf 765688907030675468) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190542357) (lf 10939170860) (lf 15838576688) (lf 46731190542357)) (node (lf 31339638579237) (lf 138550143057966) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653364884) (lf 14966784056) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980599027) (lf 120955675049996) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506572230805) (lf 927833887449874448) (lf 9002947960054632546364) (lf 121506572230805)) (node (lf 103916399648923) (lf 136354475212896) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826911) (lf 1826920) (lf 1826911) (lf 1826911)) (node (lf 8658067577) (lf 8117513229723985657876) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 129753378816036) (lf 4630814725)) (node (lf 100617059377319) (lf 116558702215196) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455614601) (lf 1098983321835044876) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925227) (lf 1062924286098440200) (lf 1925227) (lf 1925227))) (node (node (lf 80999653353768227677749252) (lf 3309941) (lf 11945787440) (lf 80999653353768227677749252)) (node (lf 59927477723179) (lf 900822184887795756) (lf 59927477723179) (lf 59927477723179)) (node (lf 6510223377) (lf 11409285162) (lf 6510223377) (lf 6510223377)) (node (lf 112434676557187076642734132) (lf 76972793659404) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1237015) (lf 548916) (lf 1098976173398458418) (lf 1237015)) (node (lf 64325524299813) (lf 15033172020) (lf 64325524299813) (lf 64325524299813)) (node (lf 104576584825608357357961290) (lf 114355585286212) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672121417788) (lf 7674584206371291693076) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117414157133615939732) (lf 116553870114832) (lf 13556596804) (lf 8117414157133615939732)) (node (lf 33539064438813) (lf 9150593980134220103758) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890896033) (lf 6789032397843495747592) (lf 123709890896033) (lf 123709890896033)) (node (lf 3318163) (lf 6789167521225479897124) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3195211) (lf 101166210285606) (lf 11208351879)) (node (lf 31339370061863) (lf 1116985074618040360) (lf 31339370061863) (lf 31339370061863)) (node (lf 8634058124478159274122) (lf 936853735786283028) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980484331) (lf 6272559594774731063308) (lf 16980484331) (lf 16980484331))) (node (node (lf 927837190347636870) (lf 3473791) (lf 936852081955274800) (lf 927837190347636870)) (node (lf 91276186993368266130636814) (lf 1135017065582231596) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 133605092925651) (lf 122609103093808) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147495) (lf 846753700323491852) (lf 8121147495) (lf 8121147495))) (node (node (lf 10330428900450345598996) (lf 14631067738) (lf 12348588088) (lf 10330428900450345598996)) (node (lf 100617327796375) (lf 102266795671606) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057755) (lf 14966898758) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664395965) (lf 1098959680723877908) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1319063) (lf 1008919572671741968) (lf 1062970465587003460) (lf 1319063)) (node (lf 1564735) (lf 738665112055087112) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 6272631650169745866760) (lf 1925349) (lf 1925349)) (node (lf 3326229) (lf 1062939679261065252) (lf 3326229) (lf 3326229)))) (node (node (node (lf 110512261111941) (lf 3391829) (lf 936842186350526506) (lf 110512261111941)) (node (lf 101716168335525) (lf 138549740404776) (lf 101716168335525) (lf 101716168335525)) (node (lf 7315529741) (lf 122606552907812) (lf 7315529741) (lf 7315529741)) (node (lf 17248919761) (lf 738667309266403340) (lf 17248919761) (lf 17248919761))) (node (node (lf 3422724115) (lf 1597464) (lf 108858631045168) (lf 3422724115)) (node (lf 1369121227842879528) (lf 1135043453861691436) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 46734814781461) (lf 1004413779524010034) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259515448) (lf 1062926485121695756) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12550627467) (lf 102258473893904) (lf 134152767569976) (lf 12550627467)) (node (lf 66524279119897) (lf 117661166649416) (lf 66524279119897) (lf 66524279119897)) (node (lf 123709890978005) (lf 13959422032) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105595) (lf 7674692292762348781588) (lf 2105595) (lf 2105595))) (node (node (lf 2214797329) (lf 109955994976280) (lf 9002947967751213940810) (lf 2214797329)) (node (lf 6778691653) (lf 105012488110088) (lf 6778691653) (lf 6778691653)) (node (lf 7047258149) (lf 7674611221371986198536) (lf 7047258149) (lf 7047258149)) (node (lf 3440927) (lf 8707691955289546227748) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597587) (lf 3211569) (lf 8707755005684329529380) (lf 1597587)) (node (lf 125355601207458) (lf 85765396987932) (lf 15838576744) (lf 125355601207458)) (node (lf 1646665) (lf 909832137485139980) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 846751501300236296) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476885643) (lf 3162467) (lf 7674737340853250474026) (lf 11476885643)) (node (lf 1053944579064422562) (lf 113254932578348) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8781650092566125297862) (lf 1004423674323501094) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846315699) (lf 765688909446594572) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980840616371656237074) (lf 1335340) (lf 1098999263142838320) (lf 83418980840616371656237074)) (node (lf 33538661834773) (lf 8265123225404600696878) (lf 33538661834773) (lf 33538661834773)) (node (lf 12618104422856248672278) (lf 891817742196850748) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846315739) (lf 990868890815528972) (lf 16846315739) (lf 16846315739))) (node (node (lf 88521223348365) (lf 360464) (lf 129754989428796) (lf 88521223348365)) (node (lf 102816351084699) (lf 7896134315027861192776) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 16375513183) (lf 778319) (lf 778319)) (node (lf 2105597) (lf 129752305074196) (lf 2105597) (lf 2105597)))) (node (node (node (lf 10000375941) (lf 3178821) (lf 1098968476817358884) (lf 10000375941)) (node (lf 127005875314855) (lf 7896134290838605381660) (lf 127005875314855) (lf 127005875314855)) (node (lf 13960290440) (lf 860280997248581652) (lf 13960290440) (lf 13960290440)) (node (lf 16846266603) (lf 891787499989942280) (lf 16846266603) (lf 16846266603))) (node (node (lf 10470137994) (lf 3449251) (lf 101159633616944) (lf 10470137994)) (node (lf 59926672416805) (lf 14227767340) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027448521) (lf 1098983323848310826) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028069) (lf 801717704049704972) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5838675991) (lf 13087719478) (lf 134152364916786) (lf 5838675991)) (node (lf 1499191) (lf 963880277192015924) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 778308) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245757) (lf 765693303735009300) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270363) (lf 13825064976) (lf 990906273405468740) (lf 270363)) (node (lf 68723570810925) (lf 8265123247394833252438) (lf 68723570810925) (lf 68723570810925)) (node (lf 9445746397716005126304) (lf 7674476113383164837896) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3211529) (lf 93469494558756) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3391821) (lf 103365233573926) (lf 13356032135)) (node (lf 57728185999399) (lf 11274715176) (lf 57728185999399) (lf 57728185999399)) (node (lf 5436432397) (lf 9932890132) (lf 5436432397) (lf 5436432397)) (node (lf 7449960527) (lf 6936642381429482881036) (lf 7449960527) (lf 7449960527))) (node (node (lf 44531361882121) (lf 10939105296) (lf 1062952873400696880) (lf 44531361882121)) (node (lf 96218744414351) (lf 1008919572671741996) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605361377491) (lf 1826864) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130803) (lf 7748479264659274694668) (lf 16712130803) (lf 16712130803))) (node (node (lf 1269787) (lf 16644333688) (lf 108863999754296) (lf 1269787)) (node (lf 9076653869361651925158) (lf 123157516910646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369947) (lf 1098987173548294214) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345000124) (lf 7305712375291212873748) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269911) (lf 1135026961187029008) (lf 1099008059235991620) (lf 1269911)) (node (lf 1564859) (lf 122604673695752) (lf 1564859) (lf 1564859)) (node (lf 1925351) (lf 6936714436824497684488) (lf 1925351) (lf 1925351)) (node (lf 3473689) (lf 801730898189238308) (lf 3473689) (lf 3473689)))) (node (node (node (lf 900812293645844612) (lf 3424599) (lf 1098971775351783466) (lf 900812293645844612)) (node (lf 101166412513444) (lf 8265096200508301541416) (lf 101166412513444) (lf 101166412513444)) (node (lf 7315628045) (lf 945860936114782244) (lf 7315628045) (lf 7315628045)) (node (lf 140753462198480) (lf 90169349013516) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 10403094675) (lf 89620667072540) (lf 990902974870536240) (lf 10403094675)) (node (lf 32439284424723) (lf 100067235512366) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327672045589) (lf 14966734898) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775554745) (lf 8707754992490189996044) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15944730714125) (lf 756690501989793808) (lf 936852081955340348) (lf 15944730714125)) (node (lf 136351858475176) (lf 138551887888456) (lf 136351858475176) (lf 136351858475176)) (node (lf 121510733455517) (lf 14093639762) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105535) (lf 936830091722784788) (lf 2105535) (lf 2105535))) (node (node (lf 15033704604) (lf 11677319192) (lf 129755928952906) (lf 15033704604)) (node (lf 98531217821735768226848834) (lf 1099000913752653832) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564517) (lf 828737101985349640) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 7674692301558441803812) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p33806 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20fc3d588490bb6175c22992ab08da45a2944d2a322ee4a5c2e782171c2e10c42e8883f0f5621bc42485db0bae4a6c9448f7108a64aac8b48471255d4a760d680baa537173c2ed85d708a94a5e28084fb09ea3dc48b8916d02064a6a2e8c5ef0bb6175c1fc84fb09ea4a8422a45cf842e385c95191770bde005c04c8ecf004a455c1f384310b9e0fe4958929b22e1173e10b8e1701323b3c01280a3210e4a742f788450f6e201c95991750c0a3fcc28dc26d247d085e8ab82170a364ac48b8451ba54645dc94b868922da085c00b85db0bb217448b28099253614f476784eb0062146c2e7847122d1173e95191770d1245b429e85cf0b9617bc2ed85d7089e121c249915f08460fe41ff8811a4ea20fa2e8d2a322ee4a5c34591270ba2173410b8085002e001c2f785dd0bb211947678097210e118c8ba860525723fcc96392cb22924b0c3ff87ab10224afa965c1b101854b1e15780c30362452295fc29707120c4294bc21722ae4ac48b89297210e025c05192c6a56311ec23092b0a52f17bc95f9175257218147f990c72592201c3db884522ae0f9c10b8017001e4a8c8bb85db0baa4b2c8b2809925363b3c1fc8471083e108c94b9168a59717bc95f9175257218147f990c725921ffc3d5889f22ae0f9c1008217001e001c22c863b22d2174c307915f086e01ea94dc5db0bb213b427a929aa593099c153923ea57f085c959d2b322ad4ad62ed85d5086e106210bd2a322ee085c95f8ff325924ad48ab52c98bba176c19d83251ee2449c01d810100414ad695191770bb6175c95a87ff0f5621bc964803900763b3c7b8846508f614048b2917125121152964d2b5100e1edc42292bf1fe600dc1f38217254645dc2f785dd0bb600849608f710a020fe420f807aa58f3b3c962c46522c94b0607988070f6e21143ff87ab10de0f9c95191770bde0404081912722da1a2c27a84cf07f2146c96052b5a57e3fcc01b82010bde4ad410c52c384020cdc157821aa57f18148ba9157257e4af2960c5db0baa107c211841b22bd4afe01e80bca57318147f9803722ad085e10b8051009e00146898d1722ae00c401a8ecf1ee202e40c9819f03dd085e95c9157042e3fcc3029175000a11f405e8ecea57b11f476752bb834a02e210bc05320ae080c00892a322ee17bc2ee85d904aa085c10c8337064a45248938311072a421c15390c6a57301548af80450022455c40387b7108a1ffc3d588490c1e0fa495191770bde176c2ec8423080a0fe428d84ed09ea139c8b652b78c1e18ba951c60322ea4ae495186071fe6455c01b85ef256e181c7f9860322ea0afc86352b9a2ae180c9599174a56f48fc95ac267218d4ace231847d2563459404c8ecea547455c9518f7108f211f48b892af9d9e06b4956c03f01754aae243849322be183c0248402a5530154953c03b00f54a8e40387b7108a455c95192a588c64592951d1570bb6175c95292a308a94a963038ff322ae00dc1f391730bde176c2ea83f908de107c211843122d2457c70b849300aa1062951c4f709fa4a868b8853d22d94a7e377814b06c14a7615c82b122ea18147f9529ba2da14f427452999c2e03748635297a2be124c20c485590aa230c3ff5295806208141588601042d4a4e007800700f54a4634f872706214a3e27c80f902454a362ff833b04354a2e377814b0a594a26299853d22da0fb434480f909a14a1e09187d3900a22bc3e95285827e1b640ad86fb25071f8444d88c0a503199c33f527f8cd20baa09ac71b0a9504be09a8009025d36c66d882bf057a37126d8cdb1058a37a2041c097017102060418005010149f62d085c0a4f70fc493d468381fa04aa33ec67d0ef61a0a93dc64d0146114a07ec0ff01fa07ba937d26f101549e633984a085d30f8c17447658b4e19cc25247638ec61ddc3b25249841e492293bd0eb08ce4392407c5a709411eee3dd880e909f223c42752758f562122939c209044149c6424926f9186229a430c8b110c149b6461881090af209442b487388ce43aa3d9c7b310e549ae307840290971ebc45448258f5e212a406c80d118a2092934c8c510190b961f182e4a4cf20344628812a4cb230c40552638412088a930c0f124bf225c3e6c8b10f9949760a281490041496e0a381430041496638d81710a95495e32a80b30905495602f8248a4a720bc46a88c68da3040418746cb8da217643655251a4a20ddc1b58a04a4a32d841b48a0ea49f493474882cb20f9493615f82bd054e3a82925d0371fa20b1473f4b6b858a0aac84a4b69a4962da41d88ac30aa62b125b4cb6b0aa62da2925cabf16cf0ec45b3524982021a5c18741b983ae077c0dc524782da05c422a5167a48e459c23e9150a48f11ac232915aa48b07640f081b89c7b108c2188e3ca4870d2c1c0523f8402085a91dc20b0bc20c241255237a47648dc91f900b062e44c291dd23b065a0c541948fe8a47348e419683291fb149063bf877702de0ea291fc31b06623f7291ecfcb064a42ca91bd237247748ec19083371fb548ee7fc831d225148e67e48337219d48de7f59125064a453a91ac4b3096a12a44eb523380ae016c0f75231807e04ca6d7d2311b5e00940148e549b5f48c46e4802f1b5d48c6013802d006636c2917c2cd05860adc748522d856e0b0c1648fb2a45748ac78d847b243548ae23e84791e2d) (ReplayFast.packedGroup 6 0x4bfa986c3f326194b4e10492d2a5af18ec96b52ab87e24aaa959c6a125654a6e1f8929a909307f442452b580aa4ad2948c20f252149561f89254a4ff0f8c93f52598b024962173c3e305cd0bb61f182ec843b082410e421f8412087a252c5a709490a76106829c85430834150429f841a0a7a2a3c5a30a8d115e1f8845688a30fc4228444f87e2113a368c20f0da1127e2d3849e8947169c251435f87c20d7a1b1c3e106c50d961f0836489c70fcc27143ad87be0eb21d3c3df074d0e961ef83a48493082c124424584160912125c20b04950a8e10682a28617083c185430f841e0c3a275c3f309d513961f984e48487082c121441b87de106a298c5a50a6114be2d2852e8a5b1694296435d87c20d721b0c3e106c10c4e1078312861b083c1864311841e0c42152c20d054910761f7841c88330fbc20c441587de105220bc3ef082d114e1f8845288ab0fc422a44e987e613a2294c5a50a5114ae2d2852a8b7b16842de454f8b46153a2a5c5a30a9515262d185488a9b168c2a6524787e2491a2ddc5a10b7516e62d085b88b7f16842df532d87de4cb29a4c605255d4c1e1f99306a5e70834979528b8b4a4a2a3dbc20f0f6d4a7e1f0929ea68f19a43405345807201e29a1c157268322543eec8bf0fb904ce08181328feb1fd40e9533f806a0fe299ec5e10d9120ae45f882aa67719a433d42218486091400285d504414ce635983f9108a22da99bc0f7262d4cd63ea88b6a667187c38253318cae19642f6532f80a6017c21e42e38f260b8c0f7532d80be188420e532b81a2033401043f987ce0fe27cacf9509f213d47c14f959f2a14048e353298e3616043af44e787e6139a993c209007a4c24992c5d524e5472627c91c88fe320f43f8532382ce1c542648538a6431c741d345b38b3216ca98fc6650cc617b298ec895117b22fc45e4a058b3207d42b485ae86df0dbc4f8837114c90dbe1bc836f14094c6e029803b00f1485e7d191d909ee485a98cc7790f021d6a98bc3e7006a048496683f889cf1a842734b6196c2283a98ac5a50dd610342975111a1e23d5c27b911089cf043427353138f3e22a498285eca6230fc432685ec87530f7c1d4530f807a014c03c4b6194ea0db45b0530d820613a2985d3052613014c12453078b46169427153058c3e186c3c94303840e0c0a981c2c3059a39ba980c3f30206139a97fc71d075122a63cf88a8a5fb0fcc27352fb8c1e0124318807125f322ac3e0c88f0f814bde06382da87570f7c1d552f587be1c741d552f38c9a028c15152f18f2e1ab439a42eb87c60baa111c2090c0e088a15bc2b71d423a541568ee69d4348bc1548ea0856f3a4475482b71d712dae1608b6aa5df17d43184293840a021c14952ed85ce4bae338866d0bd9170626187a70b814b9621f843d09321072971d2e3239e10ac8d752e3886210948f44f21a5c64b9477984631e414b9697192e508c23bda974c4310bea0fe2973c20904ee0d8412552e588ce4b8e7848f0508f23baa970c47508e2117c8dc52dfa5be37fc06f8ea6a5bf038c0728db6a4a3494496f8b2306e22ce296fd25114014b76021812aa5b71e043bb870aa5b30f7c34986970759475e234846523ad4b5e1028091052d4b4610492d0908b223c42252d58c0e1b223eac88f0fa94b4e020821ca5a3010411152cf8c061d5436452cd908e1f5e41d87d6a59711e423d8dc4a3eb18848fa52c7823a062a961d26d0ffd4b06061879d0f254afe1f785a70b4a107295cc0910529208e4618822a5670434275434787b60d1a958c3ef00b2035420e52af808249ca955c09908a1205e46a8816831316642d881892543224c3f4c8cb0fd1030e38c87170bd902fe05f80070185091e1058246a4ab026422951f5841649528e1d1f523864a848da51f5a3ea11942318f10a3eb47d423e8f00a547059429d52a188d6118c77652798b4e035493c529b81321152250c3ef05d6128402f841c9133226c44c5297807e03f4010529587be1c94454c6630f2521262d085850b79202e2d183df0e4e1e4a3dfc6c10ebd1ede350810d061d06f634885ed0dc21b320ddc1bb03aa06f23d7c3270a0203dc09147ab8bee086233fc06f100223143df45cf8cd219fa096c12d22e5085e01f812a825b17bc2ee85d9254645dc10b8e17252e173c8b283eb25363fcc100826d025a415c308804722ae10c442487ab101608d419f87af04320cec1928f710da2449a3d7c43110021ebc45492a0825b085c70b929b1fe609b41009297254645dc2f785dd0bb2455c096821906760cdc1928f712292449c0808311072a421c94a8ecf0d4f00fc0d5812a825b085c70b915708624a8c94b85cf22ca0fac8bb85ef100e1edc42283f908ca118427685010d4e3b3c8b88f7100be00fc0d692c102591a9e10b8e1722ae10c494d8ff304da4a5c2e7916507d64a8c8bb85ef22be183c42487ab0d4d212610087ff107e229c10c83f90d5e18c2353c2171c2e457c024860f087a455c218929b254618247f9826d04021c2494b85cf22ca0fac8bb85ef1092227c9358659050a29f453d84450d4e174a950c61104c218ba386c71d0f251c2638687790e114a6e3029175042e385c8ab92970b9e4a9294bc02b22ad173e2e783e722ad4a263cf875a8b9f173c8ab45d190f623543ec45cfa51245c495191770b9e085c70b84310ba2)) (q (ReplayFast.packedGroup 6 0x3b23f2c1fb274203ba0a9c4d50a59036e0b183d903e6036c0c380d901ba1f943ee815281b71fac3f387dd0f72036c0a954558c061b22a29c047046951460f38364a89f01a40ad544d822a07c40c5544b8e221cdaa24c3251c19511e247944590d2225aa21c56703f21cd2a20c101061550fe0a5852e8e6b4d2c9898734a6fb1e649be543da6560baaa1dc3f307e21522a1cc697259d50de0e680eea85312e4a145435a4f24bcc9a85433802204aaa18c54d03c2203aa17c7790ef650b29c5c1630e264e2c0c645d39096174aa16c23705d6079c1b1542b89aa4a2a9a8c0d526a150a61b493b0a84f18c44258840a84b01841128282a84719a49ff542183fa16eaa0fc0a305414f7e1ef93dea83b00ec9768020a83746847bc8501230150669768078a82f4c4c9a554158c9a203a9f7c61d083528160fa811727de2812a09c10102615046303821ea81f00f4a06c60524c5102e20584a2a8172214449540980ce03baa03c0c901d9501633494038f3e1a02a00d3a507f14ffe3d38680a6f31e849bc53fd81623ac29fdc87b112216ca9b2c7a126c90e4e0b1839282d705ac0b6802087270eec1c953f9827a056a9fbc357061d1fde3e687f690cb221443253f582de4bd29f9c16b024e06da9f8c5b327df4d040ae53ed81aa49fa9f5ceb51d56118475753e988ca43ba9f3c6670cf54f963738792a7c7110c9f0c661091d4f7e39083a927bb1a6c3c942d98cc20b629edc04324c54f6631893d7909620029ead3d508f611a487253d5a1d6119487f53d38e4a0eaa9e8c71b0af21d829e7c6ef10154f3605f8ea8a7270eec9c953cb8f9a225c2d653c98f724f1e44885aca78b15bc9e1c79908094f060b183938e260e4a9dfc643053d4ef615e8e9aa7771de499d53b98ef249449dbc23706c6079c93f53b585120e4a9d9c06901dd4ec60fd8069275f16cc9d6d34102b54eae17282eb0cda0a8a9d4c15b0fba1f2a9d3c219274b202442353a380d203c49d0d25f0b654e7e40b87c68e2b1c54221853aa73b496c1b1539b819612429ccc7270a9d4e5e2a7854d09aa16529cac1410a414e4e0b1856f03ea224c3f480b103194e4673e8e9b054e3ac29c7c009061d4e3698f86808feb1fa43fa538b8e6e1fc63f888d0a7130b2c74d538782ce1c541c9538582ce14ea9c1c30706b94e060298246a6ff1e642b5865526fb4c8c202537b827e056a9bcc1fd0b0e16fa9bbc1fd24f94dd6302821ea6e705c42a653718c42106a9b7c17b07954db63aa8518a6d705ec393854ca6d31f8c446536787260a1c17453658b0e4d5a9b1c03d24e54d860b1818ca6bf43ac2388eb4a6bb00e49adc09901814d660c692a108094d5e0fe85bca6ab218c3e353538cd20ba29a8c67305d14d3e33082daa2233e54888534d8f9a1fb23d9c7b310854c8e39b93139146224a985d25f01dd4c0e85f8ea708fa433297dc1fd0b814bde44f8890a4c307ec25b80b324c21012976c04f00a207ba3dac7b50ff14ba60078078a5cf17f499c52c9881214ba95dc71111354ae606480eea547199c340528d807a0872935cfcd0bfa3f628ebceb722420ae483d4ea1810602e406682e496c319a417348d7906e227246ac10d0d420c42469c20b262512861f184a085c70f8c17148cba5ce091a464c3e325d9231621592fa9187082c985418983ea062245fc2c11d4116be3cd85ae9173166c99148b588d6475a454c02b25d11c6638c88a891630b2498148af87ba4bda1b7c36f16c1229631d92b89137166c951488f87d249aa445c03325191eae10087aa907b00e495d47af806a1eba3dfc79d0f7d16c62fb92c885b30f7416c4297840a0a5a14ac2050529112e1f5844a880b16642d843ff87d20ffa1a4c3e908090c161ed8348846b080c11a4231840608c2119c20304650b6e1ee82da85af0f7416b42dd87ba0b7210cc2010431085610082148437080410d4207840e0c12267c3ed099d10061f4840088070fa4201440787d2101a265c3ed0995134e1f684d2899b0fb4266453b8b3614ea247c59f091d14de2cd85368fe720f43f94837907a20da416c83d10591f8e41e87e283a7226c0e947ef91361fba435c89b10d520ee44d888a8f9f226c3e747e191361f82001c83b0005202641d88088f8720ec3e147b5911e1ed23e2c88f0f8921d6447887490d322c4434481b9162206a43cc8bf10f1209e45f882690ff22fc43f4853917e214a451c8cb11912216465888490ef232c43b485f9196217a418c8cb106120564658814913f235444f47b991aa1ee2441c8d5110521ee46a887a90c72354431482f91aa20ba414c8d51051228645788b4907322bc41c4169917205a242cc8b910b1208645c882090db2314436481f918a207a3fec8c30ff91ea646187a890df230c437477591ae1dd244fc8d30ee9174e45085d28ffb227c2e947fb914a174a3fcc8a30ba5074e3fd81d28fef1fe40e947f38ffa074a3f2c7f703a51ee63f981d282d31f940b440038f72000a3dac7b500051ec63d880028f5b1eb400147a98f52000a1c8c3d907210e4e1ec83928a73166c29c451f8b3a147a28ec59d0a3914862ce8520891b167c24644918b3e1242268c3ed09a14d2e2cc85ae8b5716642d545ad8b3216b2993c279264d4c861ef9320826b168c09a45c18b421702987c279261d4c261059308a623083498852ff87be) (q (ReplayFast.packedGroup 6 0x530452e43c7aa4a33cc1e38b2897db140499b4b298efe1e2c594870329c92ca63bf878b0e0a542c59c462d8dea2ce21e3d52519e6543c1f083e3165200cc5f68d2d1a8e550c3078be72972014c1268ccb049608642f08805100220e4425862d0e561d543a98d1b078e350a316c6030c592fb6594952519e6543c5f68d528c5b1b24379862c97db2fb42118d92878f061415d83c697db32bc5f680330c060f841f18bf72972014c126824b04321784403884507f213b427e86cf0ea6368a594d52519e6550467c8b29195f32bc6c94cef81ba01ba657c0372a652ca603086a519de00dc3018cf32a1e0f7c6ae8c5104da10c410c8807108a53cc657953d1652531a68fc3df16530e2c21e8b2899f3180ca8794d519f22fac6af8cd10eaa551468f54d58c062fdc6af8ce30eaa55146944cf9aa822fb65f6826b19f12fb62119527006e0f9c30182010f0a078c1f083e304321ffc403880124ea211442583f929aa13b437986cb0d9a1d4c2f086850bca1a5412587fd0a9601140078053080611542228becaa8355043aa8d1b1996551615d8a9aaa87183c1f0826d005210ac10c8801109618c4379925107023432aa0cd472a1e34b43018d5f17ce00a4a994d5f8efe0f843c583e300a6357c12585e10e161b22a99c60f04da10aca99553b8bca1b22679c3df2a5e33cc63a8cf12a760c746a694c51a3533ce64083df19e633bc18e8d9d298e0f34691553f980230fc62080dd010e02daa9ed50f2a7a13b497183f8aa7b0f841f186cf0bc2092ca88c005002204c2a63c7551a45357e13d94b899f30934a5c824d07c25444133826d17b533bea97950f1a12357c6818cef049a09b4a5c8be099df33bc01b8cf9247d33be1ef94f3194e0abca628cee99f3108c30188071002211442583f929aa13b437986cd0d961a543a98cf909de3402679c0372a5e543c3528325066233b46798d030846531c1268cc32a7a201c400884510960fe435794d4aa7b16c4a798ca6a98f0f84a63553b98ea54e61928cf0aa6f500410c55358c1e54ce5d08218aa6301240a88070aa5f0f7c1f083e3061a0c2c2f080110495357e1ef83e11abd54b61ef83e11a9a53bc6784d5f99e653bc6af552b812e0a92a94cd0f084618baa93d50f07c20f8c305860f0496014c5f555258f1e1dfc33d55238c1e10ac4e8c9d110815486307842b1741547e1ef83e32a3b193405182a4aa371ea43ff8218aa33177c22955178f1e1dfc340551587be0f84a7753d98bee4f643d55513904a1eb2a88c37d1a31536e07b832329b548d691f8ba190022746425862e939b273491a8ba1095a2742a87c3e107c65436310805f0495542e6898d9d0dea364aa84c5df2a0f003c12555058c824a6a5dbcbb700f5540e249927a87ff183c1ff55018a7a4a6aa7fc055083553f63ac81b107a153ee0be872b07a153e61ef83e1021a1a8418954f793920bc458a54f587be0f8ca6e54f387be0f8c9df54f183560f2aa77c697061953b630292d0a9d7143ca74c1ad025d539e00b8130a997532c10c54e587c20e02a71c1ad2461538634a87530d9d537e3ac83cea9bb025c14e54db82421f4c3d554d98856183c0248348a9af00cc09087d304315356211860f25dd534e34780fb099d534601d94cf8a1a53360818130a9971acc4508804a9930f7c1f0830d061617640049272a98f52f41bf54c58eaa0f32a61c6952619530652f836d140152fe1f0837ca97b1dfc3c58702a97700f43039272a9730f841f18053048552de1ec8713113d52d659683b516c94e969d2923ea967083410582e6a9631e8c33d53dd8d3e4f72a57c9b3096e2cdaa56c7130e6d52ae35e86c525d54f8606593e0a9531de43c3867aa94f1b6409f8520a88f07ec06494470b6552960bd87270a951c1e3ce86c10e0d1cd63cc8734a94707e403484b927e152862c281618f4a4d5a055c0ab02c20632a4fc1630e260e42a4ec6ed06c9526e3cc8557080952662aa8443095647caa4bc1fb0962501aa4ac1fb097216caa49c3c305124f02a48c13f0db2147aa47c2691fa94e2e30083f89c334c4c39c4dff87764e2a6eecddd1bfe3fd413290ca9bff09cc1368fc89bbb37fc70c82671bb94df6389937c905b16cc182882d1139523692e852ea52f025c1069296a9170104142547786e251da182c371027a1b6c1825489a9120b2c1628fd4a9133adc15f8e82a90f521c75382bf1ce5521e16582c51f913fde76982bd1fed521681e9121057a3c92a41c5090a9d492e925948305960afc7595483a22e0af478d548184d64452a3fc14b0a6151f6388937ca8f707e40ad54798db21bdaa3bc13d28dd46e679088b5237211f4901410b8216041c0f754758e264dfaa39c13f28dd51c68ff8f1b08ca4742915d22b2399290e2b5856d0aca290aa37c79b275f07e49d7546d800a2ede00780c093c307f42c285ba93b32edc4f084ab13b12ede25b84ad176d51ae1ef816f03dd102e069866708154fe60b783aaa7ef1ddc3404bb180d24fe24edcbb10962276a91dd23b27ed51a611b82eca82b0a843359414a8cf19cc06a84a2a8cb0ac463754639f963aa41589072a70f0a249c35461834203f2a2fd441246d517604b945b8c860a829fac3c927e9273625584b709662732a2cc16f25fd4b1e34b86cc8abb05942ae92c6a8af02c40f984b7278a497c07647f78fee) (ReplayFast.packedGroup 6 0xa443ff4b6388f23402595c3df03621d5c1e74b258d1e1342025c04b1a450f1e3a983018c061b3a148c07104060f7c1f083e3164a2cac57e830105210a960388219049e331a025c04b184d02161c583c7181203dc1f383e107c606141dd8c2d08c630cc3a98b63162e0c04038820307be0f8c042422f80e2080c1ef83e306022bec042c22f045a1fec3d48637010a0a92601c2af05923024a798c3280973204045804b1a792fde3018bd98c82196a5e6c2d319b52dc603882190436093c15794f519452c761698c4080970f7c0258b71188a0c74595838b16392dc619a8b30809733ec0258b1d09ee140427e8bcd16e2118c6cc4bcd97b232fc6598cb91793180ca704b71996a547c6b14b1d987e1eaea8f8bd918a6118c633404b863a0e2c1ef8b268007080c044804b0005133e1f08b2287db08c42e583028117022c1f684cf18051e463d487d0899f53e41ef83e107c60c2ca20830d002e179434b82a518da133c1e68c7f18ea30ec27b878507be1e443bf83e3079606c492c8c870a2e1d6ca828c790a6a2dc458e828915c9133e1ef85e507c60a946368c8f187601c46398339099e0b4c63744cf87c62bea1f6c3ed0c9e54921f6d51501160fb426787ab18660f7c1f0830d0bb24b423d5c3e7191a53e403894f329da308c60484f50f563054a64824d04fa2f346188c0d008e22a430882d3107e2d5e93282328f57300419994f3181201c41f18c0d05a62bea267cc1b29da35221f6cc8f186e53b46d5408b85f6022c30085ff2a59022e3d58c8d1a7a2d5c1f68d3d191a1eac5ab8c0129f2308c27b80f9178a00dc1ef83e106761a245e482190116201c40287d51142048409186b30d6a07c42674bc980e22ede1278c0c96af53e40388c5d1b0e2d5c5db824f19c52ede19d84f701f22f2401b82190116201c3ea88450242048c1fc815102fa107c3438bf696af54546d4483b801e02f2343c039176d133e1b884cf07762d5a267c6a529f20bec1ef83e106e22d5c5ae81630a2e15440c687e7105e0e44a4f86870d690fb6a8a8c3681170cec10c868909f203e41f6807104060f5c3ff8807100a21bc3ea88a1099e134494781210d661ad436c813f0e22158c0b281f10f2e1bec94288c1008e20ec0e987a9011614ea646c3df07c25102148c22f05221ff25f5c219049e09446624be185a60bda3d5c3df07c251043d54bdb8dea1aca3d5cc5d17b600dc1f380710c220954a7c820317d61eac3ff8807100a1f5442288a117c214044548d7d10de03e4344928f02421ff426784d10d661ad40f8813f08921c442b0889b0dea4da40ad4be187be0f845f094ef186d2f8601b807104aa1eac40387d517c232341ef83e107c6025c15285e506193236a7c83df07c232cc65f80f909ee1a5c091831302fa307e0048c1d802e02ea5f0c03700e209543d594f907be0f845f094ef1b152f86038861107be0f8407c84f7061a1a1434b8be097d72f6c01b80710c2253e41ef83e107c60cec185830d01e6005c34285e50d2e0a9461b8cbf1b1613dc5f085b119d12f861f3807104061ffc43787fd09a218e431d85331b5654146b84bdb85f60f7c1f08bdb288254b419d8c4c97b753e469c83ed183601c4308825505f6080c1ef83e107c60c2ca20830d2a5a03cc00b8c4d0d0a179401984f9054a1eac65587ff10de1ff426886390c7614cc6a495051a612f661ef83e30c8654aa5eac2cb247d2f3e21992b68807012420144898c1e12223e0c2bf0566328a244c4270c5d100e2448402878f3024a8f8c1e844300dc0158bd480e72d6c1b88b7c80e332641e38d930442350ca878bd9049a09dc0398d0d1a5a2f9c024842b179e22ac3e08bdb0046010c038815118992f6e3c7877f24c6181433d4bcfaa1e34b46a18be70856183c12682210c5d01ce5ec8277049a350ca8783e107c62fac6468bcf005601cc5f08bdb017a003c12585d524c52f86a878d4317d632345ec8277179e01cc5f04be386e22aaa5f0c77f07c21e2c1118d1880e700aca878d4317d62f6413b824d0be20f841f1800500860104125860b17b6368c37992ef11561f140398be1016202cc06e953f2a6233425f0cc012a623072039c06f00e601240a88c5097b7343c6628c15009233ba5ecc3e107c6090c0028d02979f350c5f18d5f0c0e498c6a18bdb0be22f640218041179e2f34a9782ab17c20c6454d4d5f9a862f8c3bf83e10f16346638292509a070f841f1932504892fae211843117d532363e188ad2a1e3464646824d04ee340c3e188ad1abd368e1f092509abf0f846af86f324a1357e646824d07c20f8c977860b1abb092c68fc00524c53466a87877f07c21e2c1f185d50c0e091412682770e0a4944681cd0f0c1e54a265ec5df0cb532361f083e30486001493945f187be0f841f1829f2a120a72110c5f11a8e17e46d38221191a53cc65e422184160f841f18277044132362f88d470bf2369c2fe8da92a1e35746a18bf7084a0f7c68c952f1a06347ca628d288be317bc10583e107c617c42fa85f31a92088413b8d0d191a53cc6558ccb29da498ca968c1b00860aac4cd83191899347e18a8d1e9a8709e4a5c4c8d99960f849938be701ba53b460d43c7878e32342fb85f518e932366a3860119190f1e1e38c9899f304fca3c8cf3a506055a657c64124a92ca630187530d8d0f1e1e38c8094bb)))) (q (q (ReplayFast.packedGroup 6 0xc7464b8d1119ee0d2c92446fb8eaa1ed2090c60102411ace303868d807a498a29cc68918764a3a182d31d0df5000e34587d70bfa0f9c19387af01ee1ad435981f102ca1a3410383030ac614e41dd813d110e223441588370fe60c1400193c098d704fc0fc879926864d2a633c5d5197931963a985a10b46143c2c54c638b46169c051864d08ad31663ab858e98af1a5c1884c538ed61012628cbeb29da06d2625c60725a131161ca83cc988316942d18bfc987f0d941c04c3ba66a1ad216cc0cb05b130de02182229863365c616cbf508623502611c5e50cb530562d285a309c9304608092dc98071a549834c0183661632272c10309c92ff61f992b297ef18149b14bf1867608625f5c60527b52f2e2d185a7176f19042274b6380aa105a5acc7990e712c76393817b07552c1e9ea93ea960339647a684651e951a363468713040d2ae62b586f7263a4d2a558c20b041209fa548c05f26e123462cc85670d5616bc419d31d0ded20363d1870a8e1b1e7c38647fb809a08ca3f1c7e311a11fae3f58325064e37223f5cdcb0676376a396c2c70e591f4e3d187030f0e19e23e0c337058e086a3ddc7590f6b190c32d47ab8dd617b2396c33503024a1c10d46b78c82114a305c64d08a9133e1398fd88807162c2ca83ed82e2153a1ebc58b0b1a0f24188428f8c1e10ac201428d86960922145c61128a508be3dd87fa845b183c215863084570d2c18742298142028c1d541858dde51fa0a7c415083a015421f4121806e086a055c0fb063a081c146821a811b093c91f4089a4d22002042c53d2619012e640808b009613b469e80370c02022404680ab1822300460b8c03064603dc10d87ff100e202441187d5024606140428c2d040e14243478c22815733ec055831d0646312a055cd2319f6180401b83e709da2dc440387d5108a0fe420f80ab01ee048c0be8d9311521a1c5f840ab80e20f7c1f18120811b13b441980ab19f6180401b83e709da0f7c0468c6b1a5603dc5b887ff10122c9c267838b045e32fa046c07107be0f8c0468c4b02431eac61f838b163a2be2046c68b0c0200dc03883e101ee023415287ff100a208c45083030d660d0437983811a15023607b868b0c0200dc0468b70815720cc30080371822300460b8c03186e03dc10d868b011b1ffc403880510461f5445082070f5e0eec35a40899a7a012c640808b0112023427688330156201445088070faa180401b83df07c231741e583cd02fa1cac09180f71a1233b492886f30d6d02361ef8c27011a2caca62880c811b02345958c630f6a11845fb8c52811b53d40468cfa8157180401b8beb00e1023601b80711a260d0412880f700e20a2c0388bcd196902266408d3d0c0200dc02584ed011602246088c0101ee0c8c0468c3707da1f4c396408d8d160c8c07b8071176e08a2044cc811a7a012c0458089186614641ef94fc811353d4300803707ce13b4038820303d21e2c3f588330112311461f8c6718d60acc31c868b04361ffc40387fd108a182c30b83f918a211bc231841f18ae314c04c849308a2054c20a40898fd620cca7a83af0c0200dc1f384ed00e2080c1eb8cfb01ee08b465f8bcb1b560acc10d87ff100e1f54422812302420fe40be81f108f2107c1158047029e1ea4044808d0fea02aa116cd9929ea0ebc300803700e208b43e0821a845b1a2c07b83e704061ffc403880510461f5445087af0d6a19443fe8611051e08b2419cb59188a0cec68447eb96561fac406c80d18ce0c8c682480d8f6a0c8c5b147eb8c0200dc39688070faa1ed41f680f716c634123dacc6308f2319a396c3df07c2086412683cd0d820dfa1f6c4ed07be0f84091817d079e1b041c0404b809634f21a1c01701790bfe2ff868b04320c0c146c8230ffd0a2e14587ff0432171c2e18303101a08c2145d26510460fb2114c0330bfe0a2c10c404b809632040458c2704520a3427e8c5c851b08a462e8d8d0a022cac6ce4229a9ea08a461f94f5194e0c8c598428b87be201c40287d51142048ca7d86b4845b1a2c18182070d6a1acc1a0834327821cb437d88bd106508a61148b01188a342419d8cc300e20f8c1698afc84532c04300803707ce01c41018b59045a03dc11482550c22536c10c87ff100e201441187d5108a228409183f9115205f40f8841f04561a2c35a86b30ffa081c2ba87970c7237fa115c68717f908a6580822d16b20ebc1148b0116b2180401b83e718620a9c674422981ee180401b83e700e2080c1ef83e30d160a3c4458219156208a41158227160e0a2c14687b4851f1a2c07b87ff100e201441187d511420c0c10387af02421ad4359834106860e340f885750f2e063437d88bd0fd508b65ac822d054e3102116cab100e20f7c1f18ab915220bfc147822c96b30c941918c6a960330545808b2b08c2318a580c09100e20f8c2318c3b064603dc5588afd045b180401b83e70406089c116951a95630f7c1f083e316b22c041448ab098770f7ca628d04982b3054300803707ce33d46298323186635b41598c3098670f7ca624c1598662fdc6338d050c0200dc1918c1504360a9c6734c1587ce30525fbc75517ed30ce1598c33188a30ec3ff886f08f2318c0d887570b2614cc29e8c59164b03ec5924c3b8c0200dc038923f04aa3192619c2b30c0200dc1f38b2b16c60c8c618c21b182b) (ReplayFast.packedGroup 6 0x1ba9e2c5830eb5488e37a9222a7832a8457586ad15d130760d58c1d02554ec664e8aa2a74f06c405f53a3821613aa901c55f0886480a9b8ca9b0d622afa9b4c77b0f0e1c0a9b3c3050b654ce611b8362a66f2a6c1bb89f4944b046c51247a981f21ea2857d31d0b6518b6857832d0c594cd654d9325956a0ed456453079db6118c76b52c388ca3b9a959c09701791e463c88122a50f1ac43578af6a50b0eac9fc817701811f0e0158431008e33143e1806ea50700e405e5269892a495292cca77077e297a91dc13f275d483602a8418a013402416182c11d09402673a82c5201147be53b83c3142d334607b8cd0a3cb027c1504b7185c20a7a250d2b1094114e627c853881571a3c05542a596e20a928f1c1f927e146b63c193f6a32307dc9d14bdb8be62f6a687c5531a1d189601b862485ff0c9417f472d805e1cb2468c79711a145f62fc9520a283155ca3e51398962511a815c05b2475406ea4494849f4b1e64a214bb183ee2ec26a4c4b92761230ea5c88c299ef07d46a445598ab233da313c5f70c4d2f560178bd4992b00cc64a4c998bea3262386c3df0e19390e06593e28e2b059c38a45af8b3216ba6b0c2b91c852f262848bc8828f051c6b0451b8052146a145c26105153e460fa93c491530f9c45448a5840a22927c5c50d2985102e25f840a9ecb168c92c4f61879a3d7e1ea816f07593d366ee826304e2379a721c0870c720a5271fc53d08a938ee377943e9b9715fc6e543478db60d1a717c57b284138b604b809305d1376e20294450921372e26a8daa9b93005c00481a7017536ae0b8854a86db01b41b6947a9b53017420b4da783be075c0da4d938c3210626c5c05903dd358611e836284eb09bc13a948e9abf0324258848c8853362c6af8d61085610a26afcd8b1abe38bc2138e349b17362c6c94da384fa02026c5cd611b1610a26c9cd5f1c59362e6b08433235910a621491c09ac310bc6b04d87884610b480d4d859b0a108c21092109b0b47bc21691e49ae703dc6584d719ae20c8c19d913a9ae33e4c1928f609adb35b419283231f1535b67af833b227135ae6b5914106763d926b5c32506463e926b0c431084a478a214c433085246c26afcd5f1c86108c71d4d5f885a108471f4d5ba7ba0c426a8c20b07de18840614d498ab24d2a6a1cd4308f2118c8c84d43a306119c8be4d3d9a7a350c59881151415350e08e8117140134f64f48a2d023628da69cc64d0146160422a4d358cca092a698d4ed0cf934b67c8902b06764832335c66b0bd934ae050854508a9348604b82a29a3b1dec3c1875a9a331e743814d1182be07849b34cf782ca33da687c8b9281616b2685c1f5031533de0fa818c99831e6ca3c4c639ae6318c6604cd18d160c0a64ec79b03f24feca484c9988464cfa63fc45b1af118a69558d66842b18a464c8d09042a33425e7c69509d518a65e78d4118fe326468485f5006a0fe4420884b0c523272653c8bd0ded18a6677862f0c5232141338cde979f32641fd843d1a8231fc68485f5006a0fe4420884b0bea32645fa8ca7193e2f3c6bc4cd78d2e1b22658c033250e086264bc5f70c5d32561978218911709e403e42018402222c96188a4992713dc6c04c7f98fe35042808da098ff324c2768c7e992713dc6a04c8b909e201a643c3c90ebd31f60d592ac98cb0ccc3164c158bee099c68593d7043118a613c94ba8c4f09b410c46258b86172c312933907f2189c9d346258b86172c312862929952d1e0d6858c906f09ec98447c3a4ca1ef2318c5e50bb2196a18bc0372a6d08566308cf51796168c10a8c072a0a319463e8c7708c2322a118c09705410856630821518ca364210ac2151b2e17dc6308bcb0b4630aca8287c30892325c69a803709de0fe441f884710824994404884b062e18c441b8d2104aa0c7491f8cf7055e4924658833f0c86025c11882a08c63168ca8286030eaa335c2d887b519610c5e64b85f704d60c5c194863119ee348437994388f87168ca828551182a2d1c69d423185a208c237dc5a50b4e2d8a224c4611a8111163e18850842b365c22284490de617dc3018c95199e099c31888ad1012085415d82a71a3a1bec6564449888a1bcc6308bcb1b2e168c6159505089200dc2fb82191002212c3188c9718ca11846434b479b0a11846b04445968e365c2fb8c61182a180c5e585a3185654146a083e7006e08643ff8807108a0fe42768c650d9a1a14222846109de3582222c5f70402321c6b584450ff930562868c14968f31846cb844984ce09541368c93049a4c6c5ef44458b46169c2248445168d342e2fb82670c5d174e2e9862e9a13108c6a04d05983e4b72681cbcb1855340618783ac99eb33445e594ed1855300e2848c0299df18443078c989967005c0954bcb99662f2c6684ced820204aa674c02f0bee0af4133923e99a31e343be867a996732cc6a04c7998f221022c7c17d0e56163a662c611008e0984119451b8bee146a65fc5f7247d31660d785a10b46143c62c4cbd8c860a8a65cc50b182932ce2328d66992f16942d386110c1e325c9968d508fcb12c406487e4992b16942d386110c1e32549968d2e994f09cc66f4c9f8b42169c2624c998b4a169c64e932d1aad323e029807e990f16942d386110c1e327c9968d5a98ff300c6c04c79909618aa61dc697110f040418848379a42)) (q (ReplayFast.packedGroup 6 0x219a0c7c5d3031e26ca7d2c1f911a21aac3b68fa4831f174c333899f138e063c3f5c4ab137d063e4e3897903f2199c33487830ef61e1c4df89af0fd6272c0c7955d16b355444e4418f9122224c43187e927c2390c22089c51242261405a83bd022a15b40c747eb8ef61e1c1df87990caa15ac20288931146557c5ac89c90d4a1c0a39cc77b0f0e1faa2e9c6690ba61ce458dc2f115f51ce654d85d38cce19a43bd87870ba62c6c17889ff162a2c4c58587392aa22c5a39cc4b1019207dc3c1865d077e1e6495086550ad628a48a0840516222244449817110c6228c247873908821ac42a6857f16192c6e2e986670cd21e0c3bd8787158a27d425b891d15925544563491d83f61e64950856b080a2254448887910c62a3c55e8a211c864f84561844102e215342a7857f098e2afc9b8811b0a09174e33386690ba62c6c17884b71589174e33386690f0619742e982f113fe2c4c58581f71f8a55743cd91391452224c220844311462c44aaf8921162d174eaab824d0cce17bc3c1865d158a27d40fd83772aba22544488893117a218c45195690cfa131420f85d3159224740638abd091e390c2208ac3124228840589540924316049b9491d8cd22a3a2e9c79b0d5a559c37b86fd123a248432886d50dae174aab4c64f0cb22b24ab3c79b0d5a15ac37b876d0e6155964d184ab135133ce67986f6aac302d408a9560aac70e5414f55418ada550258dc4b7095a2c6aab0c6550aea063c3f88738aabf1e6c1df86550d5a15ac39c4fc586ee1e6c7e2555d8f3616ca511c0b11445556e59c9477152d556600b801101ad4f2e9e580e8a6874d0c2d64a058ad207dc1bb879b2a8203745025541822a0ddc3cd954127c54a860fb811501624a82aabc66914b7296caab899f05de26baaabc99314b7296c17a82f3151d296e52682f114b555568538675213342842189098aaa7052c1b24d0b822a0f047c8856f112a224c3ee87e902aa071c68555518d7e1c0a950c3c1254151d62559474a82f505c5ac4e198f361ab470c554f9ad635b421581be8a3f050428f4e198ade3e441e08e18a78b1abc08d8f3d057a39aa72dc1bf01ba395473583251cb528969e28a25143d4f1608a811715413f161de8fc49fcf01841404fc583f216cc44987e9022a4f8c8f181c701ba061a79ac23704fd35c67e282ab1d0d35ae6b58f351fce40fa3f0cd7120623cdc1938fe2888b0124a6c844500dd06fe0df93c48e671ab43cb87db0fc2228c46087330eda1bdaaa6cf0f0dea3c4a739d54d1ce60a9c749554d857a0aac7db4dbf9b7e3c3c2188eec9fcf0c9c19d8fe6aa971e642b3934aaa9307542a5502d85760b0473f4d879b0e40b2aa3c5d102b555163f4818eaa870e0413f4e3d889e38f284fc14509d13e761fa8ef09f133e0c7c484231f39403e6c382a7213e108c84c4d879b0e403a290c13f0a4155060e38188a6c307d41db9360aa7f1e6c416452187fa1b64290482d83f220b279dc55b17253cd66b58f3a9adb35b479a553d8af21532a9bc281046e54ce1c0828482d34b8c0b44de39bc6403c218902caa63012497c92b6aa5f03f40a6439f873e07ba933c5710e71459e2b58aea914b459c7698ec708c63b2a3d4c7a90ffd1fee16987fb24ce2292a96c17b02e613a2a95c14b06c53a666d98e9908563a7aa94c03704312d5e5ab87feaa4f004403d4eff9e4a37142158efeaa3707dc8a055098f061dec1e48760a9fb42b46fd8431213953ee0fd85b324bf497c07447fb8c2e1feaa7ac1b11a39530e9028f2508ca476a709d21f1e3211f48e747eb8d861c0a0e0c3f523a106fe10887eb1ba60c8c7094191a98615320c7c18f037e06420aec4d5294905660ae81c102b1536e0e3818aa54315bc7c892a10321456e99692b105c9408620c80d105c93a16928812c937306c41ea49b18072536c01c92b305c9095e13882571f6125f64be897906e20ddc4d8497d93722ce41b4897c9c3745e470d843122b539b67368e849fc30a641e64f29864e3ca279ad0211e6a0c9c7f0547d812a51f2a70c0990179407e46a8364a02f39e480d8423202e0b1473b4e799cf20b1480f54db819a02f2a6ac27d2519532e0bd83aca993017c1234dd59baa096c6f3544780b6511a7e1d037055a3efa7ddd3a726ae02fa6ebcdd727f60ab47e0842b1f753a167e182ab1d09531e05e93eb819a4faa937c611198a49bc31754c58462375e6f482ad1bad39b616282ad1cd94f163f58deaa7571e0c3bd93c49c7b110c781489f8d5e046c7d047b18d5a20cc2d941699c9638f4719411983c24eac172408f8d5a1e5c064859f03ee1bdc46088bb0fc221ac0e994b7113e055c0ad848f01ea023c38881150232018c0b487b0a98705ec0b883d2905707e44155429827a50a2415c6db027a1e6c2d988950fba20ac45e834702ae0c9c37b433d82361abc19e54c18ef61e1c385549f8f2e1ab437b548f81c639fa7d7d03504b63ebaa44c05300a20d92a42c39506c951fe3cd93f783f216ca81ed3f7158d405e81e901f0846405aa3ec1990171307601f8c1ca8a704f49d74233a4ce08caa23c3510491510e42483d4a87f1264a1cc05f08314fee81e93fb1bd1502e6f29011084a40729d5c39b013e4eaa9fdc42b203d4d9e3cd9366a7ef0dac55553f1835e04ba9f5c09705c94f8e9a185b2a7ab0ff429052f9a5f2) (q (ReplayFast.packedGroup 6 0x4c7c357855d19161fc434b93fb06c2075c2df42dd944a2afc0f886670cc619a40c7877b151e247c4918abd1536267c065931f0fe20f2c16e927d0abb130c3ed8aba85bb0c243c186691f5e2a3c32e878703aa075c1d68365050e08c415080a3044a09ec13b82dd1cb6207434a87ef0a9e157456147f18f0619a4331818f123e248c98f8faf1ef1062e0c587f125e152460eb852c8ba31744a48547989be3d928f2c4ab1c853ec62b694da9f5f0ebc1d98ab506120e9c8f283a8991704bc5128f72940b05dc15048278f320454ac0466f8cb619f2282c4ab153d0cf64cf8669158e27d42828ac514b6199c55e84b1067a20b4555433da66e0cf44fa4505933e0e041b3833d953619a4562879b0cba199c55e9139088212c43c1866f14420cf45478505159224847d84505831e247c491931f03f2199c55e84b12aba225445e879b0d5a51e47a68ac0867b19a43338abd0962063c32e833d0a0a0ebc50245058cd2199c3cd81f90f061974aae8895112221e445e8863067a4c9454780c7157e2af408d86af1f5e44e42488ac108820fec0c28921098e2da4282433d83f255744488863112a22f4413879b151e2afc55e80c702361abc7d7833d0922478c37c851b19165362502c6630f0605bc9fc83a9041a0a8418495888cdf199c3cd81f9031e0454502891f12462af498f8f4d096219bc5604a05957e2af42588a0481b70ecc06d482d8f3620b2ac5c4d70a59562600d931ea3bf1e5c8ef558784960a0a8efc1f523bd56163c1877b0b12560e35e875aab0315bca6d557f8416083c1af557d8c8e08c2abdd31d0df1477e1e091deaaf3235494554db83e24d2c44a88930fba1fa4a6d8156a3bf15bc35691df269519be09f93e28cd719bc33555778d4a1452abac7970d561bdaab9d34102a94b0e8c992c3230d55c61e08a2089b7136c6d5556f823a02c473552bda2ea4af48ab4cf382361abc679556d846e0dec141556b923e248c2f6556989ae559e296852902921062ab0c3f307de14a2aaacbe3158d55460a583652516509610783f30d4217b2416c82d284a51da03fc03900fd550619c9038a98b0c9c7f25439883a01741b24faf827e3274a3c84f927c527e634a870293cf1aec38146fd8dfa3eba3b4ca2513e627e408e89e68dfb099c1279068895312a491046f98dfa1da437c53fb8eae1b2a7a6c4d7251509be7a6826f1bb94dbe58482f113792c462218b10a5f7271c1788b12a4531e6491452a195f60bc44d9526781ae07ba8f0c6ad0f364782419c79b0d5e159441950a18b524282914c56b0b55484635786ad150547862d591df912a224c45e88a30dee45ee3b692f0a14312dcab2509f898e153a80dc3c90eb9405e23f8ef0a01f14bc84f85289f87026c1504fb1958a2af456181f92aba51147214ba5975a2e943578b449dff48248de842323c139e638a886590ca390a6d8cdb11f850db609e836c9ca707e409e93429c7b1ac459c4def8c061c0a39cc6ad0e710bbe53482ef1611375e6eb8db1854e0afc8534d8784ce093c6f74d858f324eba5acc6f5241120ce41985aa9573099481a48778f2e15ac0fc87350eda2ae239cc7970ba715ac0fc94168953099c81c442984e609641328fb0831f174c254818f0ef61e1c5ac89ca831f12a443b85d3031e272432a8d850e7226cc4de842913821ac46c383f523bd12a625485d3031e272c32c867d0fbe130c4e089bd07ea361c90886af1365361e0c795570cfa130c25388770cce19a42eb85d51b0e0afc71e8db1241a4a4c94190169b6353146d84e3d8cfa19a42eb85d500c20a04a1f8dd70462406c2158e788953555c0c785d312f221dc71e8667137e26f432a84a90852361c30389b306ee1ab48bd91df245209f42188e529b0f555c43b86690bae3bfc6c39293054237a69418e6c9b0f36c46f48231054e37ea214d5570ba6199c4df89bd095221dc33485d70baa181433a8429241a4a4c6c382a1054e403c8504429885250e414051df8c0e477a77fc0610cfa19a42eb85d5050250fc9fd82a7057a55541188efea49b1e5c35592669c7b130c33e86030cce175c3bd89bf249a278405f89850b7202d42bb8e3d138949364e086ab098617040fe91d3241602fc2388f1ca423181c8e94877933e174e0c786690ba60bc44ff887715f539b69268e6c9c8b15c4653c3f5090921de33480b30cce2c2c25680c903ee1e0c3bd865d10ee2c5c32c867d09862c2403480e90f8e218c247844108862c442bc89210a9a4dbc3b048778cd202cc3338b0b095a03240fb877b194e2c546c2873916122c34034811b0d6215c41fa80e90a0e21dc3e44ca7877e0ddc3cb86ad2ac228a497d8b0900d2329c4248b0c8ba7555c0c789f5049a2a6c3bd87870ba62b1c6c28abb00d21ce47229551159139163bd87871c8a0d9c3854e45a6e2329c55f4d8589864da4301867c8ba719a43338abd095a2a3c3bd85d30cfa130c55d8d8515921f6c55f87df8d8a4eaa3edc06906ee12b406481f702361abc1fa81590fb21f6c3ef886310ee1f349f0850708d203a26c2c06906ee1cac3568ca7157e212405f83d5144202c41e08ee0994f046c2b883f502b2141c43b87da8ba70ddc06486670bde175432e86030c0a196433a8ac90d5a1e5c90891c5206200dc91f88011096174c20f80691b0a483472245d3a56e18bc248860d194e) (ReplayFast.packedGroup 6 0x3fde0ba8ff699af180c66b516388ca458a3d8c79b0f61427e0af909ea37315ac20250af8f3642bc66043918c8a12542274347868e071c1c84f218afa1d6a72dc1fb1cb51cd635585670e6922d679091b9116a11fc23d91baab2315ec9ab5313a6264bc272dc0b11cb5563e2588b72ab1b01ec140558988863c02047c3770db204fc0475585809a08d2ac1c4c725150ece1d983b5147556062bd9372aad71f5c456418b8782062aab4c4c30b71557671d8b32aaaf0a141a882808fbf160c3ef9253263d45ee8bd949e9f270cd47c954fb83e226125acd16916b2482aa6dc1fb2ab952b62319156a92704b42f6548d91461cc292fd25f080905563cd8154983f307c10b52e5a5ca281aa43c10d09d151e62bc875a9c3b3874212915ca87f26cc4e4837712f14eae1bb93aaa83f00e403d4ddb8f32376a9fdc1d50b7d4eae3cd8069097235240e694fa84030b4c10053619c760e029acc1030a214d0e005801901751cbe39783c4a5cb0ddc59652538f061decac15227a4522e6a901d1bd1e1611948f851eb88464ada8efc797173145e68af91730846455a8acd1791da211f48ac513b84fa09e41b1513386c209ec1b24c3f84f630fa895d28b070144a689d831d206144967ff912b064a465a850cee1231e11948c050898c3210727fbc54f0a9a13742ca4fc586ee477a5a0cb451686155c5a04fb1a3a60c948994faf87022ac2733d19d230210c47124e419c8246f421892089c93186420a4e45863e44a26e0d14f1ed20c9c8924a11940227a41e08a1099e7479c90c842b1c91322eab0948c988f24e44b086ad12c92c4e28a858a8cdf1a5c3374b11a5ca186421e4b0f8d8a3472586c64508a52c2e8ec9227084647aa4e1c69725a9025604a809303dd265e25b84ab132d26be78e82ab215120d6002800701ad1f2e08483970615016602c84188f1f191c150478d813e07ba37cc5130a321a54364466fa84a14522d7c6630cb515be4ae84ab129d158e1bb8a5e8a4310c46e04445841a083c4ab94cb1285055e334808302ae0702182c56f29260c1441a82c50fde4d820e0c97905e227fa0abc66902ae0702182c3c32926494ca5641c18106063ca7b844505e2158c4e388e311ca4c7c4e586670cc61e0c32d86550aba26f42908985060a07044e04305937e0c142c289c5089e480a2b1c18f01060bc447188e5263e198c333878303f2272c4df865b0fd61954aae88911126218c4518e43138a14844c28305188e49344e045218caa05f405a8cf2888b26bc04186630cca199ca7b818f0f0e24b4497931f088a2c4c58580c9162e07dc32d84ad0caa02cc2ae8b0900d203a43e587c910fe217c2908e45161e55a45864445810653dc32e8667161612c40648b170f2e0cf444888630922225c3e6889310be07dc1fd80830cce2c2c25880c9162e15ac32a80b3090a03a42128061087a2c220abc6690106063ca7b8157088a158c97d8afb0f3619743338b0b2272110425887831f8a28a44908b108ac72bec496892f263e158c9b28a288ac702cc0be83bd022a02fc2b1812f161a397c357956f0ae61d5c73345638ef6158a222c1570cd226ba0abc0830cd253dc0c782f102ae271c4d988e311ca4c7c2229365130911163bd84450ac71af42c1866e888b04540be812f02fa02fc05a8e6482af063c04182f111c6239498f8667137e032c52d824d1366199c4df87870f1e1e3438c87830cba158c4c2815713820c142c49585089e271433a949882af0ddc0fc879b0d5e046c64589c328f227142a985af112a22443ee8879117a218c441815702b2141c37b86f9038e00ac3b68431088a14ec22c84908ac70ddc3cd83bd022a3ec20c5c7110ac605940c54f6d89564dfa72dc56d26b13736323829e99f3191ca0f4cf3817e3c6a645c13f0db231261bb8cf2988f0efc4d94b6b80a205324fcc3f523a5279e05e8e6c923b247416182a92111247684282ad2299219e5b582b68a3b521c7fb44db8ada0622182c57f09b50556aae86d90609020e0aa80830ef61e1c4f3886682ab24740c7866901061994333865d13ea2afc4338ac50a3a2aec4fc8ac1151e2af44cf84af03ee01a40aa49f98ef61e1c4fc95668a3b198c26193690a3a19f20a7c14f0871247633480830cce1e0c3bd878713ea2afc4338c470e0a2a6c35c8ac9157a267c258891c988f555c041837b188e04f45554c479536046c1b381f90cce42842b2934290cf1994331818f2ad5147635c865a82ab0ff409f939b10ce1f74429887f02aa10d427b851c95cb1864a1f4a25a7b60a123f8c10129c51f6e3a9865a867b07ec25885b2810727d4563833d0ef6020c4248669067a020c33381fd15362afc4cf8abd151e1f6c2e08aba8abb130c33e4083867a020c99b855d14411f660eb85c08abb063c2ae85830ef6247c491931f0d7a19be9d586750b7115760c78ac90f2e07c433286670cc61e1c48f892315364c7c08a86ad19f22b04ab484c30cdd020e0418a2085bb2af42218ac281b72b642218ae481070b741c0833d0cd22afc52d8a25025e4cdc6238c4903e2199c0c78783151e247c4918abd15362aac4cf80cb263e1abc09e855d1916055c06d8f6d0d2e1f6455a80e5095e038c3dc8dcd157639740af807701060eb216ec787067a4cdc097818f0cd2296c16e957f157e2894333877b151e248c55e8a9b133e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e7c38d87930dce1eaa312c42d1a7d12ee3d195c883a31e94ae4411f9a7e047c2368d8e839f00dc6ac946707fe51744288cbb101216c4670411f88e2047c6cf95f90bde30a40e78d89005600d42378459097618146348bfb03a235ba25dcbd7187a31ec0e8c1ad26b9073e08f81cf0c0a320a0e7c5510bae11bc22c8c34823f36546cf95f908e211642f780371b12175c61480bf02fa06b462a833b006e167c0e281cf03a2166428083f90c4a211c4208c150fae2024436811f2be2189c25d93a901cd315662a950118b5047e280833b023d57f6285930c810b142c0424d8989ea0fe43d995fa986b369461a8d6f2a023622afdc59b0b3a1a2426555f99a7e10b46ca55f781320082afac46f1b3557ce0498099101d0ffe2cf859d07fd57c61358c94abdf1eccaf6c59b0b3a03e426655eb820600829c0c04908010c0e347830285270b041c582d305250236300808ca6c74d8c2ea9380911700f4029888aabd30f843728792abcf19a4a6b460b8146182aaf1c05f2bc53a8e0c786809ae335c415e82a71d450d0e0048342a467002c00c80bc9ebb48cc1254f339e660cec1928f5c9dfb3bc477e84231e315796af2899b016a260aaf2c0b10166287a511c0b314453b0e74083251d85578e3108418ab5b1bf4ad655e195ae2a743568ad49fbf1bac2974f339e660c9c7ef55db8cd249fc5d2d5db05cd2e8e5d28e3d167a1ab45d14e3d8d5638f2674d27b19d2114aaefc69d0d321e4aaeec6b724f633a606682e885ef0af467482671006208417b55db819a0a8aaecc6930d221e4aaebc6070d9d575638e83aca69f049c094932a9a2f032c9a74d139a2e344c0f755d38cc2089c45755d18dc21b7c2f655cf8f464cc436f86b90e0957368b6917709ea455a80fc6ef203d572e2c185b8ab931b8c38152c988124b240f384a2ab8f130433393feaad755ac091544f83ee513aae2c6c11a3156d63ce875a9f6b1024a334e71886e56d272ace55064e39c2794cf291f69570e3ac81b4ab831e7c38c87930e364a6aadfc6b91a31449e8939177064a3fcaadec52500ba106aaddc6e30a5d56e67039115086243a2824c6af0d562d12128d04904a209ac12f8fa688af190422b52118c3a1e4a540d211150152d6a5a8b7ea2c3446419090b69c3b38748b04e4995220bac3398e48950f52cc010932b00a60baa540cb3915021ac45435059849e098c82c4bcf8a322f3c2894b67957e2d9c59855a7ab4e43a2adbcabb249f2cb41df8b7ea197178402c4f53a49e43ac88f85011ea5412686590491f9156d602a807ca21f43ac88784f71ea5562e324844eaaf31e0c3bb867aaa7b55e494f501f829638ec94593d9203d54ae3bb87810e0521ae16c93e110d6207210ac2151b2d53ee3d2927ca9af1e8c34041258c0213dc07c94d6823f0494000811ea9931404090507b9d6e0ac483d502b820a40aa099c1ad0265477e3cd91dea90307dca7d539b8dce562a5eac71b2a792dc6330939a8c8f191c5b846278052189a2fdc5fb17a9248638d8920a8b31bbca9553d98c425322934c64524d124ee1e49458852324ec1484b11ab2a2c42860ced11d92108c7635051a19642fc21190c084a341441288fd4a38752047e844998932364a824c255209146ee8e193d9237555ce8e68f1708ca47ea9c4c1f92ae5428e23690bea05f11b422d90e49e234e248518f11056240baad9c645089d46eead9845f08e246eaad9cef708b23c228ded1bd2b6311ec78555af80aa364aad6cfd1222a095482753ada75a16b2780c1df0a953bbe2308f0089f313e4777559988ea11ec873524fa49e3d5c27d8f4aa49f13fc27e90f0a14f493c85350a3a712428a6c3cd872b314e26ad682b3271156b673e82b91f7919fe2fb842b009219faa00ca4b14aa27b4a3b8a56a49f493c7df82b91cfd429e8538f1b056240da9ecc47708ba3c0a98bd1691c2e10cc8b9526b9b6e10c47634dbd9b7636f42118dc2a2df3b8480182b1212137561c580aa8f870b4c3e14d878852361c6ea41218242180401b94009edf17f481f4f6b9ed63dcc27a8f6ea2bb03e427b9316a2ab186c1234e478c2238c612a93d89ba749ac2ff860121e11f0e13087c29ba3374428084f722dd37468ae84f922a9373e7188dcf1ba213d46e94e319c62140427b8e469c6338e427c8e30ab5741e41599116ab4f44642808f50826700fc28581329c17382c1358dd8ab3f1a2435a55999c0e094e82782531fa1426687a8e0708564452701ce07222a09848274df99bf23814883843121cd37e66fc842d0866380a6fcce0b085e43b26fbce071fa209b488a4df5a13237d46fc842d1bed426684c84332b3146568ca8e291c3e10b47115195a32a10cc218917ea32b46142179194a49f0acc927467f805219fc10c52e7806a140497354878d42521a916d0f521d2108c88a507da0fa569a87bd22d2b3e43b421090f6a45b439c8798423220d41f6916907d055e3f5aad4d0730572437a917c2b5245e41f2ad3d07321be0acc7e55555aaaa27d2a22d44527c13e5e3c386192ace39227c2cf9709ea3e12ad2ceb321d2119487e55a39d6e1bd475d42ff81ee0bfaad0d11321d2118487e559f884e10b4871559da18e566e88a86f522315666217909a940b4c8450292feab2f468437a919cab2b0fbc21e48d7821a14521c9cf9111ae0e4aac9c1530b21) (ReplayFast.packedGroup 6 0xa4c66d4291856633ec19280370c0217e469182c703861ffc232847b1ac63634a8f8cb507160a44055850b1af917e60458d9907be11ec6c6838f835e537a07bcc81056633ec19286010116366403883df18ba012c28080f708f61cb46c68d230eb20f3c0be8cdb049e32c2159c3df07c254546ce82b30676510462e42b3a9f235f4a8a8d9d09ea0f7c1f094410a2a2cc2045c3df07c2022c6ce82b329de33ea181cbcd15f10ace1c7808b1b3a0acc6258c8085670e3c0538303196a17e410880370566012c30a821b100a20e4592817d035606b46918d8d07161cba592c38f014e0844025803f08c64d6c6b147d18a7a3e2a30ac38f0116367418e8d23165611e46c6438f88fa309a181c3df07c60c0a045c08b09ea35f42808c5d020613ec6c684ed08fa538c613408b87be0f8c0458cb5060754742318d628117022c23e846308f2309c6b18d8d007e026494e408b88fa317431c85f907ce01c4613804b0116010467d868b01ee0c9c2318479186a358c6be83030fa21ebc0be935a8607080c411886f0ffa0c0c1038b2529a6185c30a838f270a137c9ca4c358d16010431c85f907ce01c4101846f08c611e46ba8d631b1a026429e84510926354c30b87fd0fa21ebc0be80c0985f16949f24313a7ba0c4a612c66918371e7c33d4c158c0a0a12609c5191c7e1452602c14b0dde4a7c1b28237070d1f06293841c838717fc3e040f1807657aa075c0eb038603c25f3c3db027a1fca5eac38706c521ce231887297870bc406380ec978312dc72d4ba9864e3f625c1c5d50bc21b3a1a3c3b5068d1e3614e809b0f192e066e88f6a96af43c475d8471221511de23b847108fa483a23bd1db08ee4702594cf250dea3c9a581c64108a928aea9781ee92ef179c2ee865a92eb25d47638ecd08b23b2a4bac97522a6117c8a8497588e2458a45dc2111e6644dc1918f86910b404443ec5f51edd20a694591f48fdf38ec9ec94588fb30f8c3d386690f251d263d1837b0e15189637283608b934c7c33d4341863e06045154029aa4a332c1f1802929e632ac2e482a9151d0a56308862e8053332c68d94f3195600a4153874918e900a6665807106822f9c12c80471a3653cc2e48cab186635343a48c750052189414a804a8e930f7c0ed81e317d60f341e594ed2b850d066658d1b29e617241a0940f1996346ca7985c907c632ac1558c75186635343128c4d06762a22312c3df07c20f8c54494412a710d061ef8c1b068253c40254341811633c460d8d4700e21dfc1f0878b07c653546258d0d0e0a35341a086f51605172603882d31955171607e85bb807604c2268c799282d0bf64ba897705fa25ca1b5c68909a10a56043836b0b8a170c119c23305290dae91f836b0ffe17249368294845b17dc136851b27ae08b21b5cb57247d0d1e1b582fd0db61c4c1a388bb293d0d1e414882f068d165e0b881fd0af606da2a5c6e30a51137e442887c88bb1b0c35d85ec838b0f8c3388792823f07142cf859b170618942538b292bf2047c22e85e10b76075c0e2859f09be4c545b944df838a167c2ce8b8088bb07142cf859d08ba2e0408f86910d2a2ca40e2852d0fb2137a22ec1c50b3e2534253859d0b3e047c0e28b290a960fcc2dd81d50b2e1c7c2f6845d0aee1fbc60945978f4215e42dc445d894e16742cf811f038a2ca42a585bb03b6165c36387a50b7214f422e863d0f261b8c5c0454b8b7607543a4854b0aee1b1c5e28b808a97152c3bb85b88e9315e409a45bba4fa16eca7d87490aee1b1a0bac17902e92d3e01c95f69653167c2cc81c5170929162f286ce919f4c7ca6b48758eaa196a3f7c71f039e15323b8c7a30f3e1b1a0e2cc050f3e301431281c50f461b2408f4625823e180c5ea41cb9652366a0e2cc050f4e16640e2859b094e30143bc877b023e1a542ce8bbf10ea10245d484b513b9071660a84a7180a047c2a88749184a15dc2bf86bb038a302c2cc95f916f507163b881cb038a16742cc8bc3148a2d3c5e083c125e2233c3f7862503193096602811f0e921e8c365487590ea128a466c8cd117a55d2610c6930d2a36aa60cc17b0e4e0ea260acd8f08da34fa609cc131a8a11bc6d24c1388da11cc6a541cf87e2180c0e74c0fabb21a5434881e90a59117622e8d6f08b2352a22ec45d08de34ca605c77b0ef24b22602c4a725452fee333849e82eb05d40104bd7800e32ca26fc4df0dce559a5ead5f51a7d2f16a7d86e3292122de3d095ca823f047c6ca487583ce14c2436c71b0a9d21460bd93988f571e842bc93fb17a91c7e38f87230bd91ad6333880e8d3717f46c4411f823e11bc69f4625816a2bb20e7c6410bd9047e3128d3f1b36367c2f9811f094e11c423684590d3635942f9859707e21904a8292550cb6199c3cf94e10016008c020803f1b12012cae087ab0d6a5404aef8c890bda18740e746b58b3a16646c18c5b0af215f42808bb88d37165c6108bc5185e190432d879f0e561d643a08c1910da214434d87930cd233e46078c0b0552020a34dc6850d321a6c6128c1309ea0c84afd86b510ea22da436c79f178a165c2ce85990cca1e4c30e86eb10da128c04e84551c7e15e42be8c2509ea2ee2436c59f0b3a16642278579176921461f893110bda302c00c8209041e38fc6028c13184a00dc1578dd48897167c2cd80910c76112a3d5c65b0cce)) (q (ReplayFast.packedGroup 6 0x225c431888310be1f3424787151246495c3b789450166259444d8f0912060b341e48eda9ecf1e5499d4f338036003405e439391ca006c00680bd1ba2253c25683f1072625642aa84431e0a151e059892287270fc41f988511b1250ec2a389451206078438d935312ca0a1c1c942cd859a0b0ca4b4f0f92b224e41e085589e17239400d800d07e24de43d589030176256405895889d9b15ec6c44d9d9b3a2552765c1f711ed37463398dd09cb725143888dd590a225626e8c3ef07e203542524dab83be075c0db4d9d8dc655826ccd213239a13d490e4d0f83f6343a6c6c7a72ad136260b8943a9b07239449182f1125d35f61f783f10cce12926bad497273e0b626b7c0d50ec9358e19b8fe49ab317542f085c89aa740b48014d4da2d640c419491969a97352c19b81c29a97352c79e83211e59352e18f83391fd1351e3a687410f25346eac9859499f7180c41042f785ee020265ac4930d6d31eeaef84e898ab1e9c9ab4be1893620d257cc74318cd22fe9cb859084af22fc12b8af8950714fc3944a33a04a119473f4a318ad61594541443587ea10d240fc6672b5d0f1679983c485ef346c21b82f7103e1e8c340866700aa28c21b4c36914c928c63c3877b0c7a530484487030c060d041be4a238c7a18fc3c949ad946246f423a8ef0916304f41b8947a903f33ec17b8c55086e107c63d803b007a055c34087a7132629cc4d684b7116217dc78580b31445128604a92668717180465a4341881a1bbcaa842f7886e4f64a02805500f200e498d8d1b17ee0d0431092bf27b2082c327843707de19a434087a30ef21e9c17b881f09a249e4250838b0a4a4e6c0a98a3305ea2f8452f4a33870e50fc519949297c30bd453b83bf17c1207e54d93d90cd21a043d1838727b20b444fa8ac706ee207a17bc43727b219a434087a30f4e015403c80392636346c5fb82f689531ac42544d45823634ce7d08f39064a3d8a659c331065246825f0ca6b14e227c453b8a730962546a4d6d48f20510d0602a834090434bac2f6864305d113463208c130c06073c35e865a8953159c26842f782ae4f6416886810f3e0e1c3658821095222c44d686f519660bdc78e49ad9d9e038c8b44821941e2ce44e48d331042046c5f0482185ea29d2254c821131e26944d686ab0951208681689c712f2272c4c989c110423e921cfc357073d34ce7c780e31cc9348e39d87410a31348680182bd1dc1346e21b867c99e34fb45868cf09447482451190631efe18440199234944700dc91f88011096288a686c5d72a7533ee02a934499f304349454cf1a4f60b9a66dc09926e5332e34a84e899771ae435f85ec996b00dc9d283f8996740d437a90389957488c90f4c8fa7da49ea644c3c116d931ee02a807898eb1874371841c98d3088c3844c5d84fa52ea62dc18f24c511de23b8f2508ee316c78748b19162482262dc47708de3bd262ad5ad049a4a32626c7a326d21a0261ec5950b2230d629e8514984f3fdc2c84be18106535c57448298c8620a25c2c4ad17092f360f382ea965738b405e4b2584f249ca57cc8bf1f52096c7fa4a458cfa055ca01865a946719044ba48bf84ce416245dc8bf117528c623695b09447482414a9066917f11642328f0a917747c42388f029163038c78c48398ef21e1c3404829997a0a7c04d82ea862f180418b482184e2098c81a481f9d9e45cc17b8ff2902704fcaa394a6900b199c844480380f600f413f47ff8c863482397c45d2b911cb61d782b7117e48ba30ac3af0c2a0aec804461591623f5c1638eb88bf3020c33d406d8bf218544c7806d12e11856035806913d917e652789a100ce27da2e6c6ef2aa5150e85d83231ead0f1645d9018871f14f4a43438b90524cb21a0c00700f10c0e51189a08523142414842f99026207c17c42b3807a323a152c4932bc50a5e04e849708a10a4e2a1958a85231a54127c53d09d1086e192833706763d6a0e1c1c306460cd489841c39efa0c747b3418d846e0baa0c0c1630776063207bc5d71489022e0458028815728b41d98a32811702ac62e80f7014e022c6cc81db03c6081c69181b30386060467d951529f2367428a8f95067228c20e1c08b1b3203dc05380ab040e348ca798cb50716070a103c3df03b6078c1e595c30799070e0558c5d01ee029c1ef81db03c6348c0d983408157022c6cc8beb015503de0458d99015653b461340ab815603dc6138291009503de0458d99015603dc3aa8c81056633ec1ef820706460f3c62e81af0385081e640808b1b3253cc65a82b10c0200dc10d8803104253cc65a82b100e2336c1278be0815703dc64082b319f600dc30083df07c6348c14981c30bf20c74163821b0ffe208c936808707160a5c05592d70b9a35f46b182070d2a142429e80f309d10a4e1498c81056633ec691808b1b3203dc30180370c020f8c613804b28ba32d41c582af015635f434a850d0d9d0a4e64082b319f6348c18e80f7006e18040458d9907c61cac3a981c3184e012ca2e82a5196a20141c582af107202ac1e28d7d02fa040c2869230838711ec6c640f79b3a32041598cfb064a022c6cc807107be0f8c07b81c3184e517465a82911a460e2c181429187be53c20e1c08b1b320f7c14884fb1b1a070c1c78d2283870acc67d803707be0f8c0e187ff24da0a4c2fcccb52a3a11946b1429380e2) (q (ReplayFast.packedGroup 6 0x16363e380e88af35234449456f88864aea2acc0b10fed151e2818fd08a6336c4ad58fd08a0f36c483e45038a063a7415e90788a070a9c1588eb289a707943c9449fa04a40442309032891f1804a94448d8dca0d7a245c16f074912168c584232339108677f8421085a47a2241c59d0b36134a240c4b703f64f2a1fbc8bb240646dc22f8ef087e70cdc19a8fa084a351c412891b708d63bc21f8c59110a20f3a1dad573076a46dc2348ef087df119478c43d7866e474a1dac46108f63c0a12bc2651c490946231847d1e05086e3728748831343a423190fc8303185cac240cb9f2a474c7d084f72429007e3c0875c8037095c12840158aaa39e2006c01b12ca005449788e5018e3ccc1da8551031225740fd80cb07ee253c6be821b097e07840ec81e7129616b444b87cd003e00344a88589120602c40c0401f87e20fcc436400d803625944ae8551019607ec2d6889510f20fd424084ed1126217c1f783f312b2163400681b3090604443c085030a6213244aa400d8b1a17a400f85db001a06bc1eb893924c60f12241c01b12ca1e7c3ae864f124602cc653448189da15441f883f30d4a1cf43ab85070a9e044460043f78312257447280cb03f6005449783f107e6248c6c180b3178635d43e3828910c625147218dd483130ed400d896507ee06244a743b59e6600541f88d83160d060624180e882cf06bc28a40cb894e12c410d894e8037006c32a89228037059c00d84a7043615ba00dc16712ba15ac3cc801b1206032c00a892f030236244ac83b50902224444988631146390c39b894f075e12fc6be88e51296031492281fb014e497c241c06911ed0ed61f8821b2932253a10dc3ef07e22fea0c0c72b02ce086c299858b12ba15ac3cc80cb0902224c1da88a302221cdc39888f712720604623448182ce48a44ae43b582ce25742b5879901960fcc44988a32aee1cc210dc95902ce25742b58799019616ac44988a30e6e0fcc1f88851076a25120c0c32d18d636720b3c01b12063b344ac81fd02ce16144a883f7129e110c2e0821a82cf006c62a890281970fc41f987131cb5006e47283f307e2059c00d83f7129e12044288945002a24bc065864f0aea07cc05884ad03021f9c3f688630f9a21845b880e9090a018421295951295059e00d864f0aea0fc41f9895d0f3207d447280b1096e37fc2028945112621443f48f0e8037059c4ae81f50f3215d40be872b003600341f883f311ca02ec25b88b5080a164444988510fd206044a2448192b215d400a892f08864aec44488691c8612b4472416782fa006c00683f102ce02ec8dd416787ee253c0be801b001a0fc426188e50176252c05888b502ce110c4ac85771f3a25421fbc3ef07e2199c260849e84370fc44a583f5236d070e10d81c287db0d4c12443e5827a0f6c3fa944c87274d342ac42cd9d863c8a0c2d3931f2100563348dd1129e23941f883f3002a2514428895908863ccc2a3816787e23c0a00ac18512ba23946e8894f095a059c4b28f0b0986252c00a89031d9a25642218f330a8e0fbc1f88efb1dd6108c78340158986252c4728015003600341f7817d016202ec47b807b00d236f20b3c167030a25744728dd1129e006c00683f10e26315448180bb03e602c42ba83bb03023c143f38443105e3444a1d895882cf06144ae88e51ba2253c0c489651d96059a0c4c8e5095a006c00683f11e16161c2bc85830986240c05d895912a2252c058844307ea3baa0b3c55107b237444a780c90b3e0fbc1f883f30e26059c4818163077606043f3882f11061ee438a813712b234442a787810a62255409f88f682cf1c4c2a883d90f4e37444a784ad0192167c46c83ef07e63b342c2895912a2110c38a81671112223444187f310c221a44638137091a123c3b586130cbe0f9432785cf0986252c29583fd12a906164728dd1129e12b42f485db07de0fc41f981fb07261544166895910a225141f6818912ca1e64389840511261fa4451818509160fdc4b08181120615fc4a886c70d561cc423191b2830302c40c043f79ba2253c1c9855111ca12b40fd818912ca1e64202889311460fcc1f882cd12b221441fb8944830b0e4c2a888e51ba2253c25681fb031225943cc84051126228c44883f307e20b344ac8851128a167ca5b818512c20fde3d183f70e261cdc1dac3b5127106161f783f30db61b6449f818512a906261f983f1059a2564428894507b2168c1c9855111ca07ec6e8894f095a03242cf83e30f3e3d9438d857d12061e4c4a880b102c612044b0879b0312045c47b4481abd21b8c49f895502824f221f6c3930aa223940fd8dd1129e12b406483ed0ed6123c43193c687db23946e8894f095a0e4c2a880c903f61dbc24084830c9e0b344ac801b001a0fc41f9840511261fa41f689651eca02ec78143ed87e60fc442889450aa2060448183ed0eee4cea240cdd1129e239406484ad03f60e4c2a8876f059a256446c83f107e602c448189210afe0fb44b289510e1e1ddc3cc84051122224c43188a31abe123c309865f07ca0fde327933a87cb0f941f883f309021cc41fa83f709ea1aac35487fd114e18ac8fc42cd8726154447281fb1ba2253c25680c908860b34327876f0a8e120a3b7c85d10c2218c44b8c53091d0b366e8894f08860e4c2a888e503f612b406483f11e663d9c20288911126) (ReplayFast.packedGroup 6 0x25344a7893d0cc20594488833d0412082c1294187830e256a0e9c20904160a020c3c1fb11ee0ebc481894d030e250c439891f12ae526c8a08891112e205c3e682d90572525a0c3c9030cc2253c3cc81fb0b32031c1ee820f041608340c38911044e23348209047071a074a0c3c79903f61cac0c389310809061e104820b112e1f347f392b882cb240c1ee820f041617344a2895312be1b6497b94da82bf23940b2820d0412057c00c800b0172156478888fd11be061c9fe455982be006400580b9030e1e9c47b820f0bce08343a1875908a616fc3d581d5075a15644718903041a02cc74d82891285156648183dd11be23f449480c70ab1057e2dc815e8ab31dd42ac418782be006400580b9030e16e626182f380260824105800b2b19061e104820d1a22247a0afc15f05e6238a0afc9030b72031c49788f7075e083c1048019041a002c05c88e711f6244c48581f3015e03b43e387c9102e1fa416c8289121e57540af890d1cde061c75248e78412082c6c345b9925e08241058d8711b90596472816485e7240c179891082cb24d43d385eb002617742f181650d921b3c1f284c30b7214245e2841d0871206e14087e18026002c03d43e58016004c104820b00f63b0a0b2c20f002608242f1881b0fc2130c9a18419078a35b40b28d6b0846239c4b589050aea02c416641658412083c40d80130bc61f8426184191ada0f149a181651ad6108c473896712d62414358956e82cb083c10485510026178c20c8d6d00160f1447b83af120617ac00e85150aee13ac4758e3b018e01ec0df842512d224144a088f90b3605940f983e491d7240c46d88e911de23ac432c8650add3b0e6c38281122124e6104820b12722442472c209041a48cc48f936511c93a5626e81270a25362e02e8d8a8c9b35ec0da40a3814619341504e87aa0a115432487609cfb1afc739c6b90b91396e80583271fb9395606980209c53196432b8db10fe91cd60fd87348913012407292f9091135862948e3b0dce0c3a17cc2ab05f23582467c7a3050a53b4625867b0cbf1e1c3bd87048c6b142c980458d819204fc03483fd0b1918ce2bb85bd03ae054a2e1c6350b8618ca30cc6192421137e26f865e801b00344674821801a208267dc00d19f532ee0068cba9ab300346ac4dff801a50f2397c00d0e5d03c600680f088bb003422e4b4f801a2d3a38fc00d0e3d172600685c882eb00340ba4dd5801a4e32543c00d150d3746006934e82d700340b54dbd801a573a6d8c00d2ba13676006939c8fbf00343ef466b801a19aa6c4c00d2955360e00692969afb00349754d7b801a50726bbc00d2661357e006931e91a7003446948c9801a23226a5c00d258106f600681bc818700340614d43801a496a69bc00d24b9008600680208bdb00342f64d119a220a9c9de4d119f7a0aac73e4d0b9caa3a1a67bc69d0a7e13aa5d4cba91f8d329e09a83ce98a71b8c40644d383c6134a337c5d90cdd15be2af856e988f0ebc6a54207a9da081a607c5a5181d300638d8f20811b00dc04648cd85e6574a43ec17311991f0630e87c0831b19a40c646018c0221f25fdc27926c51f662d087d897df1b7cadf411f823e34da5d8c11f17dd2dc608f8d7a92ef047c6bb4965801a0b44481932a8007166c001496183f6497a337c5e10cdd25760fa8d0a8ba71e642e948278782209a182c799060919fe25c9190885309b433f42538852094a4acc371176125569a8915a90570ddc41549318ad6258a493c90312620a2448b48f79206083449388f7123e0a24839892d920624b448f492791ee247c1d8893491ef083c10688f72642250a48cce91055e39ba40dc01d001604aa3bac20f0416206c48c85cd0ee9206e09e88f28eeb249c09f88f2868b1e849e841d3903a206c0e983450ee9254605a8e94925b0bc447148f79206247c47b8289125a08344bb8951212923de47b894292a30834104891f125a240c1448fb9057e193c83e48f791ee083c10683a502de4d0a47bc92d11ee247a496c963123e083c10683c3125a122c480494f8e1e1c44389844492971e9c4244945841e082c1bd848c927f256c0fc88f49273361c497c013001601e2496c91f12c60ee44a1492389d2032a481c92d1173082c1068b6089bf137c45c45598b3605940f98558830f0c8c0c348f78412083447b89031cea0aac7dc4903854e0af474a48f784120834a3148e592ee429a439c17b10e50bb633682ec91b307f42c281b490f71fd438484918dca0df21fec3fd10c621ec248877327a9233618383ac918f19d433b95d8917707640f08587079206da44dc6010bea3f52446c6e10c452226444902f21fe11648754889a1f6441423090e690f348f487043bb87762cea439c20f041a1c9c1d6486d83ea15b425b80b124bd21a675790e508fa4402430c1511c0d217e42f8e1f0856461242fc425084638a242ec5fd07f120be3d1933a8fef031c17880ee8feb1e8c381465f8dba197a3f6c7a30e090cf606484b126160cf23f3c0af05123a423b7c7830ebd1dae3cc934a8e93447443990fe8e7b1e043af4737919a4932398cd432326461c23091a48d5312dc0fd94db0166225c3e68bc28cbf132428f401589560052315d2630501184e0fc93e28bd3055c33d45178b12145a2edc79b19ed16ae73985aa8b9f0dcc1bc8b388b5741c47e482b11d4d)))) (q (q (ReplayFast.packedGroup 6 0x9e321829f01464daa001cd41000611c417d40038b4e16941308003083e2d8c6ab8d091b2d000e6a08261004e07b40f581dd03ca0e246bc84371aae365c67785f500063604048915d09ee326441f884124ca212c12e821504aa321462e8d1304be4bbc1b8818084bb09746d04091812236446308bcb18560c160d680be84bb350427a85f51932211c42187d711420c12001c38904c235e46cb84371aae2f1c6a08061004e02446c885a10b4a168c2638c03197231046d08c6119fe00d42808c9904ba1a2c41f884710864b9c41187d711421bd40018cd10f5e51dc09e81f1177e17440ad4389993e35e2182cd410a0200d40888027012236442d085a3098e4a3cacf85150b1d09766a080911b22300c6208da104ba33fa12acd41004e095418b42fb85f630aa130cc3117ea33d464282611b2d0bee2d185a708b218a2130c02719de09b431385f7174109762fe8534842f08c42eb92d0804f33d412e8cff004e31840808305012236440d782171a05009e0138da106763212013c38d190a0bec18280911b221d5c2dc8d9719de085434b83e50ab231646018c5d1386575c01386f309da09845f48bdf0bea096c1c442619b2e098430945b984ba33fa1f2c38d05f632146a08c5d0b72365a1c6cd9707ca30b41c645b988622fd21c6c38d1a810f966a08d97071a107c68483e4871b08546cb82550b7208442ac80911b22300c6c084f7071a0e2a2dcc5eb0609156618280911b2231646304389a84e0fe2182c30519ea02446c885590a1e349c1c48c848ab309740488d910b7215645e58c6119fe1fc46154559866a349a1c4c33518c10c166d08d2719ea0cdc642425d84ba0c8418f831d060a33d46484305812236442d085a319ea31845e5850f168e301a12ec55903da07ac0ee81e504ba344a17dc559071109762df82fb04ba53542df82fb03d61e241828215044a0d941be85bf012236446018d97049a2fd4309c6130bea3502309cd4119de10c44e88c9311510c166cb832705f62ffc309824d04ee3284675830525a230e431b8d4e85f30b4c17c463781ba1f0c2328c62860b17bc30283051a9e10c493782d308c6318a309c32705f64b4c9ba8d4f187211f418245eb812236443ab85a10b4606c42c845bf9a4e16fc63045e7800a50ca2dfc0911b2231642dc83251b4116e667a8c848ab333d42ac458da2764a322acc58d0ab116c601d8cec8b1b16c4642832906ce02446c8858d0eae349a2c6c0911b2216342878c608b630cbc642458d8efa1e2438586ca8ab336841988c848a6b0c9c5f64027804e00d40158bd2804f313c0138be88a3f29a41b98a06889300ec0954445802e13aa1f2c6fb1aad0e4e0198e30871b30ac64282bd19bd0e260f681eb03ba0794689433d827e184a182cd07064e36b212eccff06463212048c4490b4e168c048844f1acd02460488c7f04ba19046b34205800a20ea048c25d0c82359c2348c2b08c20fac12e8d970c86177c2f285a50b4632b466782050122327c1828343000a008c01f8039008213ac95f8c6117d231dc69d8d2f00921ea42d8430588c209743218cad040a333c0f693530bbe17942f38d770b4216942d1841f068602f4275800f1a7614d41828d4f042a0b4c58f856b16410c161f58d9719de177c31b85f30d121ff4453862f049a099c12d8cf5048e3eb212ec77d0bae179c2f285c884a713a434a87170ebd08260fb858c83eb1e646a441d38dba147a0c3c7150956220c448922882cb001c9744163900602020afcd61028a14aa00cc56b0abe2d42009c935003207d40b288f7041e00740098209041a002c03c892d02c6057c46e88f1122a074c1bb83871f91057e0af825d070e061a00cc0190cce1e8c15c83e483eb0064104820b04a61e8c16c881a830f240c10782090416061c0fa82d31f52416c192905485e711fc87742539f5e094c00c8667041e082410585cd05e612fc16c82810ef21e9c0309133127e079c25183fb12be254c40988f485b3199c15cc4bf0d01094e1b38ab0844f0cec7ac41f5841e082410690811f6e0c94845415f841e0824105815e83a744640348325067641bc7a2812b026206ac2768ea505620e2c85a4163841e08240b14187841e08248678fc9064a42c20b2c0190cce23dc2f58939030e4b3c2ee81650d91061e00c866703a6535c25f87e082cb1d2c33d40b983f603b200cc0190172238a0b1cdd9289237f20afd0471f4e0c9482940b9895a2532057cf571e8a0c94795401991c600640b2815f12b624040fd89030172058c0578bc30f9a225c7c8896312861c7422240b98172247a0b1c91b10e624a205cc1fb11ee0ebc48180af07262f0a00cc16502be23dc481820f003a082400c820d001602e40b1818711b623b446f83051cda0a2447787551ae223840958f2906763d0a0c3c90305e2247a0b1c18702ca057c47b83af1206236c47488ed11be07d40b1828905b2207440c889910624ed43b385b2830f05940af8903030e25b44958909051207cc05782d9273e2f0a0c3c01902ca002c05c83891206089c0c388ff124e245c0578d74844f240c10689070fce24920c3c18711fa0074005812b11e604547a8418792060a240598d7482cb24b40af88e302ca23dc1d78903129a258c1e48943123e0a2443582d9088220644908831270e255a0b2c903030e256c2cc81fb0f32) (ReplayFast.packedGroup 6 0x30445d940b18ce106215fc2bb09920224140858701810aee473890d057e022415d9002836f07840ec81b68577239c48686691c5a0aec33b84c901120f8c47b80bd017e001401f836b28160a9431095e326a2035426086430ffe24ac0b7849f034e07b429395bd0a2a244a1b5c08905523efc47382bb017e19dc486866911ee1ffc0b7838d06d6168c30f8d7686d7132492742bb91ce243415f84c911ce022448686691c5a161c15d8ddf1ff63ffc803802b0bea09cc2448ffd2bc650d493c9351053654142368257017a14cc8028603007e54048058f312002140442e80f90f660daa15dc0890992161c15d890c8b0f378c2c38de1086640522c3c42d085e379a264c8dd0f82161c20f80890992377c7fd8fab121e401a264c8fd11ee24341f180890cd21f049f6927f03b2239c6578b610ffe161c6c382810cee02fc1a181e1071a38b405e803f036e49646bb85a312421624375863714de29ac5388a6d0992110c8114929834e066c0f647c18f822372492d1ef05ea217a3e0c0892006161c15487c10879244e2d1880b0b151f0648680890f820b7c7df47c191fa239c48686691c5a02f401f80bf097e4cb43108caf0cee130c002834301120f8c47b93530c861ffc495816f071a35dc3e0936b0a3213a40658b8d172215ac81947c182de069c0f687c10a4a202c58948fd8b0e10fa475cb91078628da46ec08911d6400a42fc9850786272a2c3c8e7121a0afe3348e2d25050aeea02924e84af501432d4089857e0aec044919e838705340f640c194d20bd44de408991fa239c04b87ff0c860aec48682d101824a0c12b892524fe02fc1a192b303c2076401f81b70fb6070c82e91851c3e46247ba8cc5011223720e1c64324fe07840ec81b70fb64fb415d81c3083e217c262892f0b0e319c02c47db8c061f6a0e1d27f03c24fb415d8257125a131433b866903c20e3432188f7122624a40e1830f0cb617b437685a2925319dc33481e1071a0f8c2ea8929074207bc18786ef256210f2492c2bb124a4602495c60311de196a492c8fd0576239c04b9283124a24aa497d18d08623882495c8fd11ce030433b87ff121a19a432183e311ee24ac32d85a30c3e17b42d0893b017d24ae30185d911fa243415d88e7012e030494182570cee19a41f18343256600fc49587fe925b130c0fe81b70b0a506c5ba492b92520e840f78359061d24a60e18912818323f447387ff121a19a432194050d021de43bb87a3018249fc0f081e70752196c95985d900720a041a18bd5061d030648688fd11ce0aec1319195018245fc70f891781ca10fc4de40c1a80a190c32d87ff0cd21a0447b891704c6465404b80c10c064acc01f941b1ef2468419d8316924f453c19d8f6884c700e495940c1849a098c1338257229600e4029828d24820302477c6590f3e1a2439d88ee924b3894218919c919b23348cb425d9b62097248fc7470b71244ea0d831692230d3c461490d92260b0c488890d206d246e12585a702de51b248bc5d50bbe17840068a44922b4a4ca2d490f808e1844139802b0bea243a488c91305522434488945d1f7d244e4869002922324346a9490fa4de18bc17892f8921b239c47e945d057e0aec8cf48fd857623f2485c34b2a19242625c8b36920f0ccc805490586ee53da480d1ad075523fe3d194c10d0123f6153909091f34b945be48f58f464b6c10d88f384c2092a478c095017923be13085ec91db203438486031b6123ae161903691d30cac95048e7a05a3482472c1010041150e2a18ba891c7238c4728973023a25ba472c1170236260a471c97b136e04544c448e1865e0ccc7ec48df8f0a15322a1c33b0a8523762ff803317e1236e321956291a74e440538d111f9e0ac483b48cd86763dda463c33b2341230e2d0830e9167563c4de48a18e3e1532439cfd11ea20c8c85b486b91aa4dac5fe4847866a0cdc7ab48439a660cec418c323227d208e0bb817382e6008240dc6f517b609c445988199096170a293c52727dd117e75590e708be4392409d0f72b5e37e2401d4451f211ff67af83a68fe3070c72d8f308e330d2c28a810d061d0996108871904ca099c72847e9872a23523f3c49326591f8602d805703d91f5e08686a104551ebe218826d062d139628584e48f5722ac01b884527151ea6a4e814309d51e4e2fe933e8f1b14043d792cd10b91e263c4878d1f3213ec7c0478d89de13c47c347899f0a3e8a3bec7430cb51dd604f81ec8ecf0ceca6447199fb2448c1368e0c8e2b07b40b582148e1b509442846fb886e14ba001c0031b151b7600194188c33000c30c464d80061932344c003118d128600184a08d07000c5114637800631ea314c0031a8d0e7e001839e8c27000c51545eb80061e32189c0030625071600181c48b8b000c2e245d18006356a04ac003012916fe00195de8b73000caec45a780063d722d2c0032bd1168e001870c8b43000c9ee458f800651822acc00328d514d60018d828217000c08543e5800635ea1c6c00327bd0e2600192ec85c7000c17142fb80061c6213ac00311a50986001930484bf000c461425d8006352a12ac00325290856001868281fb000c07e41ef80061e4a0f6c00303dd07ae1b3827504de382a0f2c0032bbe4e8a0eec00303261a0a0c0d279282905fe0018d8b0831048e74582791b71024607a817f0245)) (q (ReplayFast.packedGroup 6 0x19dc0f78db124a1095e302864304ad1d96334862d01121814931803d050608dc11d800717d60b041f1806f008e23dc9278657280a1e7c4778dbd018635dc3af8c2f15221d9403985328ecb0f8c2df82df197a0e3469592510eca397476a8b81098a0ce42c18b3c8c5b0b04161806f011209dc13e84c91dee3c9445d84311b891326044827707c6181493180090cd22d8493f86431052078432d879f1222168a037c08925a253b462585d7031e0afc118806f123a52c4264894529ee1bd48d482ad212d132615482c30c5a42b2037c08925a2175c15f823129da09dc13e893d128a217c264806f121e24d249ec2a9058653f449e4969925e493a293c3711419017602e852692cf3b5c155908c92c73b941559092924b3b64155908e80df24d442f8925086201ba4afcbe519521f0c694495b805617d4a9849538cb61c5c2f6494f924a0b1477284311dad24968d38431230d01ce0398a06903736c438247bd816a02cc4c345219d8a3b947748ed71dbe13d440d42fd9e3214847784123a4d63b42023c089008e4b4c10f928d0c0a253a037c2ad2125011e02382fd00de048c0448283007a498c3038605127e233c46e8952808f0bf4023806f0246022447b8283124a00f443388cf24c6175c0c787bd11d10bf6023806f011223dc96894ed1896175c0c7895b046224bc33d893f123a1ddca1f895327f20bf24adc12301120104a634957a98252c24a9c94d0e1253da4a6d597229101be0238123083e022413e894d129e18149318007124a516c0374925924a49fa4a6c08904fa0104a7692b3129925463af87810c46030a4a1c6830c52196a17ec2f1160a0ee458b406f92860bf4170806f0556424c487908c929f048c20f848991762504244806f058a469c4879186929b048c20f893d099224d442f890f128b424c15691a6927b0aa41619045215a37ec487909c926b38ac1568df290bf42341569186808f048c04488f7008e00f413e92630bae18140c780bf10ce233c47487bd0146217a3dec2eb1bfe079c04d93830545011e1268123083e0a0c02387bd017e24f443347bd808e0224091841f27da1ef4433927b1269250671582c51b711ef60208ea0808f0224091841f0c0a53b4931800700462504a2d894305c20bf402380b300df3b944878ed6808f011c03787bd24ca25141698951130925164c08cc5016a3b924a1c2a905823a2474f8db3121e3a5a4a0c12316c20f8c044860524c6002400381230c8632f412b865b0cee19d493f85a303c2244648892fe927324e476e493d814624d63e088bb85860b046e28f251d1e243c77b47b3869a0252264d043055a4182244ce8b058a41821cfc8bb21210bf682182ab1d150b866f982ab1b7109c693d82508247048c52d8123091202241708867043a4a34021867d267612fc3d1927b070e233ca1f8271016624d2138c2c305821324792827113e10b86044937502470bf4244808904ee09e40918867119e0b8405188b5073e070426487b312790e7e112807127b6065c0d185d50bae063c3f0824b053e3f0c33d839f0eee0ea249fc65f29610b86244808904ee048c4678867046e0b84474493d9ef6054471544c985860b0473481511b89048e49e80890c0a09dc13c848902462fac93182ab0582001ca2d85330992070249ec0890c0a09e417e8489044a01c447b823b124a2084334893d280a1e7c06184bf185e127a49ec48905fa022411d88f70c0a249461188209273038c06e8e22925b55340728dc30dea371a492c1e103b22fac0d942fd85fa296c17e8489125a219c99d867d0f3e12fc492927b0f8124d63d98ee6925b022417e937487db187c1f642fd89120bf4433892d0146022413b88f710bf24bc42f87c0925f1e7c33d818f02ae357c35c865e925b122417e886705c208dc0448277119e23a6a58925091bb0b0416188dd1e4e0cb459c42fd85fa24b4091c48901122fac3029263000e516c13b853311d208940918e5f02a20702474c2a9058223a472b42fd81121814931800917d609e4112807111ee08ec11b8669125e24e449a82ab05fa196c12e80b312f90bf62f286430c7e0c3c2648df3074e420c06e82fc926b19a411b823b01122fac3028489044a01c447b81231cbe054449e89350cb524f60448beb1cbe181493180090bca0c3c75e8319140124e60448277229124c609180e51db924be3348237047602243029263000e2fac13c8277049a1224112807111ee0aa4160892f1262195c49ac25d24a124c632d86431cae36cc0a88a10925f0b0433480890c0a1224112807111ee14cc7688db71d8e0b7c3218cbd0bea208432d82570b46247c25f86e70d324cb45c08ec92a4622a2496c0b3016a261242fc85f05e22c5c1e18a2891bb0b0c1608b28919f237416182c11da514ce29982a905823a4a244c08925a6022413b827909120afc96885d7046224744678905838250fc4828b1a857f022402082be922705447cf490d92fa0dc41788afe91fb089403885a106b2239e34185ec857f0afc59548dd9d8a0b148a648bb85563b823e0d2c30f670b1498345878246054472f45339d8a0aac84244c99be605447a0449fa65a10f2244d4ed01110dae112807103da350c2d342bf831e4b4215dc011150d022646e84c911ce022448682bb27da4fac4d882bf098a02f405f8b6124fe001401f82810ffe) (q (ReplayFast.packedGroup 6 0x30bc37585ec87370724436406f837e19a41688903004601bc01e827904fa161c6ff927f03ce0f349c1803d24c609f47424393a59e146214dcd331086531481c406f80460f341ce839b05320a6c1ca83d500de06fc33482d112060f8c1c993ed24fe09fc0ec81e701a2149ca0f807b26761a044878009007619343ed87bb19e213142ec862d2b0223644918b748727008c1e6829b00de06fc334823b046e08e441b941f072623a428e4393a83e0e4a244c0cb16e90e4e168890311da494424441c38a023c72037c1bf00ee01bc959924a821f08ec2f6406f80de09fc11b86430cb6180c3848e8480df06fc334807700460f3414c8a87072a0f54037809f0c9e259c20f8061049a0ebc1b3827b27da49fc0ec81e70a4e043c34081c3094e180c94181b5072613b426e8457016639fc7788843062d115e4e589c5138e1c444b443938aa249fc0628023075e12a4379845701663a347328f191d823c743088e7f064a0e4a254c023075e12a44c08983166225ec5c84983a3be260c59b93c51419260e05989609303283c59c8d45171d12a601183af08af12a44e0406f8c8606fc03b807507c6008c22b827f046e0b7c1ea83cd034201bc1544457837e01dc33482d11206008c13d93ed24fe20a46ff83d5183a033408181af294a115c1da45278ef21e8c61f44a9938e25e44e589b303f212a20dfc1bf0046149c3cf933b0c0a190c16889030cd20f8c3a181ef1b6223743ac809f29da0e04141823b05be208409ac5bf026a182c1da497ba3c22e3239ac1fb0e6a1db44684527804606fc2c38526928307eca3a45878cd20b4448183e329621e8c30286431b6207bc1ce83cc8a4f161c0df802312824cec3d383cd072a0a6c2938283285e08944a2896da4a2048c4b6496f825a4b424b6d251137a4b7c4b64587837e19a44b78587296125be01183cd05360e540df8527050608dc92889410cfa12fc93d8945114925060df85878c0a1ed2293c277070249fc4a081e70c0a4eec1b242b396be149c5cb41c38f6a4cea0dfc281046e08ec14281bf0f3e4cec321825d070106fe1f18023079a0a0411b82df0cd20a141ce829b12de08e412682d112060e043d1876509761c0c6d885ef00460f541548a91079a0e741c08765072a070c2c38b2d1b5e0acc0df8d6b2a6235b24b7c281046e0a144b783808567210c15981be92e710f421f84bf265925be33482d112060f8ca5895e70c8612fc49584bb093d097633482d112060f8c32c825c838724940d28343038525b65ad8b7b16fa54fc503496992d225ae0fc8978830f15ac0c34969937e271c7b689ca92cf1e9c261868092c700f413c8c5b05cd256e96c938f0445244e65d865e855b24c448982c5055a3a72392c7250bd9253e1f186192561244e3848cab141e244c726412382460b1470d494580824aca4a0c2d1120655b446e8157179a0d9249ec4f70a023c5249ace611cd613d473147518ea207ba498cecf058a45d2492c39b03320f4248ec50109fe4732488d08705563b3a487c6190831237637686e90bd9233e38f88c582ea153245dc45d26d1219e3ce82d112061bfc0e28cba90bf0d0c05e814d0129192632481ee8f834e249fb47658dfe1c040f746858d0a0af486046859fda3fd42118fee8c5b3bf415e858fa06a4044211901c85fb0bf415e8de5206a10c48084587883e07bc3718a9102d114ce1e281bf086235aa290c82905cd140e168890304f60e0417386ed0dd2132632185ec89133fcc15e8ece873f005c0a642e19f820aac74142c38a0639fc1558fbe85831d641ea42bf9ff20a9c845406f853201ba159c0dd1a1501be168890307c60a8c69b806e8553163c0d081950385027e1cd8089813e32f2037c39b03d9011e3a1874f03dd008e023802314b5011e03780890046011c47b82a905664fb4160927f018205a402c85d5255e0b0a159c2a900de0224011804705660afc4a0894f01810b0601e9273031e37fc008807c8553008c044928d0552008c02380c0855301bc044802325a60b0212bc6050cb501be04493750047008c037825710ce028c04482a9007a09f493188cf0c0e063c3e094b111b90aa6154825700de0b04161c94f12810b0616182c11dee37142188f248553008c037825710ce028c04482a904fa0b82154c02300de095c43380a301120aa413b82e18f82095c02388f712d10aa612b806f0911095e011806f01121814931800728b60e7c037802301121814931800728b60aa41608e9c804701bc011933b0f46095c9dc88ce84af008c99d87a70cfa0224023827727da1312011c0890c0a498c01e82571cce01bc044860524c600f42648283046e08940118beb04ae0934023852126a214cc4b3896305c2578c2fa892500e654c437980dd0b0e2312290c06f011218149318007007a1324141823b0cd208dc1128beb04ae0f8c126804711ee190c65e85ed0e421484316867703de30bc6d88a9100e645148a58e15228603744ad462dabce2912290c6850cd20f8c72f8ec50c5a19dc34485bf0a420ccc774462dabce24c44be4257858601bc160808904ae3bdc31688cf008e23dc792933b125e1e8c92788dd0862181c3468dc484af02243029263007a18b416082a900de011c141876504ae4d44af18e9884af1814931803d024619a414182370476001c1f188f70c8632f42f6872104ae) (ReplayFast.packedGroup 6 0x334060806f25064a34736426f80de19a44b3809f072a2d8406082d11206008c5fb826f04ea09041e682ad0046193c34283af070e16aca1f82f50e710ab63d185270b4909d603780c1013e2d84633930884df027c9a980cd25060306137806f0182027c9a8826f16c2578c0b4426f84ea027c9a8806f00460ebc3348967072a09bc37287a30b4a4cec340870f0e86129c34283cd26fe202c0fd845684df01bc3348967013e0e54137933b0f3e1a1433e856b0caa1ddc253935304ea4d4401182bf10fa0e1c1ea82bb12ca1ccc73692d500860ab2399c02325a606c485582a7207509be13a802304de147633482d112060f8c26ec6570f3e19643a1836f91ba07ba137c06f0cd2259c04f839526a6079c0ec81e104ea2d84011836f070e0f3424487fd06b20b8c33b9375013e4d4403788d304de265a244c78107320d821caca7305ea271a1b7c66912ce01bc9a486850c9e008c1d7838704de1ce453942bf80460ebc26e892285770f3418487fc8493015c1244275813e01bc0118b6126a6015c12485d50bbe09d43d189410efa4cea13ac09f00de2d849a980570492187c2f085d500460e1415d83cd013e2d84168890307c6008c497874304e90aee037836f070a027c5b0935300ae09242ea82bb043e16aa15dc06f0cd2027c5b0935300ae092430f85a30d0a0dbc1c285e10baa4abc1378a5f0d920afc3568a748247003c15d41199ff23f6c1938f2e813f048c244809f26761e8c3bc866900de0464399809f0912048c987924a823319a41f18023070a0dbc28e9327007a046417581d90db9048e091809f26761e8c3bc866900de0e54399c2eb03ce2f521cac06f0246027c99d879f09121e9c3bc867d07c6008c16f8733018205a4a818a91072a22d2399c2df013e4cec3cf812309121e9c3bc867d07c6008c25f843d24f622d499683958296346c0d483948247122404f933b0f4601bc091468594ee0bd44e541238cfa0e141b78123018212fc93d88a48913008c04f933b0f3e249404b87a70ef219a4037928309124b4c05f93a7034a1a149f682eb1b0e23640f394848d0b027c99d879f0f4e01bc1f182df03da0d441378a7714e619542b5921a891301bc04f933b0f460e143cf87a725a609bc53b8a730caa1cca1cac55903da4bcc0ce88b4859b0df4a6042138f3a169204fc023013e1d0c3a7864300de084c65e800f0911084e0378023013e1d3c3a18659043e0b44481864307c619a40f788dd12820e1c3ec94050eaa1d641ca83c912820b4448183e30cd207bc46e925100de0e1c10f8a5f017e084c53989670982030404082cd05d603444878684859b47d433785e72a9d084e05f8a17016a15b4166409f8046190c03783cd073a196c33486050c06027c17a89b31396084c4d9897906e625541c389c90d5a3fe24aac7a30b4a0df43ecc01b04be09ba04fc023013e0f341ce864300de29dc32d86050cd2319c01183d507c625543d381fd12ce1f6434080c10102129c260817f28160af44ad86ef12c5256e037866912ce020432d80c10f4e29dc301802307aa0b44481837d11da256a4b1c99313e229bc1048a6a92b70df41b78e1d109238f45408a6292ab193c0378023075e29cc4aa87a30e7125560378a730cd2193c01183af12aa169439cca7514be1ce44f849558c9e01bc168890306fa23b439949418cd20b4448183e30f4636c40f7473380460ebc1b7899313e229d452f8a650e6620ac07288b089130b4448183e30cd2196424495da924729dc01183af14e6264c533856b11d307ec9be44dd85ea137246cc023075e29dc539899314ce25045354837819221b2337c261049112260f7826111ba092212ec62d0181057e3db815e80df008c244806f26761e7c1e6406f80de2d8411b823b04ba20dc4b1848926a60334168890300460f346de928324a216aa12ec48900de2d8411b823b26a6008c1e683cb0cae1d6412e866f2a65210e5c5855517191eee27e87888e331e2428092168cdf07640f08c5089bb272c4e389bb0e2625a2244c06f16c208ec9a981e10cd20b4448183e309121e7caea933b0b4235da244c06f26a6033424484dd12c637a226ec48900de2d8411b935303c24cec3bb83ad0f6e1e9c33494b1044a23a41c0828509ba25bc4b644dda6761de40378b6104764d4c0f3852d12aa10f2244c06f16c208dc11d8489106e258c9a9805703c219a4168890307c6137403d941f001216ac92887a30a4e230c1d644dd80de12244b19353019a01dc05e82c2891301bc5b0823704764d4c0f0935105a2240c26e95e3091218145f59263037e00241d6830f0f6e256c2f2866f0c9b032c2c3c16916e91226037935116c2578c11b823b26a603340f0866905a2240c1f1828507021e8c29383ad0eca1f5c46185a10012040405e87190c5a1222293c7811bde06fa26ec06f16c208dc11d935303c219a4168890307c613741428527037e0eb41c087a311860d0c161452789ba0a140378b61046e08ec301843d12aa140e25d838089bb01bc5b0823704764d4c0f082d1120618140df83ad24c60024611830e837f18fc09ac7210bd901be037879f267604d401187ff25e61d641da413580de1e7c99d8659037e1a34011806f05a2240c3cf933b0cb2190c33483e30e8607bc6d881bf0a06027c3ac8299250609fc11d81351aed0aee00282ba8953)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c8439241358b7216fc28a412582a20492060c46123fd01be67c929e8097095409a40238182070404081c10182008c037804b2a4a063a025c023018201bc0e0940f014e4a4c0c78c7d0095063e01c947d2526149ca0f406f80260aac3cf806f0cf6063c399815680df0aac3cf80130382030403780230eaa19643a186570e8a0af42e98157058a18b49b745d39b621c0a162c0550f3e0bf40f742c384fe014c39c42ab818201bc155924b04fa00f411185d312620b14a7b42ab8382030403782ab122a0b0a155c0c1007a174c302822304fa01bca7b87b5135e0aac4884745a81e030215ed4f305791ce613f870d901a1e2c47a45d384fa31a22d7c4591e090af615e82a719010af663682bd1811115e99987050dca092a162ccab058a115a293c83d07110ab639394ca85571bd485282ab1e3108c63418728838301bc52d82310382004c060806f004601dc03a867d2a4a15743d194b1086e35643c38783031e1df46af936904362fbc34a86970a520f541e687fd02d60afc051854f0b1622d2118c1570382306c0ab81c10cfa259c15641c18382008c118875505e3004c71441c182ae008c11887430e9e004c03781c10cb2195c17884ab81160dba0e0c157004608c43a187550eb21d3c00980c100c201bca7b81c10cb2195c4b3868125f6129c3cd947f28ee478c0458895022207bc45e85190da6237437b891d16b908c6037823114b50b8630186890d9d08c611887a30b5e19d40608c67281e004c037802300ee01d410d83d5079a05ac1ef852703de1b8c15f82c300460f341ef83d50146516c3218fc3002e05340f681a907690afe0d2885e855b129c15642318462129c0ab8967055b01bca7b82ad25f508c60ab89670c9e03040378023235a1a043bf8a5b29ee4bec03b81c10462503c13f8905057e0b840518974857f0f341ea945d017a069415f87fc85c3008c1d782e111a61a9425b85d313950bc60e0890d29ed08c6037815729ee259c97d80c114b6070403a80770d021dfc8d68013004653541ea83cd070205ac11884b709560bc416180a30c863f0c40789be85e351740d280bd0f660eb2103c5b928a9030606082070f3e19ec177c157031e004c39940c1840e19f4009806f01820bbc3d18d590cf6063c3339263000a0bc49b7841902d10bc63318667031e1e0c3d180131ab2130c3be802325a2498c00383cd0542114c45a87fd0e1a162a177c06f040e055c33d87a725f653dc33e84a7055b0704118d47f1126228c11882f1162e557c57d42319366557c4e540c1840e19f4037873904621e8c33d866301820bbc1568dd70e8a1262156c06f05de081c33e878f02d2003c24c40c1840e1e8c33d86630f06004c6ac867d00de0a040608ae5001e4dbc1508dd684631ce4103806f14b64dbc156823124950ab6037820702ae296c14082850e724dbc33d87770046375c4858f608463008c14082072a4a02fc0d282ad033219f403782312566177c0b48be10496555c0f6477d8cc622ea060c281050a03041254745800a003c15089e68e73081c298806f040e296c33e84bf2a4a008c9258281046202fc49285df034a1f843ec85a6873f003c1cf420780de081c52d42e19ae20b8437a85aa8d0b066404a84a10c7b001405e43958006107217ec61908361b9c6bb418b822a062a13ad32f0495081e009806f004609d45f58605040e498c00282fd0f3e1d0c1ca936f02d2186439c8d770836199c617439585fa195c01187430f3e09d43028beb040e004c037843f0cea07bc46e839500260bf432b82750c0a1e7c0118beb040e1d0c21f867503de23741cecdb107010bf6037802304ea1814931800728b600240028beb040e1a1400983cd05fa4dbc0b48c670cb606fc20d85e50ffa0c3c37786830f4e19dc97d8df509660aac6df42fd80460f3403782750c0a498c003945b000a1a1400982fd0506319c32d81bf049618f432087fd11fa1e8c33b94f719ae25d4a1f80b312590bf601183cd00de09d43029263000e516c0048beb040e004c633865b037e17943fe830f069e1a0c33b843e84eb01bc13a936f0d0a0bf213ac281044a01c4142868500de008c1ce879f0e8609d4130824b001e1d12170c2e1054e0af474f439d80460f34037828505021a1421f8677087a008ca8680c1073a0b0a342c06f004653b41408285044a01c43be879f0e8609d43428261034a06642d3477da9da0a041128071050a01bca2e802307aa0f340d28199055a1df49b781692bc6242c548950d075a052c8d6888b893607b23bed4ed0502089403882850efa12fc633891b0fb3555c250477da8ba46b43fe890b08751d465bf8b2d0d5a2df23a2d45b058516be3408ea30b5d1ce64878af908311cce5f78d5e8d0b51b4037802329da0a04142822500e20f543cf874304ea23ca28ec51d08790a7614e829f000e175c93145f1a7b61764443451daa7a4cb21cac28304c20e5222bcf190dea3c721cac285050618146ae42f58b724b52168c2150256179c15d42bfa056025215dc01701ad0ab6002947d0fc109d601187430e9e0302137c78107320d9212ec2610b4d0306112807106a60dec0ab81ee813f1d143a8407d8be207647e185df0b4d01be03780c1013e2d84137888b0cd2048c03e803905ee0972137c06f0182027c0118b6104ea09bc3cf851d0e86097a13ac09f26a6) (ReplayFast.packedGroup 6 0x1bf43d1813d17ee244209ec6fd0f46020417b84bf02ca04f433d8b0d04a104f609e86fd0f461c2c37292db04be006c36e82b514991b7637e82f70f4604f438586e50cea4b6c3c5801311da195c38480f71ec20f543db92490dba06a4289413d85ee19d40b28081097e1adc37e84c3094e01841b3899716c656b42a389ed14aa263c52583b503ee04f42a893ac8f971bfc341845c8dbb230c3e580090db92d8e3d180132972014c33783ed0c7e24ac38149978f460f8437285a5132e21ea37ed28d0dfa2d8c04082f70986129c0308b8d0036151ca004b8d87061bf65b1808105ee12fc2618437094e05940308e3b14a61bf401e8bf729522ac237ec6fd0a8e2602529c08105ee10dc71d84bf0986129c0b2806106ce4a3437ec6fd2b4a43a475986b708fa445a37ec0230dfa295c4f68a5528e6294a5c5d0c31d4e119485f4b63a61e020417b84bf02ca2d8c35b90a713020e1c95e4b8193e62a8ca398aa696c74c3c1c38b630046260451d4b638a8e26048634ae795ce26942588ad896bf075c0d94209895e0822410c8b910412d7645c8cfa93cf008c8eb480f8046498222dc4a708b51df640789e685bf19943be407d85be01f23c6c0350f1902460168090968f15fc74a4b2ba96637fa2fcc0230bf12ca60118a4c919322e446442cf80460b3a4e0c69f13810236011808c964301dc03a89d1802600824bac6590cae004c2f64261844a09821a0c64118250a9e1a08e3a84030a9c100492d9e563cfc1588e5885ef059494182f68107008c04142f785ee004c33e89d105ee004c496867c85ef0e1c0b282f70cce19a45868a5b08bd0bde33e8bf702ca020400986810f3e1e8c21c82f700aa01e401d897518ce18c432081cf09a2196cad3812d238629b24bac97508be008c4c04a47a2ae459422c9168946f28dc2b88a469483290c51b8a40963f0cd419b8f728593008c16490d89637035c0f6483b807220ec03c49819302293258bd1cd23a613fc7c14b138a2a14642bf84ea961f445c874847d1d65062e0f8818a960b11e48824affa3be1e645cd4ab986c255fc6a1435d9572392a155c2ab04160d722d7c45b23e63c3423291be88b7116c2d747bb940e045451a44f389e61eec8e54a6594ca4312572c00f048d2b567f8838b22a5228635b8bb7002e4a423e1d0a91c9e48848e9906b0f86446231ac54f0c6a2282558d57f1b392a061bb8b8e94cf2cbc9f08afa94cb433423790be94c745dc767917922e63fcc8af85f3005e54d2084c10903d916e604585b882ef005c0bb8d0094773b3c9629156946f15cc2ba8bbc935b26b478b920708e247321ddc3bb164d0ece1d98c888adf2cec2b78b34945734dc29648bf8d6e0ed22a0c541117e14624b6c56b12d91cce3cf8d590cf6198c3994719a42e1c648e48788920b241428c4a29821618da4b6c799264648a22d7c96d25c216ba49fd337158d197e32c879f1aee030c61742fb8cbe2ac417d8a2914350bee558879f2a4a0bea32fc79f0d02197c33e42fba952356449f82fb197528a611280710f3e196432b88ef1035197e332865f1b7a1d5447b4a239abe07ba50dc27f1433503c14149038f3e0894038820b120512a625481ee942319644e2c79f1389283e3d18d588a8704442a149f79cf22ad24f3d571159127465f78724939727dc56a8aad15a620ac54e49c5811627124e4cdb12b891d863cf8760938b36c42e9873b03dd27061cc830c8143028422849bf8fc2091a4ddcaa716724ec44f945058a0a2a9a4d8c27304ce37924d7c56b159108c60b8823091eb14fc2c544d397de1b04ae287810dc235dc47a423183c6134c0b78230932f1a0c301873b0cb5261e14d8aa0930723743114981958e0de44fa43d182d60f424bdcb0f12f50986038826092f7494c6af496f8aca459a4b6d1bf25c23bca467d075086237c2207c40d081e233a46fc1e311bd25a68028e2704da468a4b1c1df014a350a4adc80f145925562aa856d14350ede1db8a2c928357cc20e493189ce032a363c6030d8d24b6318892c88eb180c619847489231244381400d8f4620e400686030e0924b63d1892c8e8b0c3c7b044758e8a1d9222dc47508b611b477545418a3214540ce85410b2124b641c8def0019248e2b68565143107ae0f58ddc8b9f16e436344278046431a210ceff084246bc21391ce86eb173c4918375141d248e4918b38924b1bac31141678b22059c2c5492386f2280248dcebb1fb20ac483f445f88be3ac4873846521f524660118eab1f9a0ac483a482381fa042c28a43d190460f4248ac40f00412446a5d93690cf50b2e0118c0d19ce0b2c637490d8b9a578c71d472da1ba380421890d0856f1cb401195a9056d241667b8514920708fc1b748f58f3e1d7246cc023245922ee7a4833b21c10b2688b82c91fa1217e0118fc9055e41c241ec0231f9e0abc83b480f877a0efc51d42b5804645bc40782c7056a3eca407c02312311f6688a842d21d11c86a7987208f67567459c436f8cae1964061836e8c2b008c30a8fcb1d520b2c86f47458e8618fc32d47398dc60532399ccbb26d10b060d882c08e4b1e7c32c8dd48e43008c6519465181918b6112807104962be4479445f88be11c422c8eae8a8f008c2a34527806a3caa162d55707010af63778380855723741b04255a8a249fa0e0c52303dd063e04581ee82a3)) (q (ReplayFast.packedGroup 6 0x44b4192900298c739fc8088465204913c627891c6919b18642f647eb8fd6233481883391e6d2c561128071034e066c3f08c5a93ff2bec58a837713fd31865fa859498bb067c4784c5b834e066c2504c59a59638dc23f8dba905b2ce45538a97105a27ca49ecc590cf9153e38f854e926b06bc98c44f9926a24f427c8ef898b34f9c2624c17942e02c44c94a27935202c45134be597ca331c06e8c1698a32cdc59d8a2d165e200c57d493992720ccc18d8f5a92733df418c913081cb126c0bf409b800607b404d802081c724e407180e51b71313e0118aba98833aa486b80df1c011dd604d8774896712cc25a89a8987f04042e84c39a5323b3a181c7bd0605244e25a8eb0921324244d9476b8026198c3328912857f02f400782be8af31e642bc876a8c970e843254c339d6e10c46da41c383863992618ce3301ba3bc2617c02313412efe5df8b2c85f3037417c4a1d850607aa50ac6672be5258e0f3896286e328741b88a14985b07646e881b49847247c39d861912e92e5e59b8a0d06ee2e5a606ca210162267a5fbd3f9163a562a52ec32106723d6252bc75926d927be02094e08d8b1af436285ec881f1454292840e89c716fc27140d7892e035a0c4c189222d26461568590848719a459541eb848626440f549bf89aa148c5ea438da6220e349794991898610fa4c4c0b5016626224c0c7a71f751ca623091008c97192c394486184c226fa42fc85f2179170eaf185c2906730cc616405d80ba129240cd239184630c487042eda65a253c17647efa18e21847a8463d91ba0d8a2e1d459082a36a430e83628867106c00785c2885f39042178e4b085a38ca217c433085e473a313c46323f5170e31e841a881f145428c85231a350da6207930c848b008cace41eb83d609144c08369042237740f5824513020da470b8243083e295c5248a55131e45cc28d85f71002212c31786d70b86129c8ab88330715170e25b91688a3f0cdc8a34427804643121b4c12d043e3fca122c24503d7090c20f86f303d61c24a088369179a45cc70b8ff30a36206440043698e1250440f586f30486107c40686e506d229748b98e171fe6170c9eb862686d3203437281eb084e0da44f841eb83d61c22121c2430a3e2604606451f848609161ba8426848709141218c0c848b109c121c243048a07aea0881ea848b147c1228a4913de26440118c38848b27c496d94c117ee0da2121cc3f185d05263f7824327b209140a48fde987f1c241ba4c3980d2381a61acba3243930ce6599003065a40e2493c9271fd530c61988fca985f109c6064c2d9fe6452419b9176985704141884bcd95362f345264c23a47242f2609c86b01462c72606c06d1c2d2fde3d185a482e70e9c1d4829902e52efe5bf83c114692e165bf8b7b0aae2de2466c3371f251fae4668ffe8b5f16bc25b87ea8b5f2e144e3445b88b616bc5fb8bbe98133ec48084c079d7e0c9477c4c03a3b20c9489a4397869a0e5c0f647f1988e1fc2118c231036523ae4758abe97ff1d1c39d84aa97ef11ec7774b5f83be2d7a5fac1a9033a07b25f8c1750a9d2fb60d2819903d92fa647087b2977b175499e483b977a3caa084d11721d211bc8814105820a04223c6c52508711e267a490d121c21e348594079907601e238ac20b06a21c5238cc08b07c913ce38c878909fe13ca3d2c38706fa1e945f0c6e50e050dce553955b13e50da61b9836897bf09044464bdb8046099c1c54bd58c8a113a07ec131011603f2580cf5122320cec7e848e191c23f247a3833b219d0cd619a8b0085e72f5475582f321d52f565ea847908f63ae25ead11d08fa3ad25e9cda706c12f361b989f496030c8c8594869960221a25e5c6cb22311c163ce8704978f30d428c46499d6611c487446458c8a19225e2c13d05352f0e8fb84651e252efe7768469236923864708f2b06623d5a5dec3391fb12ea619083371fc51d9e04186288a3f147c5964563a1ce3f3c88587671e9d0b8e0e2944705c50dd61ba89f10ac629d2337c5a50cdd22ee45d8fca87870f0c59d4ba18206112246bc10111ad2e6e0d085588f970f8437286828a871c043e540af8a8602ba5c8ceb121f611a4882402f806e00ba40dc79d10352e36249951924192e2e60c860a96032c049f48eb89603118c5804723961a114c22887230ec92d8e97e80ca960311ac7554a53a6a24bcc6b7402f805e00cc7304a4b8c163064a8e41458a5e14a40a282909467028c85349ed89de48524cbd11921d213ec88949318e42011c15a4911a432473421191e68dfb35f417546898f1a3f1a17bc5190a2a15dc27542c780463f4475982c721b104f6276893080f30bdc03c8081097e09c409e43efa3fa0fbc8e74165824228ca03cc13d0c860bdc33a801300f223b44cb837c80f30bdc33a8165027a516c09180790076002465e94f30c8619dc04084bf24f6004c37e82070c061f6c344871d0d9a12a49b58bce8dfb0bdc040813d097e2fdc0b2867528b6048c03c803b0dfa107c93d8911004626048bb8f7122ae1d9c7f9491197162c04acd88e116711bf617b867502ca04f4a2d812300f200ec0048cbd29e6190c33b8081097e49ec261843700260e0c71d8a5304820d4c495836f03de202c482858b07691b762fa8c7907f1097e12f86dd202611a473b46dd88c21194740425f9cf6403423d9026827b) (q (ReplayFast.packedGroup 6 0x353e0118abe98bb02fc01f8c5c99c71a247e68f4b1ae642d2344c3170d123f62661c3171fa5233659c89f3154e54fc54b422180f20882380c675111a25d2110c38710f6353c9ba8bef0e761d5437f87010c061bcc20f8013087a23341f18071005254541108a5b19c6331c6618c6f063a391a466c6831199353e318887b0c061b3c1c3887b002652fc3b3cc670a85009e01382ac89e744443b384f290f721ec1c34249a6a60924173494f929e0baa364c6030c621b220b9c1730a410ce619c8b3893f71e7c689497193f612dc4b84d13900a1a02376cd130b990bfe17f90f0838b1bb40e241778c8249ec22786b70e4e05da2e7c6030b9d0bfe7a590b505fe3f32344c3170d123caa405c027055a0d3c4054cab995612921f3c3e707d246aa4c8c991079d353646e838098f7393c70883251bc9310678e8ec1064a39fa00cc01918f52ed62cc859d0b3e2ed2603c78705d10e6e1cd8bc0960f097c583838b180e03746204d4b997636c40e24d41807e04c2695c2610495348611d827e99a307dc0744c978c4210f25cac97305012d6633a8cd085c3022c17043b383660eca5a9d115209e184464b4a438aaa2e5200cc0190aaa2d4a520d28b2871278e6958b3689b721b40e484da93bf277c4ee855f13c528de5208a43146d147e5ac851f1671277e2b5855513bd34265a494cd14552d566848b4b0ae22d52684c5650ad62d325fbcdb10e152f7e21d93d914392e368028323225d2a0e2fb8cb0941f328c690492d804624b21b7c3e106dd23be32b88ee83ab078c0ea49fda8be0caa495d27b17ed19c63388bde91cb10dc5c646fd91721bf21d8c3b1264914a637585288e4318fc54142cb8e420b2a03ec1e100f91c7e2f18a0e841f083c47244c9841a132217ec77905f918d638f863491fb082c495436f8f3e0dba006c00d0cf923be10588ee86d7082c1b54813883e204a0eec20f11f907560ea81dc9087026474344d391ee134a392c7250cf918063008842893f127c141482b955220ac4fe4c7f86561b4491b437186e227925b6c1df03ce31fa559d33903ce51a2415caf7156620ac57a43b187620efc5b64c8f8252049c01049a58162269258fc643140a4efa57ec60b1832294a41ec3171cdd158e2b1883d21ad0ede59383b7153527b664780a2924f249c2adc55b13da2d2a493cd091661241e1c381ea86730ce44db432186423f1a354c9f3154e394c54b433996961aa457e432b8672350419589071e610cae196832b1e790ce64938b1f1ff20ce47974d47972e12dca1f4d45a1923a9c23d90be9a5707ec4d9451f8a3e353419683311ffd147e6a6851f1fe1349e6958d269a830cbc19483311ef934ee2a8845a927324e46e041c18a160702699d0bd219e0c848584d2fa2ee452419c8f709a5734ac7ab832b21c134ae19683331e91349e85e90cf06723d1a463c10506150fce46383f32a823ce2294c40d0a5134860b680a4861b0c34689c3e1069e1a0a463cf79118e400a234cee1231e11a48cd4d119946129206fcdf11d22037c83b4d09964e2cd459184df166518ee31d90d4890b12148c048858012549a2ffc5ff1109341e1a7839903dd340e876838b1fa934068c0838b200533fe1ef830a8a9f05d42a747d980aa10dc24c42bb8fb2440a10ac1ff08920aec10a4cfb8e82334267cc27b00f133de02a941e986730cc7554cf585ca5432678c08b0d0533be2888cdf09d533b65ff838085cb4d4417244179c92034406a841685cb0b94af185d5204133ae71e8b3a980f0e2c6034c419c720c94707438589560e12314c08b0c51038e0718c4099cf265c9f895a699bf4d6428c4cd189560e02153c2a70701133e045804684cb099481f84cf1bd51f0e28888d518d10c9e66887c319be0ce4193912c99bf3d8c1908f789047208c5894cd1a2c2436237bc79b0ded1f0e78e8e4f01ba1f0a0e0c5bf0381333e95882ea845b43d488a822d1c0d33161c58fb089f3373c06e84f8997b1464288810325b904868018121230132e6a0d87f1167932ce79c838b1f05182e9a8860b1add1ea62f08bfd0f5132b6140837b2a1932ae069824a963743a41c58fd0863f0c7c19a8fc691931f841a88b1a85cb4d44af188c921960b92654c04328252f9611b828092bf257c9af910492bf5664755846d1d610ece1d980710052331c5f2895e994707840ec81b299430a041c3496592ca0ba264fcfd3223609b47044c93813a1ada644cb490262350c08083649753235c1b243bb8ba60e021d9c3df01570eec1d980aa87770eec0554411882238ea067c0cf1ca9128e02b84a28cd719ac64447eb8fd6221c5d4476f8ef61dba189c1050625324673a838b1dad1cf63bc873c991310444924ba997524492642c1a3032e07b2640c5cd18f24a2a5a4c00729cd2a0e3a0869d15050706afe853f03822d2263fc0a51a6d2d465a8919a8d3f5104368869f27f118062b28f3a8bff18042ff85f723b90a36008828c969316fc980496992d240141c5918289e313c46cc49ed8aaa2d22278c9ed09f613c24f6c9ed23a52d468d084fb23010e9e3bc8b50874b2c74a4383a7074a1a74a964c7b80322d522a4c1710a912d463c087870951156e2b2855b16a131e6a438b1d11a931de05880ea82cb05948084c6d8a2a1edc3f84ba9975244a2634cc6918da0c846b14c6da27e0c7481c4c69a342) (ReplayFast.packedGroup 6 0xf4430192c710e50f463d18dd50d7218c20f4d5a703d10f167e890e916a64f5c24743c391363f342fb90ec83d3107c0f443558442006420f824d04f609f40bb84ed03d10ce683d8fd48453005c26c8a2a83d33f4487487ab16a505de0b980830d021e7c0bb833902ee088400c817301061a043cf877f04f600a44b394d7004620e413e807700260e04684928b029617346ab8d4f014a25bc35781e9113e25c20f4cd2d238a05941c78bc282ef088400c817301061a043cf877f0052535c03b843918160e040a58f4d285651545db817718ba0fda0bbc5190a2a149426a8165176e0fda0b9c0290442006413d8013086e19dc33a892502e64d820afce3b02bd05ce25d95bb0dc6180c60781e911cd02960118ac6805308840528029003201d40bb40a5803208a40528029044209f403b8075083e344c4fd81730673180c318877082e727ec1268339004605cc8818d59132e569c1828648864f2c7c15a40a580520294110801900ea27ec11442bf8d123562114c029087102960148221003201d40528177887205b63d18d12814b1b24110801900ea00a421c8805235a01dc13d8381014a0f341ea801307a2319c318841d199e05dc1d6887d069a2c4c0678b9a814b088400c8075005210e440291ad04fa09ec276807700ea093420f801318ce18c420e8ccf11be05dc63483f311ae083c44383270b62033c0b68229014905de1e180a307ed059605f81a711e100a6110801904f600a40b2843717de1c020b9cfd122321a2419d94131ea105960148019086e088413d80130cea0e0432c865713060dba0a1cb391ab2008c5c040298442050c1bd84c30c62006413e8077097e00a418094bd2a5605940bb8173178905de18086ed079a0f5455f8177057e085601195a482cb0c04598816502e70c045a493010d6e100c27841659aae569a014c4bf0cea19dc110814306f6130c3188019086e09f403b807504f6093420f801309da05943b3847507be00a40b983b118e6331c5ed8d2882e7355c18b8c6e82cb13b43798013297a17fca95844502e60f341ea8f6102ee0afc321821502ca02bc6b68d6b078a183c5ed86dd0062342a10ac2a91ba23f0a0b2c17d09da338c589802301e632cc658816482e713b40098173048631b410a816b191e0ea41cf88290762317415a8d00848713b446f4143898618c400c8437094e088413e807704f609343278367083e19dc33a84bf18ce51541aa81430116090c1e68d0707ae0a6c34493f12602008c2788abe87af2cc454d802319cd090e04586f103de1c3c4e08243022230749f8930109e21aa2121c3af0536090c1eb8ce684872d344b68b4a8287515412684ed07020f341ea88df0286049c0d78243101633ba0a1c143069e0a6a354c6a90d123104011882b198a40748089039206a183c01886ad0db91aa66ac802310561aa42b58aa686ab5154253827d06aa1f0c5a4941303c61adc6348d572b491f0e1f98b312b4e0f5e0658023098e26ea1aad4550cea19dc13e827b049a13b41c083e111ea0f5c1a7835518ba24121ebc24d04f609f4a2a88f507c213b40f788df0f860d3461f83a11142317415a8b1b21420fbc6318bdb07ad1f0e27688df128233bc60c87c292830c14482c2c718d2355c58d48f589da050c1a787f111bf355c6ac414387c207bc482814317510c7618e8f44918708dc9f6472f815e338a376cc690da20fca341d36b2619111646b82bc878702fc1a192b302522c4a1d9c3c312b50ce654d8abf158227d44cf8ac715921b6409f81f70f2e312219ac56b14850c9e00980bf040a250464742a783f625aa0edc44508a9006611080130032076c21f8675054e0bfe32b8a10854f1e8c16c8c670c620a9c18084ba83c70d0c6a041db83b6195c32c89c883b710f416f87a305b2319c15395c90e5e180c2a184750c860f8c0f181db195a2fac96883b2854f10f45ca841d0c0a347a023cf49066a3f2a00cc221002600643cf86570cb20b6421f843d098619d434182ff054e0a0432c9263000e1adc004800525a22fac3cf841d0bc218742d1852110520c4437686cd25fa13c40458047064e0ce455046ed9a462f3c46f861885ff10f43cf8d5105fd1a0e21f867500321e7c32c8657002633ea17fc43d12e6543c25442bd99fe230a00ac99d1332268c4d380151351097e54f8a89154a39e454c417385d603440b940198442107c318843f087a130c33b8675097e515400c825f05022e54a8783810dde4a2c0a58be5069607bc47a82bd169231749868cb528b64dac1e682b5266a31a45a88120857b356c88980af16a9097e21e8c670442181413b865b24c6001420e86ed07010066110843f097e19d433b843d0032097c1408b952a1e0af40f7425f8c625154633860517d6196c9318515000a107429194e50d050066276863128aa088421e843f097e19dc2618c67049a107c00987850c7e17b43028281172a0bfc28885190fae26fc26a852518ba097c00c8689a23242dc1928fd080330064661425f8046355c583825f13be0e2c60142ff844210f463380130c6218fc2f686050502017c5ca87850f0213b4a2a843f097e130c126841f0702490c19f928b02962f942858d1b18b605f46d78d5b015e1a2417f4d5b8536355a6acd0e9062e3f42661ccc321d525be4b7857115e9355e0118a9a9aa75774320950708a5)))) (q (q (ReplayFast.packedGroup 6 0x20ca5843798b4a1ce219ec94b098905561f1879f03de168c061823b2bb503e609f83790f3207e42d9889510fe529c45e87dd193a1b643b8923b02aa0cf466088d10f6201942f992b701f255aa1bcc06706f236123bec4c125011dc609f944e87fb032495c83fd0f8d1d9e03c81ea8bb72ce45538a97143e27cc55288b12682176a005c00b003a04c2379caaf27c22a2a30bd03d06e508b6116922a8467185c119422d845a405c8e844f5810207aa127c0130e6508b623d84791e350116945852d180e5432018c045013200c2022c079049a43a465a86b721ea121c88a922d0bea183c25f862f114e49d44478045283e00c68748eb32b4a2c3c018847b0c82444c1168cb50d6e38fc88690f521d24454916860f0bea121c03c824d097e18bc45388ab24ea211444783f9008a13dc03d803b1ea108b63208079049a43a400380172526107c21b8019222a43d43ed860f2232567497788ab108a217427681312b4d042688a8e071fa2146c403884521d222a427685d9021244644cb84f5221a040c12794e32b4904262ec85d7222a381c7e8851b100e211487488a909da180c3b38189161e04243799255092608b23b3cfd11c0e1b3488a85d70c0643a488b81430a360624587810922fa495424990f48e63042c14846338aee135431985bd0f0255222c9c6ab2af6552a1e7c3cf0b26214493d82ac8e4349e46b784bf082d1c062df84a909d5128ea8684a3049504868c59181233a108c09046f18cea197a2c3c0a5158a2aaca3b89f48abf0c0c75942f79cca3e342328f82826b04d417b4555a2822b22014c02315862af401485550abe2e620bfc6750cee0d0c05f84c10b2e21240fe935726ca18dc0cd8c67019605fc2c346dd98ce18c42648b6089b3145436e84d903dd1b7628c87210a291aa66068eb28c9701a44fa46499cde36d41368eb68c33131430c8afd1f85186626284a515fa292a1f6c7e107d9182e8788e0d0862448a304ca0316862d145a08c6b167d04a6620812908f630222ffc1ef06a623ca100d18f20be46848018f79040242422e4d5a71fa23d4488c833b1ab1119e23391b68a8b233401195b90853569c6ac409f881e145404f8518862f0c5c21490e2813f136404f45058a3224a469b882288db2d9c23642d38b42192c0f7423385a6013411942358c2208d226fd5a72b722dd226cc5230c3a1a6437844d784ee4b4a23fc77b0f061d7223acc9f221e330a044c61501120ad220dc619083511b686d90d108c24352209ce3d250e2aa21f8c20b00be00821e8cab7159a2ab456784df15a10ece20b860a872b104c71d435d8efa0d72060c47901810d761d98a9a8143151405043558b2233ba168c2d11dea3c9423c8f1e85a30b448ed847b24490b4623f847d23a9061ea528ca682ef38946f283371c9d050e6fb89b106b904a689e921d064a40ca04dc35503ee271a00ac019002a1e7c0a195790eba1d6c28581af0b0600640bb887b070207fc2f382d907c24a2c99d867b05a201dc5884015803221ec33e81430136323446b801502ee52a41c0834d07aa06540d781a103da14440948b210df602744354129802a00640a1809b11ae0f540d0817707020d34646819503da004c353843d0006323c04e82508137006433e8143002a130c25f839519be144400c817700260e0460e83d107aa04a40ca81a1013610dc71d84eb0bca113c45a409ba95255e41f0843d030e149404d8f6087a300640bb83872af2050c00a84c3097e0e5428884d507a24dcc93d8f6087a314445d08cbd17290e5628581af132249ec1f84015802a0ade00c867c802b005415b85110f6e0d341a786a10fae21ec66f801900260e5430482811abe01dc37d8b2b08d90e5600c9579056e144400a88d5097e32f449593f9128a094200ac01902ee0e0443d82b7097e050c00c80132af252a41e88015183e00fc0c980bd07524acc04c8507266a1cc200ac01910f6004c0a184bf056e0e04abc94a907a218241268511098e130c25384ed083e18541ca84d709aa38ec2928c050df6172423a9241002a4cd44b48c9121b2037462c447597ae114445a43d18a2209f465e8277008617341b281870372336c6a1439598d20f4215bc14308ea235c43d82b70f464da45f082bc856f0e041a6850b2516490c6468305097e00641ca84490afe0adc6424395887a0a049ed8c110baa065c0d1839488eb21ec1268143060a142c25f84ed0032107c0bb94a90702241413e93db04ee10f42ea8a40828700640a1867c88db2ff460988d482e7141412f4143803205dc28c81430b1202fc3cf8c01097e0e041f094a90bf22f5443441438a2a146426184ed08da16440b98205003205dc25f8381070e0f84a54814302961bec62d816500822f920b9c519098611b42c8801902ee145425f84ed07020e1ca548143029605cc3348c05046e063417387e9194505ce1c083e10b221544253817317ea0ade14b825082e7094493d892b056e05ca0a1c24d097e130c2538367083e2ff40c3806104fa0a6c0a1446d803214645e3857f017e09421ebc57f037507960f2955909d50f4692589ba878b25cc6504355854e28320f4c46d21dd061e21e8bfd12e61ea4a1c4177a9521fd20b9cabd00532b0c4fb8a951526061c54640198052088400c827d00ee09ec126841f002605cc41c817706aa34240f48603078a) (ReplayFast.packedGroup 6 0x1a9c0d081af079a14440958135046e38ec03e802703c904d6928824b053216aa095c93f025904a62fe803b00f209fc029807b083e093412141238bfa00ec03c827f00a601ec20f84ed0bfa01e4126883311bd00c6302802f0c061c2432c803102430d744a68b39014a2062018c605005e17f400d803b0cb2180c2ee83d30256179c5eb8ba119be22140b384bf0e4e1adc5f8401b8c0a00bc2fe80610c061c2432c8677094e193c01885190122008c00d8b3913562bdc19583af28862bcc3cc81fb22822bc42bf839b1441006e018802f0cb219dc301801b10920f54070c35d1299006e3018605005e024401180310a2a17f40308709094e006c3db829b06e5006e301802f2a16181404885fd0cb219dc33a85d900364a7c71d843701c20cac6ab401b8c0618140178091004600c428a84c70e121764253801b16260434090401b8c0600bca8586050122008c0188515098e146438486590cee19d4253864f1442164429f81ef00360d64090c29b1375006e00d827f14b2295470c8a488063181401786030cb219dc33a85d9094e00c438480910046048c550812115d1048e065813d0f6e23549e7948682430cac04880230bfa542c070843702be04f455f40e18bfa050c040807d84fe0d641ab81ef09120f32018c709006201f40488023130e0a6c54e8aa907ea38f48e940918e122fa203ec41f12ce17f4030870900f2093403e80230c2e449c416407d91c210a2018c5fd0062107c03c824d0536355c2e44031a53e17f438485d9110a4bf414d812d01962a8459c80232b3500be30286030bb2006403e808104f604a401785cd110a00c404892fd0196027e14d89870046027a048c03100fa006430186050cea19dc32c8081005e4a4c94185d504f604a42e694ff110a0f842ee85d90bae134409a8b1307aa0d7416386a90c320802018c07d0032175430186050cea1964040827b025200bc2e694ff110a4a4c01d92a7089216ec543804f29120cf4a2d8781094a3d846348d57006100be094807d0032196433a86050c0617742ec85d7005e4a9c0078011009e015410281232a22179ca2d84ed067a12949238455055a1c640d082b5266a1bb4090402f825201f430186050cea196400c83670bba17642ea864f005e076494992830122146426885b7098a129428194fe81230244ad380af130e26dc0598eb2812322140118987029a311c6ab402f8252180c302802f0fe202446ab809fab4e2cc2048c02f00fa006432c86770cea180c28a8091013e0366102941e813f17642ea90d92b6e0d7491682310a4653fa048c6050c0604a401787f11aad00be09486030c0a19d432c801900fa02042f785d50c9e0ebc0bb8519274e027c14d80230a2a131c276824d153a2a5c4cd8aa902fe2a8ca7f858f005e086440387d5028216741ed81d31f123bf444080d901c202443f9417f8046266c54e85190aa2145425d84d516722a943cb89f328961f8c4ac409f8a324e9c28a85d5015e3acc04f8a9d1336022c91680b1256a53fc2928a2109362fd204fceb30a3214542ea82cb021248b495a94ff0a4a130424d84bb17ea027a0bbc3af025201f430186050cb2006403083670bb2129c3278177029a261c01180af167a26dc5a680b3245a03ac95a87cd0982225c9148b4a829b032cad392fd004612ec14d814c82ef0064442807c829b2ce454b86db16721cdc554412980fa00642ec812902872214187412980fa180c30286750cee0064040827b0bba17641f0834f069a4a4c44281ef25060c441d1826f07421c9c15a812908924a9c2dd83e5067a0e540d18cee82530d34442831104f60f841a781ef04de0fcc54d4109816626d203ec07d003219dc33a86050c060424011806d0252050c63d8a488253008c03694bf0bb204a46c3814d061e1744683817714910536011898f0202043446b834309f22942094c5d90baa0a34115410980fa19dc301849100fa006432c86050c0656e40848143223229f43568a7a8213050c530407d80321814301828100fa0424adc924302fd042630186050cea19dc00c814d00fa0424140822500e2490c1c0928b1c76313c6ab8533038204a2084c07d029a181400c86590c060a04548816907020a04548824d0696313c88c8e070b92445475986891fa233ac18b80b3021105fe3448b2c80fb05343028281049a006432c86770c06176425d952b17c22a440b4817f044a01c41ea83cd02de0e4c36881a11ec21f8403e82a88727313c2e4417f8dda0b1c0b48a9c829b17643028281068608ac05f860302fe06ac9d3829b029905fe05f86050502089403880190cee180c1c9884902fe53a49ab43938032131410280bf0686181414086750bba0e4c01f94e1019e10cc25243938bb2181414083430456006430187f10efe0e4a219c22500e200fc0cf85350e2a33d21c9c51909bd05362ea86030cea19dc00c8605050217641a1822b017e4d5c262814d044a01c41268659094e06ac1c98b550866151471d814b09362fb2219c43302d230d20a6c205017e0d0c1128071097654ac5f084330bfe053406a8bed15f91dfe2ec860505020d0c11580bf044a01c400c8603274e0c140cd81a718d205fc26287a9162612ec3bf47a9860a180c26fcd5709bd1dfe58983811c76052c44545fd850a07aa29cc0350bfa14e22e7c7530b9d1dc621b8a908e73)) (q (ReplayFast.packedGroup 6 0x56d2208c71b28f107260e48bc087ef01844b043f38cce13120f9c775054107c60f881f312f10aee01182ba87cb055c04843e38f3a352c40d43df8d861c221e9c64b133d0eee5be879b16f50ee60fd93a101710ede2768b628767058c14143ad9b0e0a0452743abaa0214f42f2829709d237240854267806e17dc0118267197e4f5c8f5439d8072538217ec493195d090e024951329b105563d385e8826b319c318865b0992190467a9351195504ae21795170062108440f92a929ae04ac949810f06820fda095cbbd0a1244aca7f410fa83e1a1c0278051125103fe112807128da015c02d89288063043c2be803101fe19d433380832b66117a07fc10f0b12160c3a087590ea603fc32c879f026a1a02087c10f01fe00c432c86570f3e004c0aa82430d020eb4262817b073e04aca2d93f5073a0bf40dd81b90bc22fac4438c8f0502527402a888d07010e763cf86590cae004c3a1875509560eea095c10f02560f841ef878507020f2c3df412b8f3e00c407f82430d020eb432c865700260e7426e8bff02550e763cf803101fe05541218681075a19641ce8c23076604aa1cec03102aa090c32c810f0cae004c1ce83aa87671d5452b8cbd0a222e8414043ad8f3e00c407f815504861a0432c84c1073e22fa1d5c6590cae1e7c2d183cb0c460bf21cfc007252618aa0aac03102aa090e33a808312bd05561128071021e03fc01886570f3e1a0447e8155048625d20aac79f04f609dc130861f0c4208ec38e93bf1262048e0b48aba821f03fc01886590cae004c091810f0cea0e7c3c080c30e861cec38e8155277e0eac13f8931120618844fe95551aae414454e43ab8cb20e7c9ed8d22873f195c3cf8013073e0eac362826114310eae1cf8beb0a310e7e08786750cae1e7c009827f044a098403889750d8a090e2df851082531a0433388128247004c6d88706821f00c432c865705f629144af40ff8032196432b879f0026090c07f873b0d8a0984346813c81ff006408787590b121d041218657002619643cf8bf7025214545f584490b6203fc91b83a902462ce2094c10f0e821d641218657002619643cf801917ee142c32c868d0251090e3cf82d90032004c21f843d143a127c33a86212a1e197a094c6590cae1e7c13f809104c2008ca12893f0485043e00c86590cae1e7c00985190a222fac1cf828504fe19d403a82250252240c2228071246e18b42df810e8747151c1ad439f916e195c32c8013139229143cf82d92b3a27648814031811602fc2c480310cea199c0418caf111100c605f85890cb2195c00989c90062146467683ac806300c432b80130cb2272405f8589040a1e7c0c381ab007e323c17e94e100f6178449085fd07460e045ff8cee8063195c0098659139202fc2c4820506861e7c00c83ad030e06ac01f8c8f18ba0bf495985e107564fd444380310a2214a45ff839e806300647c5923700610eb605f8589040a0d0c32c86570f3e004c28c8d230a261b1438083ab8f3e004c38d892104c22d3c50e42fd80261b1417e41dda53e0774a2c43a7837628821d1c08b033e02540a5838086bf4cb41af438988f21ca20c3c9451a0a067c0c993db25a653b461b808b030e09f41c48709025a004c1a18b4f074d061e61b94ed1a0a06b40d58763033e4f6c2ea808b007e317405e83ab030e122c0f1851107460054ade43aba7b604b461b8709007e02f404c94ed074f24fc0118188874705a421e94b5189e4362196d0b321c20c6c85e43159a660c54196913e874302644724395a83e014c09e41efa18a42fc0f7845914ca430c32087da82bf057c273438d87622cec395933507722c9a1b9d3690f461c0c37086df29ae52a401784c886b7559425684b715bd0d5e00d843e83df431485190c880fb07b41d5807d03dd0d3e1958b388487090c54d43178ef20d3c15e4187812a025c1a6869e82f70f8c32b8659002619d40aa83a7082e19dc9a893ed07661c84529823b02f60e341e489750eb21a640c34313840a316c05f42fd85961d7c32d42cb8c7e254a144c9cd2205037e5b78acd139e2c64144802301bd0ab6280879284d3052c67a412584d20cbc09242a98bee09b4a90851a83ab179c027800503aa067c1c440e5834a03945f6429ba52631f214cc4a908350a3645d8847107506fe0df84c903ba0eb2137c01b0cb5090e49c8a5d1c8a3dca118c47f0cf5086621e8493087d0806313921a83cb282c5408b308383022c2e240ed88fe306a05cc0ed0172026a0bfc2291229007e3bc801e82ef45dc8ab916d0a723dc20a6cf530e5d04f613f807882571314333867b026a1c6c3a08d230a2204ac65e8ba10bf904d62628667094e004c3ae875f0cae02fc2be808b09520ecc3ae86570956111450284d3011604d409e926327b600243808514827b0c9c63489cb25c6176a09ac1ef05fa179c26c412b898a004c288873d0ebe3464061869d19de10441c0405d83ce0172093c3d506ba4362091c3b71299048603988d92aa901f61ad8312804f15d42b68af480371814017801b0c06009c097870900fa06bc090959d132e2e3a090c023025501f6384883300632ce46ab959c804f181401786030e12196433b80271092510c09040278c0a00bc2fe801b0076180c38486590cee19d42ee85d90baa00c4093807904fe08940298071191e01ec25f84370246) (q (ReplayFast.packedGroup 6 0xa642cc859b185227740598aee8533012414c89770afe1d4c17042999a7e125c614420d9a7e30a4232847b1ad105160a281cb9a7e100461441538c661de40a94145828a060669f820d185105164bb818109820604024850f12ee34fc2ce8599028a0ab425f8ba6828b25dc0c08493092a01243e8850f1a7e30a40a2854b0ef2173c24b418180921f442878c291a7e060414c847d009205142a5869103950a66241897718520a64262448392ee0ffe05082930b6e16d400184c30b9906064bb8d3f1852167c2cd859d17662ed45d7857b07ea06045cf42ad8b3a16641fa8bb8816f34fc614847d08f63692012c023004a02da0a9c77702a506062cf859d097a28fc05889d4823f0ffc08f8bf881f71a3c07d84828267108c0c08c98823f167c2ce93808093012469f84ff08f2363a024cd3f0b4e25dc6cf84d917e600ac0998c5f023e193434d82ad1afe20fc29e9275255601242498d5482672fcc01581330c9b10c46ca41339b3e1a6c0998d7e806b00ac01a8bd089b3169c26c841f021d047e08f8d9b08c6359226cc11f1b3625dc2d380130072367c1828c5f006a1a6c2318d7f1aca13649ae45a7985213fc23e8d3e89ff047c6cd449788fa366a14cc59f0b320a6425f84c30166275a08fcd3f023e125c2328c28892f35944bb8cdd0c82006c04180230b3e16742cc865b0cee004c24b871b09522b6c2608aec892f167c2cd859915ba1304577440188ca3592106c47b1b1d060640883fe823f047c4bb8181194a02fc102820d26ca130c260941f18ce32bc5ee8419199a3354669844b10ae012219dc42307fd08362cd8599172625dc0c0811f017e367c1068cc90cee4ca458e838c841b02fc0d58c43274e33846728ccd041a53b4638420d89fe0cec3d78bdd073a118466a41818b32008c562802312ee130465786771b3e167c2cd859d017e2b7456d8921109207445718ad90d562b8208fcd9f023e098c9598945199a2f746388ce5007e310c280833b0f5d047ea2e811f054e047ca2e80230b3e16742cc8adf15da0a647da411f8046190c3ff820d0b3e166c08f80bf0cee06042608caf08022b720c0c0830046166c2ce859915da2bbc393801b0951047ea2e84970046025c2cf8599023e169c56f80d503020e745d8843116e1169ea11945c892f020c011859f0b322b2c56984c127fd100639395808533167c2cc84c3097e2b7a024c59f0b3a0124212840080bb169c32b86590026199c0c784bf037a063c3af932900ba0a649ed8b5e8533063c02e80130952138c14c8493092e2c0c31392930c990a66a06800500860a64688405da536010402e81648b4f19643a094ed27b606ea233c343017e56442d340c18182119c8e8420184024732362c5590c2d1aa603c836703d50c361c683cd061a121465c46a78f4e19ea34fcf79233213dc8c0469d85c2174a34cc06903ee225444b87dd0f9a056c0e6853e8d1315446c6468582ae1a02337c1e5025914e64ed8bba875734ac140432589560af2113c23b0a71046608c822710623e82113c325044d022e04583aa820b022c08244d98116136203ec08b00f9043e045810e81cb022c072431381160c4a32fc08b0d090a6604582988b9f022c2e7465581161bc220dc08b08350e5e04583968c97022c39845ff811617fa169c08b05a5191604588c689e7022c27946378116341a0b2c08b02c9137604584dc8c57022c630462781163212271c08b09c5188e04588608c33022c4df4617811630aa309c08b17e917de0458bec8bdf022c32245eb81162f522f4c08b0e451776045866e8bb7022c51445d18116197a2a1c08b0a8512a604584a8840f022c10342f581160bd22e6c08b121d0976045825c8b8b022c48f45bf811623ba2ddc08b11f916c604587e08b57022c4a140038116000a250c08b0941169e04586368b43022c3094597811617aa2c7c08b0ba1025604580948b07022c2df457d8116169a2b4c08b0b41042e045810a8aaf022c46541ed811607b2294c82f0a52579a2a9cb9d095a273a0a9c15309aa3c022a2d0db21a211e486f44fb89fa13ea29fc1f7276514e65d286fc8a6f181400c828480971e04025453585ce1e7c2d18829267514ce321826e8a5305ec262451b8cce52c2183c009060e2ae2288c2610505142e5508aa70ad2154c5108f6515490d263fc884f06911416301820b0d2e335c2f6873b0e8e0982139c2a502d1096e04588f084b3093403c8e0304b609cc12c906884b7392c701825b1bd9140ea86928b265913ee27d8fa089f3022c01c8165017e0e7402e9365098907ce04581f2865b26244d28a20862b0c5419643f180de0fc20f8c1f1290227a206ec08b0ec902de06e80b689cf2e2c97940bb8132124c05d84c50b2e114226fc49324a913660d380990a7a54041d582970bca1412269cb17123a13f490e44d1932a12b453c430ba3fa118c8e741df8b121604a43410583be075c0f38105069a4bd418544c783aa4a9a24fc6551711075604581d487db1e2c1f6449181163172114c009045110463d0841087d71e9c3be43178f0e0c5a02ec78700b90a9e334896681370a9c04d43e787d60f9a038c013044a01c43cf8a2287c30f8438a448987c22322005c00b191111fe6568284861b1794186431f875e0c7a22cc60317fd115638885570a6d1116461838088671eec59644298d82) (ReplayFast.packedGroup 6 0x4c395817d03021d0431482fb05b2196432b84a911ba138c0cb81991a4225d42b4925102ee48dc1828a628333027c02e872b02fa2fac0bb4197a65a253a0c0c09f046105ee9b284c502f603b204fc759184901760cc83c9013e0174127936503021d6432c8657032e133c04186670cea19a403d93bf07462e420cbc0131a9906060cc83c9013e01740cb93651836020c68e86670cd215442c085891b9a429c0b98abf030202ba0ccc0ed013e065c0dd874d0e82017412780130cb2195c12e86810e4a5014342838103320ad419383091b9909760098b58830306047a9409f80ba065c0ea80130f3e037c32c865700620d0c12e82530e86027c041867500f6222204fc325028a027a129c0df03aa00c41a1879f0e7a1dbc994884304a6168c2798d4f08d9097606f81d50032081432b86590f3e01740cb801326ca16043ac87412536097434085ab095212ac27c84c50e420eaa12ec0830cce19d4334957d025227342b140df8f3e037a02ec79f00ba53b406fc0ed29ea19ea02ec0df0f3e0754127805d0cf6020c68e86670b0256cc434405d8f3e004c9b28019006219d4262805d09ba0e0206fc79f03aa09f4127819726ca19f434094050d0a53b430280190062199c6fc9263139a001c8858f4f21ce516c28093f501bd093e178824e841b1c7480d40d781ae08062d8828081af54dcaab81ed013a035a00fc935003d065e0cb80ed032e06bc0edcd1d1835065e0ea936503b600645f58197034206543a7874303da0804162801903da08045f5837b050214a412e419797d607540cb828103aa006495380312a21080602892a6832f07540ed819700260e041a8823f0c4e1dbc1b7419783aa076c1bd8d190e7a1b8c2c481a3032e54442d041db97d600640f381d526ca12443cf81db07e613140bd80d3254e0a0448185ff0c5a1d0492241db8f3e1a0404186671926117a0eac76706fa0e1c3728d1883a702bc1a588e08397008c42f41a980920e1a0ccc28d153505de9288d2f02ed06060ef911080f719d43bd812500f5059e011891a828b2c5c26984fb1f35047e21f811f073a26b20a0c35b0046257a08fc6410cb6047c0a081a90b82162c29e81af0c8203ec06580190e1219ba0a0c11f00f6259c2ca411f8c8203ec318843907aa19042c2857f02ce2edc20481da80f719043338669089e047c29e807b0cb6006430281410a6e2f7a0a0c0190cd2199c099c4390a0604f203dc6410cce113c08f853d161a003c003925524f6196c302807b0cce020c09988d3139a38bc1ea41338cce204c6c986650cd204cc4e68e2f0aee0504140828504960d2c1e74141848e096426841339f9e441c87982a91c09047e320811e824b19043ac8681023f020c333925512bd03ee301887481cb1ddc3cf8f6081bb183c82640c1800205041ed8895112221fc3dc909f03a502de0608200811b01243d186bf002639ca045c65711d90126024808b11fd0126024808d0f461bfc678860300261ae46af89c4811b0234024408b8092022c33a80dd0e76023630187a30dfe33c432d408b811a01e40248a1d0b7e02349a486750c06081432d863f01150236a768343040a19d4024808d0072098c4b282c30032507a046c67505020a142dd863f01b901263d18013189a19d405f82050686012425d870300361c24a958be106e6174c20d941f057a195c0b494ed011a0a043fe8379026a124419e830c811b1e8c2ee8259075a2ca45308a7d015e0efc0d5887881171e8c14285dd1439012600c8708805706640724001800235544bb811f011a04cc05b8d3f0092365468a8c831afe049462f80fb1afe10c4277802a8093012469f81451b1e142404541459a7e02dc23084791aca0bf46cd411f9a7e25dc0468133016e365464181451afe047c62f818109de03ea0c0c4310055051605b80490302051462f41818092060427684fd1b1e022e04584631792366a0c0c8a90f5e20fc191926519fa1edc3eb833f0516326a046c1331a7e072c5f981d512ee02dc01c8e7104f6326c66e8c830302215404641d5800235520e5cd1517e634fc6ca85f50266000405b8d5512ee320c21b826b0302216c404848f192a0ca462f829b1a49060605b8977000235541d081811ac904ce05b8c4b0091047e27b95ef115100d621b8cf6805717d401583f91082212c41f886f0b3616741368bdb19b2132c2e5862e800300046bf897700921a5469f81cb03aa00d42a883c70116118c6cd4035826634fc01a83fb02d2047c93a883f1b2a17d41fc820d18bd07560998d3f006a0fec0b4811f24ea20fc27683f90bea36520e5c049028a02da099c133016e00e400080491afe533c62f41339a7e000405b8d7f12ee365419d8133109a13b427e8859011606062258263196d051601f94ce811702dc6c7808b1ac9000669f80b7000213dc2778c5f01f70c146c74001800220fc93a81448003166c2ce81812bda03ec26684cb0002171c1fc841f084a02dc62f8bf319fa00fc94981d5041d06064388825028b0cec6ca40b79a7e05141568d55016e317c27b81331b2902de02489770396060405b85b7053235fa156c977016e072c24983ff03010a6629e82970c95083627e8d8e816f083405b8c290b3202d4513420d816e16644c58c290b3202dc0598a26816f0a6405b8145053206ec02486030eaa196c320820c8533))))) (q (q (q (ReplayFast.packedGroup 6 0x140ca868525253e05942fb80470bfa270c28c8c7883d310dc05e948b03d5052625f8437007e07a450e80bd265a061c049809726a60a140a441e98032307c0d681e9013202da0f4c03f0179077e3d181de811b023402487a303cb004c16f867a83b71e8c49e408d8686081402487a303ca10dc25f8c7503b61fd40468b831896107433d933b08fe0b34945814b203e332c189936a83cb1e8c102849903bf012433d41db8bde137a0eac0310c61071602784a4828305041d9404b80260f340258f6083830af431b858e8373013c2fb41af93da21a20d4d243194106663aa8757045a065e02380be830309841234173818e0ee2080c0131abd011e0098047003e01e40f58733070d007e00f87550e761d1c3a98047002604040dd81b902e60df41c382130f961b044338cbb2a2207048aa8c3b293905ce02387668203011c03c81eb0352011e00f81010ea61d540238c370301011e0808173032e011c0cf803f006203f2023c173008e007c08080490062180c3aa86cd0d2e171404180de832f05cc00f81010eaa1d4c0f38491036d05ce00f81010eaa1d4c922819702e61e1c174801f02021d4c3aa81bb033205ca0d1c27f050a014c69541998d221e1c301873b0e8e066401886cd2a2209fc2d28d2a83331a4430186ff00621b320b9c01f02021d543a9819727ea011c39d874726ca063c04181990d2a1af461081728333007c080873b0e8e063c0418cf10eaa1d4c0dd819727ea30ec0dc80470c06004c9b285ed0c3609fc140949d070253443608f6502e5065e00f81010eaa1d4c0dc81bb0c061cec3a38013032d011e00f81010c061d5439d87470ea6004c02381bb03720ad40cbc643032e1a5c92484c908b2237430d81c50f1e0d8c00c839e832f0404321801f0eaa1cec3a3801312762c7c1518197031e36245a441978c86180c3c38691044e1322023c047020200fc05e80311691011e0cb93f50046007c080875500920d0c0cc81010cae00c400f87530eaa36ac301801326ca116446e86cd18ae19d433391330d2a308402388130ab611d20ccc38124a2072a0cbc01f0202180c39d8747002651743ff86431a9624ec34b84c904760714aa1417ba1723f5c1918f54800300045f341778e961cfc0c74173a22643645b4850a820b0b240d5924a8203306c333801f020a312c0b981050202020c00f8177127e42fc86681ef08c649a4861417782020a140828039256614c20b9c1010ed50416080817304fe0414a848647214e020c3bd87870e1624fc86341738202041400f8607186e020c3c1877b0f0e004ca848da70d66088c2888283000a002462b83610aae19b41f18176820305cc080808305e505ce08081058b021e1c3bd85eb010621a2080c083003e03b42a885810eae53ac334957d06264fd433e8c4b020a129c023850704bd03b6041867d24d25682019c0330a4e3f32019c03700663d2a06fca9b008f011c18f831d1e55027e0b4807b887a313a02ec05d221207a488e405d80ba439c23990ea80bb11bc582401f80ba0754009807b0b02162406f81af003e008c0418d4f0f3e0bec07686590cae1d0425484ab09ca5554ae6401f813e01ec2c4801f1661027e03d80df035e162402e881919520c5200fc0df00ba027c5f5801f02f5027e03d80df035a06bc2c0809f26ca05cc0cc81db0bca04040cb829f056904062f280df020201ec0d1809f00ba07549fa830903e62dac14241db835a162444393f51a7221a40e0d3f51692516a0ccd3651276065c1938614832f2a9c552899b15322a8c25b8d0e82e705cc03d80df034606b40d78589013e01740ea8197033224ec14281c103ce165c15a8a9a83334a2c368419782e601ec06f8589013e179438b86e70d46065c9fa8b490541065e945944082e701ec06f81a3035a06bc2c485810aa2027c02e81d500264d94afe810303be17942ec893b053e4f6c15a828502e600ec06781c082f71c143d940df80ba075417d879f00f6160404f801326ca05ec0cb80df041a19eca54892f127a0a7433395b302ee066450e8363007a258a0ccc2790a39065e03d81d502f6017417d879f0b02027c00987410c0a195ca76940d281e001400382831a562c0c25581570cea117a0bdc05d02f60cac6ab809082f7017403d80130eb224bc048407b813e01740ea801300f605ec0ed879f05f609fc1428053032e18b41f284dc832f094c0dd417b83b6027c0bd805d03aa065c3a78743281a503c0028511049628720cbc07b0303181496881ba82f701ec04f805d03aa004c0ed8605030205ec04189030cae13746d5863c83034fd41e4945d037505ee03d8f5303b6181404f805d002653b4a0681bb1b4e0014004874f02f6145c0cb83110bca18f422b81e50301065e7a9862503ca35120bdc8d5253e0d8415586e90c8205ea0c0c05d218d05ee49084ea82ef4944981414180aa0a0a03dc09f00ba07549b2879f02f601ec33d8beb0f3e19ec018868104fe0a144818053254e10dc1258d2b0c5a178430f871b18fe403c493407b80ba075417d936502ae34743b7807b0cea199c0d581411721027e334809f03b6027c02e81770f3e05ec0ea82fb24a2004c9b286590cae00c4290823b0bda160c7b2860122e105ee38e8c8682ef027c02e81d5285a08dc98c873d0792148204fd4050f3e075404f817b0cd216242c0805d049a) (ReplayFast.packedGroup 6 0x19a4a6b87a32676012400980ff005e150c5f0952b2b92174c03586410c860f543908b6105da33e413b82b50032048a0f4c7a32676004c33480ff18cd034633481e900261e8c99d94d711da00bc07f85d301a2319c22e41e981a2528433494d7094e1e8c99d80490c9e004c07f85df0bae179432086430f9620845b09351049207a46e8857f1946026c05c83af03de008c5628555158507be0f790c704ee151a0f7c2dd21f903463d1933b03de006406841ef8f464cec33481f3002603fc07bc0f70e11034605c87a32676012433494d703de4d4c5b082e526a20344649833d03e618fc2ee8a3b19f209dc2a3812283e7004c07f94d70f4623b4017869c83df19a4a6b87a32676004c07f864311da00bc32d41e983c230b20efc02313e907563a3818e820b04bc7d0406780ce1e7c52d8013010619ec32b8659020a0dbc12088dd0a690416082837f0ecd0416082806780ce353c0ea87a314b6004c041867b03be16943728be10f964b6c22e80190ce2090420b82e504aa50ac16941df83be07543d180830cf6006c0338d4f14b6004c633806b8f4619ec124864308ba174a033c1d503be129c0118ac9149a267c0358ac50f3207ec2b38405112a1f740338c4f03d22aac1b689f483d3008c4cf81fb01061e8c2d2870f0ace008c33d864f0af21ac454d4067804601ac562899f03f62b243cc81df094e159c20288970f9a293425f8abd019227d40338cd1181a02e40f4406b8046267c52681df0986313c03583f500f238ca0f4d1e302362a6a0efc08329ae075603c8906837f0f545df8c4f03730c0c9e6416f803604d2082c083002603fe17f873281e70cdc19040ed81da03fc4f540eba8b208fc0ee40e7a45a23e205cc04701e6039c05c80ea81df4a7c20e861d06bd03ae1b3893f079a0e3401190e121ba319437a8f7916720c542f888188173041407380f30d520d9c02381b902de52a40a393b713fe24fc05c8023287e129c1b3828307660184261809b172e56743fb87cd112e489a05cc225017203cc1b3810502de24fc011943f0d5252a49db89ff0372129c023828500c203bc32e88af103a1f3c07540b9844a03cc1b3810502de24fc011943f0d5252a49db89ff018e06e4253804704222fec0df83af0166075426184bf01721f1c3e48817102a345c24f82ce83ab56e447c41bf820a05bcabc86a906ce52a49db80f3127e008c9fc8217014621a20b7c1b902de041435480470cee19d41b38a1b047e004c318801b037d073ead18b38837305bc08280e701e61aa41b38047107246b433e8147276e24fc0118191120221f40e7860517b206e20e7d43f127e02cc33e802306ce0a140e78091183a56920e7d43f0026047c5a7891311f106e622f89b911110646a2e80a308bd057e1bb8b86820b03cc92840e781ce03cc3548367008e4944686810525aa312c4e182f5186e181c93186910d260d84a17800716be0a847b0410586ce03cc92880e70d52011c13f82851e6a08944ff810501df50fc0638061127e008c33e95790cf61a9c253879501362e5c07787c70f9a205c44b82d7080a0a1c2a890a70a0e00e4a7081910669041636581d528a9039e07986a906ce004c02387870cd2199c49f92510d96051c0738c37191e14341429293026619d408240e78cd20d9c07989ff008e1b2c928943f127e057c33186a902ae19743c380e71896270c5e940e7818e09fc142822500c20b6c40e87cf01ce129c075c0b301d5039e33e89e10a0a026c1b080e7014e369a0afc6630cce19a407981570ef61e1c023893f0d9615fc2f587db10d255f49d38c4b0a0d03ce009815f01e617941b388ec81e7057c009836701e6177c47640f382be004c1b3800d008e1c2400d86cf00260d9c006815f0036203437287810f461aa407981a3281a1a34002958681e70d9c0af8013001a2034372870909da23b432181cf00361e040dc80490d520934023817d16ba328c3a2800901e6498c17b8c6307de0cbc54141b982be1e8c354801306ce06e45f582850e160f7c37086df0586374441041b986ce1c241b380470d52057c61b81b905c2579a0dcc2c30509057e1b38956827f04fc0fb8069095e0ff20a5cdb10c51045e93b90ee81ff045c08e8a0281db045c08d8a2e811b011c170407f829601fc02480130e3e52c4399866326d2117406f941f011a130c0d8859481bf51b402881b8811b012407694b080ff01244ab807f009220bc04687a3002603fc261814b007209f4a5895790e6653849b482df016e53ac201815f2afa141c2fc80de829703fc046843c81ff052c26280ff021e058434340ff809201fc417814b098a086c0ef936901fe312c14040ff81fe34d20a5c0490a3503fe07f816128d901fe0ef807f011a0fcc03c843c80ff0d0c05f82050f46528426193651302564403f81e926d2332c0a541e9817e5284261820500fe1e8c4c0936508ce052e04681e302d22dd4adb869e803f007c05f4149817e07a40a484c3097e10dc04681ef00320f140238205070e54dc1c081a90502052c58a81f3041a05bc92081a509410836a6e83cd071a141c7bc85451aae2b144d78b8c83e755e42fc867b2afa1ff47b0838d0a8907be0f48205097e02344a280411896135c93180bd002a1754049841d0702052c2fb8c8083d3052425f8437011a287499681e9000e024c04b80bf26a6)) (q (ReplayFast.packedGroup 6 0x78c0d6811106ce01fc1c095370d96035c945848918d2152425f849b16aa33cc304429b8402089c0cf827b030e078c04a955700fe0e02113c29b007e089ca7081ad016d0a6e0c382810403078c03f838683c7078c14f818703c606ac47b8193033e0a74100829d0536061c0cf955701290a760d5819f035a078c9f988f703260a7214dc1e305360e02100c201191d0a7e14d8386853b1c6415b929285371e8c02487d30cf21aec361810085330e3486c4257809201fc33e420d84b2567453a41e98ab21912096ce3d0ace23443b68578817b02fc12b804129c2011c93194ed0bb255e41a192b3017a024c10681a51ec21d140f480b902590836942820c84af34c403f825729da055212bc041017e095c9598047004634c403f84a729da55e433d8795014a355c49f8299036a008c04d85b3112a224c45e88a3159226bc8bd4299875e4fe41d8428f9592267c55a89af11d1095e33180bf008e0a3c12b867c851f1e0c14786692afa02fc9fc80470106010433a94e1041b0e34106428fa9da020c3bd867d017e01fc9d381a5051e19f42de822312790a3e0c38c4b274e3d4ca6a959d0a322e3a145c12f11c63de44d9899f077a261212ac4b704a9094e1f682528493092414240f381e648f2143c6e10e1509062f182408453005c183401d803a08a2136c0230b0d05366e9814c84d71dbc4a84269834a197a133c7090a3d090e1f4824284bb0de40c74045808a14aa12ac0b109b5094e1718622849301ac161424780460ce2119c023046509062ea866a844f006426341d7857a0d640eb41f986360ccc79641f59f4244fc18c8118824b1c6c3339431024a004c35e8724824b1e7c3ad81250ebd02d605a86af2bc902d60e789ab016a26320ecc1fb096e4dfa0e8c7992371071e07b855c836f3abc6da8eb71d5a3aec32485f3256e49c414741b3879a011c1e540038926131405082930b6e16d400185cc83173f346ec84311fa9060ea86809e82371e8cae3893c822b19a4332866715ca2c32063d45907e2322a053c79901b61cac4cf8069097250a4a4a867f022a1f944ae8897014e0d9c49f8bcd157a28843e68aab0a7e1b940e680c70f822a3c0888673267208dc5598b5f188a123208ac4b90d32525206dc18b0d5a0ddc06d88770046062c06d8fc5144207e41bb86ad0f2e0ebc4cf84b9292a528c0fa93ab0f622244088811b038e029c3b68883157e0f5c0c18ac30af211ac29d40db80462b1406d80830e56107c0c586ad022a05543d38c55040e0f541ae91a08317036c052411580461cac35681150d960314082c769020904562c285771442062c56140db8366045406d855102c1036e08a81b32942020c011872b083e52c4a6b95c718ce0b840e8841526e22c2c8e9857b176e0fd406d9200836706d40d9879900ce004c04180230e5650a4555837b0dca1ce4a6b87a30fda1f2c50d82e1047e11720dac023158906ce011899e822b008c510811507821cac1ea8f79133e2f5c2f3872b07aa008c510841f00d24ab495380b11b7103160118ac702aa313c01186c9018a252c10b89f915d5031636480c51296085c4fc8aa0818b1ab44a589f9157d002e0528023158a008c00588c1113251fc4fa400b804609040628a210016267a062ca9b1f8a27d2005c08300ce0e0411b82e71186089c0118367013606340f38241036a31143cd81d903c2031400581b3014e06dc4a2855107ee0a020dac36515361b4c3d841b3836606d41d7855123c22a6a005c067031a08dc45c80231ba2085c37b86d3001600ec02182808483019c1c088c3044e008c5644227844e1314a02423ba63a1bda113c0191849089692880ea842f104c9e04183822215440c183a68417019c88141dd929a1c241a741c580aa07120eac73b03a9073e05880b3144105be075816f05f649420b7c0eb008e1d6447b874d0e821d4c32c808b0cae00c405f84ab010650fc49f812f0166349c0e740eba2ae04b40ee8e17044a08c47f9820b042e089c33b8675218e45cc033826722be10dc31087712bc61954075816e846300f45924227a2ea455c95e81dd1c2e00e4a7092a4844b0894863827f00cd08960ee8e17025a1a3210bd15722d2077470b8a4708e20e7476741dda2e6085c8b281dd22ea01842fe915708fa27bc767421783ba52b48ba41dd83ba431a109ca1506b5077603081dd262e245c8b441dd842e084c82b8061218e020c0119157086204b433b94ed1d9e30e44d08973097e325c23281dd1aa64592111c1490879085e03085fc842708940308a1c8423109c56a41a184d22a420cac195034207b2106d0d521a2118c86f41538aee054a0f9c1f90f3616cc44a887f294e1f7436c937b08564d9a0f7cb73095a26f20c0c18104b107a61cb861683af063c1cc858e829f28c4542857114fd048e0d2825a81ff12d462740f792ce36342e084c32b8e1e1c33281d701ee2edc0a7853d0a5903de2e081fd017e259c04184c308bd038619580e11671034699685230a0501ae3d1866900264cec07f804901a201ac0f985df0c861f2c5b0824901ee09dc1ea812f06ba0ad43b48f7880d707a40688669002603fc3d1933b02461c2440685b90d862d7437286e325620334035835d07aa07bc24281be83df1e8c99d801311da034433480ff07aa0d7432092db00920a9c21e8b21184e11a2091c1e901a2) (q (ReplayFast.packedGroup 6 0xac02d8343040a08aca0f828080b7012c2a34059821220f2015c0b5008e319c0258057003201b402c854700b6036414081691bf20684015405b808e122c14c405980922ce405a80470c62319c07e804b00da015c1e1801902fa09340a6872f0212412404a907f1fb20b0415787888093012c0368057003202d4023863118ce0114024837b01fa00141258281254e221418780af008e2a6c48c82b502ce24b428083af1ec21c3c4d98b3b16620764a508b3680af006405a80470046313c6ab81df01b62b22027cc4f0046077c0538ac8809702d4023863118ce004c3028beb017a498c16581010012013c33b8057031e06ec18b804a80af013c33b84a70c0a498c00480b5008e18c4633810100260b2c32785ab062e015cae380590cee02d4023804b0ffa0a6202cc04700461ff40da838d051d015e0278677016a011c302865b0c82006405e80050c62319c07e810124c62fac036827d008a20d420c84c503fa564442481690bb6032c10a8acc809f006405e8005016a011c31886050202319c0088681035a10640284045816a011c03680450c0a09dc36e4045816a011c6338045003219a40278b6105d6190c02c826f268e06b4028c421189d013e036827b009b01aca9b4045a6a2190c05a804704de01b446195e70701004633394d700da111405a80470cce535c3648011000a4a9c036827d005e571c0228547042e482c88c84b301fe30ba022c0b5008e1b24036824d0a3204ac1c940118022181405a80470cb61904217804c802300bc03686670d02535c8d695c7000a02d402382810d92319c318824b06960042017c64301463f0c35a401181ca1ff415a838d01c626844cd84b30fd50016008800f000a01b4a06828100be00bc35b804508420136627845e808b0044017800f00da0014a0682810472516c11e805f00b6015c05a804718ce19dc33a84c503fa15f42ac817102d20cf42de85db0aa201142a383d0805f01b40088005281a0a0411c823d016a011c6338667026a00bc251401180aa01b4044837b001e004413d804f00a20cfc02680b5008e1b24318927f28b609f4002824d1c7604c407685470842313c58d404d816a011c364863124fe516c036824d2b8e07f406286b70ab21b141f381b3071a013431d90728113013c036827b24fe014413e80b5020a1e9cae381fd18aa5644424937703da15640f485510c26189c253808d01121fc412f410580da0154028801104fa001405a8047049a319c318830f01fa03b441c84210a5e313c09882be81db09bc32080ec81fb004ca2a8543060103b633a81c5098902d600c806d024e00c405f86590cae1e7c009812f01da19d40a580fd004604143b48129033a02d40e7818b051506760e18e60825301b409380311a9e03f600981270cb2195c036803100321e7c0768675029604bc07e40ed825e02fc34086670106204c88183030aa603b472c412786ba0f5400c81272b8e319c09490d121ba07d40dc8423241a434a094c12718ce571c1ae83d5003204a4627412786ce049c0118a2113ea355c0da88271591052e0de81d4825312149068e66822b178411f8240809b434c82590b321ba4384026860f040608d434585f3045d03f605f95a7065a3aca036c06701fa1e9c11095c700da09640a5812903c501b611080fd2b8e578c0369375002602040ce811503560f5208ac0670cc6082c08a80fb213202fc18181b6833b03f403687a703fa07243c1867504a60674a1041c981fa1e9c0e4868080db03f43d3822126ea052c03c9377017e019c70382c700d9052e07e87a70cea072405f82090295072607e84c104420cf49b282e10f49052e033814a81fb072403380fd2205082603c937500ce0964107837c81fb0df49ba807901fa08340e4806704160824107c353069633c413785bf003e011c26782650c9203ccaf2420d84b203f20a5cc171d6503f60a5806701fa444a105c6752205052e0a581c900ce0824105838706fa1f2c137414b8392019c10491030e82196432b80130cea052c1c2420b8392082a104c6772205080602a841a839300644e684a70cce07220d4c28d015e23840248343017e011c0d28631061e0d3412d80390351052e32c8657029507e608b925505e507d639681b883c713440e6cc4f22050726a6b8386835b1e9c14441ab83160dfc26e83d4833f088c21f419380ce083208bc7490712045a0c5c6590cae36c42674187848e30cc0c582b1119d04c62768131076d0466a1b946e81af0f0406b4111822204620a7c0bf08b504460fa833103f103f607e804701fa15440888c55029d05ee057817b02ef0124364411194ee15ac53980fd02ee52840884177a9420dd2092c1cd0172352207eca1701fa15d453b40fd81fa29cc2a88a170ae615843448a7114da264c5348c1702a627c4537820914d613040924111870e03aa07ec5510ada2554491871b13ca03f42148a7511f64a243b0897b12fe1a940bb8a13096e1b4c1bb823b28fd03f638d88fb0cae1e7c32c897f00ce305c05f84b7220619d44e484ab07060dc475340d78f320724a2b40959cb23aec2808eaa807f00fc0cf8193035a078c1008187044e09ec2d880fd02c20444aab823707c2035c04a84890936027cad04111835a03f40b0838081fb067c0c982270b6206ac47b829b007e323ca6680fd041e0804023827b030e) (ReplayFast.packedGroup 6 0x38ec1ea863506ba0772028c0a70b29012633a800501d6240c928403b803a01e401d83b50087001413f86770cea19046748bb704de1c6c48181a28077001401bc0a7017d00c620f801d001200148bc80d91dfa02e4004922d00463032010c0230ff500760048169001201ec00e808d004200142628285017a305401793650abd00be32d86412b490086004843c803b002421d81cc801b002402891028013008400e80050062319c004932d005e1072004c00d006218c4633801d01ee00240098005097e102c0b691ad006e010c302860301b6038401d807903fe04bc1aa80490d6a3fdc0674049802605d424e844d0b4206341b54043801a00740188037097e20e4205816d001202fc32d86410d6a079c021806708bd010e03080f7000a03ac024913b0d92351c1334037801a12fc21f4031801a00c43cf82b900621e7c00e800d000a4cb43408437143900c600e80050cce2014996802f80aa287200ec00d01ee004c0028c53081a102400e86590cae174432a8a450b5e082a00ec00d0812001462980f7001218c400e86c7004202fc2ca8a37005e0384318803711d602ac01884f124f60e9201bcb51065a3b8a018c8eb01561a0c278402f801a03dc51b8595017e18c400480130c0a196c320802f028a13c40218058805f0cb44758ee280430014053401d801a10240028c5301ee002400e8beb0d92008413380c513b100860068005003610dc5128766803b0034204801d176e03dc0108437005e16440a7402f801a008421b8409000a314c07b8009005e1814301832b04ce031459c402f804201e400687b5004210dc27680f7083e0024002824d00ee00bc05e92830172072c1098210805f00340098009004210dc204801d176e283c41c817e804300343188409081a004c1ab8037059604040108005001a002421f8a1d033e19dc651818f26a60342010c005001a0d5c00e8c5301ee164437c401d800a314c26a86c90a29003600284f5000a00742e18667001a5164377802112060392006ca9100190086002801d0b86230c017800900260454945929f00de1a8401085ed0c821ad40f093d30621008600286670d021e7c41c8147118600bc8d6821b0c0a180c60a92a701c24fe4a9e401d8012004c00686211522578ca868cf50cce035432185d104de1ad432180050c62196c2738143182900360028a1a801303cc0048013000a01cc07b800d0f3e022c3aa875900621a1416c9103132e032a006c0e300e601dc0048013000a047c00e800d18a6008406380af16d9031e00280bd04fd0086071807300ee008409180be80430024039801d000a0034a2c8c53023e038c07b806100420042057c6430f6a03ec30280da801b00740398c670012047c0718055083a1ad40f3800c809303ac010cd3b01fd00363188013000a09fc006804907aa02e4863401d80e6319c004811f01c601dc02a8013000a20e400e841d0e421ad413a80cf04520f3200ec00501c609e41248009107246b4039811f00ee09340098021003a05fc05786691fc22592057c40918ce18c407b841f00aa001409982750f1a03bc96788db09da02bc5eb8540815f001413480b90a8e02ba010c0730812001407182790492002441c91ad18ce18c408f807701ee015400986c7004204cc13a806f018e13a40bc80a7272d02be1ad8210804320e48d680130cd202bc3c680cd004203c4270810d0b1604440a28b30819b005c06684e90c562312057ca2b080638b422d4073801200140768a91015e314c94580eb00e60aecaaa40ed81fa03b207fc97d2aaa0acc57f880e81fb038c302823101f9038e0718009000a0a1460a93db085e313c3f78a0681c710fc004c005001203cc071828312e62a42071c677086e53fc57c8200801303cc33b86750012133c07140fd800a0502004c0050cea004c3c086eb0caa09bc32180fd050a00247b040fd8dd6004c32a826f0c860014377843719ea286a079c079011903b6002827e815f578c3338523099e001405740e58cee038e678826e81b709fc0c940cb8a72091457340c5800a09141ad40b5875e0e340a883a8815f0f54053c0b901d5015e04c805681472cb45ad834716f902860b488f8812b107c0018168811b00140f54089852602842288391052e07b4007801704b901b618594c280bf0c2c90f405b82d223e4075405982060da497e4057807e4ab2025c4ad280d012601181df014a20e4075858d17c501160af8b2e80135034004940f0cee075c50e4037800a1ed401881ea805728b44f48377147100663b99138802303ac002c045000a015c0c880b5008e14cc002c0490096015c05a80470c62319c32780fd000a00ac00886770cea006401f817b068607041464019809601242a380048023012c0248005005602d4023863118ce03f402b80192206016448c824702ce004421689cd13c22e8a002c0b5008e18c463380fd0032001402b804500da2a6c01b80590022106421095e116ad016605a803f035100de1e18047049a0164af08ad721e2448c7ec8037247e0e2c40085711096447c14a92b720a643e412583510832074c24d862680b32c04953828102d2182c12583510832242c079849b0329001610280048057012459c80b5008e18c463380fd0096015c00c806d049a00ac01f80051232059c953818720920162015c019009602d4023863100da)))) (q (q (ReplayFast.packedGroup 6 0x1b2c23e8e38807b004c59b8a01136600f459c879b00a62cb403480a280a7004c59b803d167228b450089b300e6031c597947f112e02c43e68d57292d00f601e8a2d00262cdc4d98b3b009619a43338b2f09623e440c28c5111222c9c220888300f616549b5856e807702cc009c013038e2cb2009c9b3005e004c59883f50076014c03f809080a7107c0488053186100eeae38b2f136612bc0098a0101921e9c29f87c710c602140448afb14ce390c2208b352b0228b40978d3d0162033c72c4013ab8e2cbc4d984af01922804009853f027e1f1c59988831296054c516856f00b200c2009c7a7012200ec02880810e06198c00940cf82fa02fa066c7a70111032e0238b3a818f26cc2588073165d03164848b37015e278c4998937136628040349495112a225c3ee87cd014605f406180e9015202b405c944f027604e43c891e2818702bc4d98a0100d20494051c9b3145a21b40518254816b0bbc01840b3883e121c02140af8f361e6459c803d167500b601685a9015213143c887ad090e55d42c98435104a183420340a38b5226cc51681f101922cbc0398433121215b42d688970f9a355c63b40a18106012a04fc06b0e1902669599284807f00fc60f409380123092048c00902a9023e00485f880b3002402c408da85e0222045c0090cf50226004933a810b0024abc408180121c7a03ec00904a101ee3d1800903c901ce25f802e80bb008c5198868800b02fc0d8800500ba01cca10807f02a901ce12b838700ba02fc12b802f00e602f4021838100f6555c2fb849b013d01ce03980bd00fa00bc25f8257017e0e04a9b955704d101ce00280bf03620e7405b405d80e6107c12b80bf008e00fc0cf94d500f2093402e86cb0b91017602e8073801a01ecadc405d817e00fc0d885190a26011c0d28005022e017404c808100e608642f48d0d03f102065a38297021501ce06f807280fb095c1c3407b81be507a009c01308b901ce0098b4e80b7004c0b5405980261f7a02ad4830a99014e02887d92982001400687392459014600486a6809f368c001404b801252c2024c6a1010900f600980090e65007e00495790301004604d8010803700240418d57036a306c0274011958e267c4fa83d3158a51fc44b87cd023100364de800d03ee281a006c03d0022012c3658b750012006c1f58b730ea22cb45bf89bd189e15c40068b7900a228d45df80b10092007a028c57b223d003600d80090f4e4cec58483eb137a00340598aba80970044004801b0f4e4cec58483dd07d62dcc3308b2d007a2df45bf802f094e012c5bc8865129628d2025c9bd1292251c0a98a07011e2dda00dc011003600f43a88c4f005e2f2c47c8b7b137a07ec3a88b7d094e42bc5bb8b2d16fe012cadb91e116f9012e2a8815d1709006e01e80110ea22cb45bf8b7d137a23e40048b65296a1c4c00d8b7b0e6a07ec5ba802f2af2129c0c290af146a2ddc6e58b8526264f0a00dc01100121e9c99d8b0907d62dcc330803d005e1a9c50384a716e62dfc5b280a307b22cb45be89bd1292251c0478b771c76243446a8f96802300f44de801116121e7c6278abb00a22dec1dd801b009605ca028c9bd140e07dc008800907d62aec9b287bd137a2c24004800d16f20d140cc84108097011c3de403d80121e8c01e893c80931f2408e9544807b004c00487a3007a39f4127803d805e06fc0fe800907d61e8cac88161011201fc0048c4f10d100ee00494a88063002460d40038076012405e80092952012401e9293261e2ac401784a700620184001826d05e501261ca8009045a000e0048031127a1e7c00180b906ba0122001c009021e00bc4529303000645e462740498062002449e87950076018405c802b172e0e6ca1f4043898a00ba01dc0310012076a018c02f09861e9c0048031295219ec40687d902ae039a018c4c309821e9c004867b0fb2198c8bc8c4f217e433423e8ea724aa118c861402f801219f200fc0b1009500460088c24803700442539281116500365b98c4f03de390c9aa804a8013004400684a7001210e2008c00d094e00240028421189e029c05f922d0abd003600d800d097e004400980050116195c32c800901d6007c46e8120803f001400d800d097e004c008808b09ea03ac0b786590cee199c004818f099e0754061826b047e0482008c01b0cce002400884a501a635bc00684bf0cee001400f880d050e1b941258a1b09e9007e0068677000a006c33380090022129425f820700b60034002801b097e034c0048081254e507c0b182790122313c8bc8efd017250fc058802a8023003433b80050c82004c476801b0cce081c01784bf003e0044260800901724a4c4428449187a0d0451b8910805f006c00684bf189e1904002801311da004426086770cce081cace8bad13a62eac59c80d7017228f200fc01b0c820034002801311da004425f8009014100761e18d030c5e22ac456884510120fe465f8fcc8037006c006c0090872003200dc01d00361a3400d86770cea00740098005007616ac3c0802f003e098c05f9283034e4e9c182819b18ce024c03e8177016a0772017c03b0036007401880050ece04f4124804300920144627802e80a3006c0028767027a092402486310cea19dc2d5878104c2014c2a880610012004c03b80f700a203ac05c859102ea153c284801301fe) (ReplayFast.packedGroup 5 0xe01d801b00060d9c027800d008a00ec01784a700120174008404580121e8c0478b0e8057022c3ca804b00c2013c13e80730043029c075943f00422e5c41b802a8077071c00680510cca571c3d3808f0075010654a93e115c500960048b0e804301145044013804a004c020824d0012067c13d8077073a00bc95981490041009678c804100e60024012927b00bd0096023804100260934029847d005e012421b8e35213600942fd8057202900960438041086e38d40be88070f8a0094876404980a611f402491b080af09dc87682f920c90126029847d0082004c126909b087a18e4043827b20ca08cc8764047808e002402f4047808201cc93d80470cd24d4c674809303c20f549e980ab2339011e020807324f60124220802f09863034024804100e63a7c75b808f0f2a267c5478abd158a0b5489c4041805e011c029800d002600241858059008202541684041805e001402b8041017605a202cc053061600bc023800d04e60a02023c0530012473c7098479021e4862009c013001a011c14180530616010c152842e80a7002490f4013806e01cc004806d24f60b4423b9159008e004a024c00913cd004e50e8009087a4cbc04f801313ce5552023c009014e384c9ae805e808710f401ec16900190086185912123da42b4902802120d900ee916920d2b7100b60098009033e08b2009c4930fce4a2c99780ef0d4201bc3778293071e0124148853d0c32113c2da85d700e2029c2074001926624dc4d98009140207dc0098b37007a05f4a57802f00022cbc0398b2d015e03140349495018615942408895112e214c45e87cd0a7e02d408d80b916762ce4a518d4903e6044c09d802c8003004ca57803d166e26cc50081f7001224cc24380c900761e8c0218b3b0ad60744448889d10c602e4042808b0112197457d8a671bb647942208447166a011c029806504362c8c00080c11ca603d4121805e80a7004c59b94af00862cec2b589b3140207dc064803b0f46022c32e8ddb07f600f405c879928a648ecaae8b22808f26cc50081f7002652bc59b80431676074444b87cd0192297c03394088087011c01e403b807a032c4d98a0100262cdca578b3928fe2244441803d02fa00ec05c808501f22ccc6e58b3501d6110c22a9583070100ee4d98a010086018c0098b37295e2ce401d803d02fa24cc49b8b31017215ac06481f701f2234409687730dae1b5432886530692376a021c013166e2804a578b3928fe225c3e688950fba1e6c243804313660324017803d02fa07dc499893728ee03a459180a9015a011c05c8b3b275e03e40ac8137027604e459987910dde13b40968e3d0df6)) (q (ReplayFast.packedGroup 4 0x5245908033012e005c13d80050006141c00e4017806e000200ac01700324a0c000400b805e000403f8091003200e40cb8085094e00ac03980750042005405f800500b6538402a800b013200a2010c019005e00ac000807300fe055c045879501220184010402b8032009e06c8000804b02f4000401b817e000200cc019004e067c00040198002067c017800100fe0046048801a8003000400c806b019a004401784a70015004601280010012004403995a524f62d8413b93030002004403995a524f62d8411b806b24a100460088027ab720032012c001009a004600880a70012000413d93ed04e22d82008c0010cd203340158011005e129c030800100d60334004802504f6002c0d78b60804b00040668093144201ac013808d01fe03aa00cc001011a01ac02040038c220372000c025014200bc253803b000601f4220836702ae022c3ca8031004600b4000801b014a267c564809b00e61ec400c8abc805b00ec0da400380060a0c01780090086060c02295e3005a0942022c043005e0024249825080830e0411240038012000c58740118012492a001c003005e10dc2538073008a018401d80090046020c04781df00621e540da80a504a251fca3b84411122218c02086f31c7600440538a21151e200c55e401183be008c1b3923b1581) (q (ReplayFast.packedGroup 3 0xc00680050002002494690a6800f00340028009214e0004a6a821f043a175c003845300e6124c01e400da4f6540c005807300464264006400b800201e2002c02f006e01fc0008386800707ac000c01b014e000405e8005005e0004006800300fe0044adc40058002067c001c001000a0d9c001802f032e0214253800900c200e401384c300ea538404d800b0806004c09b810713a2025c28389f502b606243ee808f036a22543ca85b28027000401c81650017000401c94e1001202da001c001000600fc0008003014e307a001c019001613b400a8003000200bc01a922d0019000e0128001005e004c1268009083e) (ReplayFast.packedGroup 1 0x4800100ce06240018073001600f40018493005d000e0008767000249ec001838706fa1e8c37285ef08a6003c04e9353003e2932001c02f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33806 : (runProg 6 (evenMask 217) (s33806,get4 s33806 0) p33806).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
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
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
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
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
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
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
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
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h44 h72 h76 h86 h88 h90 h96 h98 h102 h108 h116 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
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
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33806 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,Z7242,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),(R (R Z7811 u44 44) u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1787,Z6030,Z1787,Z1787⟩,⟨(R u49 Z2551 49),(R Z6795 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3724,Z7411,(R (R Z192 u72 72) u76 76)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5296,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R u38 Z1945 38),(R (R Z6214 u44 44) u108 108),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u120 (R (R Z2910 u88 88) u116 116) 120),Z6913,(R u120 (R (R Z2910 u88 88) u116 116) 120),(R u120 (R (R Z2910 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4146 u32 32) u96 96),(R Z7544 u88 88),(R u65 Z440 65)⟩,⟨Z1248,Z5436,Z1248,Z1248⟩,⟨Z2156,Z6434,Z2156,Z2156⟩,⟨Z3110,Z7009,Z3110,Z3110⟩⟩,⟨⟨Z688,(R Z4753 u72 72),(R (R (R Z7692 u44 44) u98 98) u108 108),Z688⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5726 u32 32) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2384,(R (R Z6656 u44 44) u108 108),Z2384,Z2384⟩,⟨(R u127 Z3253 127),(R Z7131 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3547,Z7264,(R u65 Z34 65)⟩,⟨(R Z914 u90 90),(R (R (R Z5077 u32 32) u86 86) u96 96),(R (R (R Z7847 u44 44) u108 108) u116 116),(R Z914 u90 90)⟩,⟨Z1819,Z6071,Z1819,Z1819⟩,⟨(R u113 Z2636 113),Z6830,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3767,(R Z7471 u116 116),(R u65 Z238 65)⟩,⟨(R Z1072 u86 86),(R (R Z5333 u86 86) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2027,Z6292,Z2027,Z2027⟩,⟨(R u113 Z2958 113),Z6944,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z483,(R (R (R Z4271 u32 32) u86 86) u96 96),(R (R Z7564 u88 88) u116 116),Z483⟩,⟨Z1295,Z5502,Z1295,Z1295⟩,⟨(R Z2214 u44 44),Z6504,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3163 127),Z7032,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z709,(R (R Z4789 u72 72) u86 86),(R (R Z7726 u44 44) u108 108),Z709⟩,⟨Z1491,Z5764,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6688 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3293 127),(R (R Z7166 u44 44) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3633,(R Z7293 u88 88),(R u65 Z67 65)⟩,⟨Z961,Z5174,Z961,Z961⟩,⟨Z1871,(R Z6114 u88 88),Z1871,Z1871⟩,⟨(R u113 Z2732 113),(R (R Z6864 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3863,(R Z7503 u88 88),(R (R Z298 u86 86) u102 102)⟩,⟨Z1090,(R (R (R Z5367 u32 32) u86 86) u96 96),Z1090,Z1090⟩,⟨(R u120 Z2064 120),Z6348,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3003,(R (R Z6966 u44 44) u108 108),Z3003,Z3003⟩⟩,⟨⟨(R u15 Z531 15),Z4430,(R Z7631 u116 116),(R u15 Z531 15)⟩,⟨Z1343,(R Z5546 u90 90),Z1343,Z1343⟩,⟨Z2328,(R (R (R Z6552 u44 44) u98 98) u108 108),Z2328,Z2328⟩,⟨Z3211,Z7071,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4852 u32 32) u72 72) u96 96),(R (R Z7751 u98 98) u116 116),(R u15 Z727 15)⟩,⟨Z1519,Z5858,Z1519,Z1519⟩,⟨(R Z2505 u108 108),(R (R Z6726 u44 44) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3357,(R Z7199 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3675,Z7351,Z141⟩,⟨Z980,(R Z5225 u90 90),Z980,Z980⟩,⟨(R u38 Z1929 38),(R (R Z6152 u44 44) u108 108),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z2826 63),(R Z6891 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z367,(R (R Z3994 u72 72) u90 90),(R Z7521 u88 88),Z367⟩,⟨Z1168,(R Z5395 u86 86),Z1168,Z1168⟩,⟨Z2122,(R Z6387 u88 88),Z2122,Z2122⟩,⟨(R u127 Z3049 127),(R (R Z6987 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4548 u32 32) u96 96),Z7659,(R u15 Z620 15)⟩,⟨Z1390,(R (R Z5606 u32 32) u96 96),Z1390,Z1390⟩,⟨(R u38 Z2357 38),Z6608,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3227,Z7100,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z748 79),(R Z4899 u72 72),(R (R Z7777 u44 44) u108 108),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5978,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2531 113),(R Z6754 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3437,Z7218,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,Z7246,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z5004 u32 32) u76 76) u96 96),(R (R (R Z7824 u44 44) u108 108) u116 116),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1796,Z6042,Z1796,Z1796⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6802 u88 88),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩⟩,⟨⟨(R u1 Z206 1),Z3738,Z7432,(R u1 Z206 1)⟩,⟨Z1025,(R (R Z5313 u86 86) u90 90),Z1025,Z1025⟩,⟨Z1978,Z6219,Z1978,Z1978⟩,⟨(R u49 Z2920 49),Z6917,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4174,(R Z7550 u88 88),(R u65 Z449 65)⟩,⟨Z1274,(R (R Z5454 u32 32) u96 96),Z1274,Z1274⟩,⟨Z2168,Z6446,Z2168,Z2168⟩,⟨(R (R Z3121 u108 108) u116 116),Z7014,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z693,(R Z4761 u72 72),(R Z7696 u98 98),Z693⟩,⟨Z1447,(R (R Z5731 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2393,Z6667,Z2393,Z2393⟩,⟨(R u127 Z3258 127),(R (R Z7140 u44 44) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R (R Z7273 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z925,(R (R Z5091 u32 32) u96 96),(R Z7852 u116 116),Z925⟩,⟨Z1825,(R (R Z6083 u44 44) u108 108),Z1825,Z1825⟩,⟨Z2657,(R Z6836 u116 116),Z2657,Z2657⟩⟩,⟨⟨(R u38 Z251 38),Z3794,(R (R Z7482 u44 44) u108 108),(R u38 Z251 38)⟩,⟨Z1078,(R (R Z5339 u86 86) u90 90),Z1078,Z1078⟩,⟨(R u38 Z2031 38),Z6306,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2971,(R Z6948 u88 88),Z2971,Z2971⟩⟩,⟨⟨Z503,(R Z4294 u86 86),Z7577,Z503⟩,⟨Z1299,(R Z5522 u90 90),Z1299,Z1299⟩,⟨(R Z2236 u108 108),(R Z6522 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3175,Z7038,Z3175,Z3175⟩⟩,⟨⟨Z713,(R (R Z4795 u72 72) u86 86),Z7732,Z713⟩,⟨Z1496,Z5779,Z1496,Z1496⟩,⟨Z2454,(R Z6706 u116 116),Z2454,Z2454⟩,⟨Z3317,Z7176,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,(R Z7308 u88 88),(R u1 Z92 1)⟩,⟨Z967,(R (R Z5194 u86 86) u90 90),Z967,Z967⟩,⟨(R u38 Z1879 38),Z6123,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2743 113),(R (R Z6874 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3874,(R Z7508 u88 88),(R u15 Z309 15)⟩,⟨Z1094,(R (R (R Z5372 u32 32) u86 86) u96 96),Z1094,Z1094⟩,⟨Z2084,(R Z6359 u88 88),Z2084,Z2084⟩,⟨(R Z3013 u90 90),Z6973,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4515 u32 32) u96 96),(R (R Z7638 u44 44) u108 108),(R u79 Z556 79)⟩,⟨Z1366,(R Z5567 u90 90),Z1366,Z1366⟩,⟨Z2343,(R Z6562 u98 98),Z2343,Z2343⟩,⟨Z3215,(R Z7084 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4857 u32 32) u72 72) u96 96),(R Z7755 u98 98),(R u15 Z732 15)⟩,⟨Z1536,(R Z5943 u116 116),Z1536,Z1536⟩,⟨(R u49 Z2514 49),Z6731,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3393,(R Z7203 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z159,Z3684,(R (R (R Z7389 u44 44) u108 108) u116 116),Z159⟩,⟨Z984,(R (R Z5258 u32 32) u96 96),Z984,Z984⟩,⟨(R u38 Z1933 38),Z6163,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6899,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨Z375,(R Z4018 u72 72),(R (R (R (R Z7526 u44 44) u88 88) u98 98) u108 108),Z375⟩,⟨(R Z1179 u88 88),(R Z5401 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2134,(R Z6398 u88 88),Z2134,Z2134⟩,⟨(R u127 Z3057 127),Z6991,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z643,Z4570,(R (R Z7668 u44 44) u108 108),Z643⟩,⟨Z1397,(R (R Z5658 u32 32) u96 96),Z1397,Z1397⟩,⟨Z2361,Z6615,Z2361,Z2361⟩,⟨(R u63 Z3233 63),Z7107,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4910 u32 32) u76 76) u96 96),(R (R (R Z7788 u44 44) u108 108) u116 116),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5992 u98 98),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),Z6762,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3452,Z7226,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,(R (R (R Z7252 u44 44) u98 98) u108 108),(R u65 Z25 65)⟩,⟨Z864,(R (R (R Z5011 u32 32) u76 76) u96 96),(R Z7831 u116 116),Z864⟩,⟨Z1808,Z6050,Z1808,Z1808⟩,⟨(R u49 Z2598 49),(R (R Z6813 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3758,(R (R Z7439 u44 44) u108 108),(R u1 Z213 1)⟩,⟨Z1038,(R Z5320 u86 86),Z1038,Z1038⟩,⟨Z2002,Z6232,Z2002,Z2002⟩,⟨(R u113 Z2940 113),(R Z6932 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z459,(R (R Z4210 u32 32) u96 96),(R Z7556 u88 88),Z459⟩,⟨(R Z1286 u90 90),(R (R Z5459 u32 32) u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2183 u98 98) u108 108),Z6464,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u63 Z3127 63),Z7020,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z697,(R (R Z4770 u72 72) u90 90),Z7708,Z697⟩,⟨Z1470,(R (R Z5737 u32 32) u96 96),Z1470,Z1470⟩,⟨(R Z2398 u102 102),(R (R Z6676 u44 44) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3262 127),Z7154,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,Z7277,(R u1 Z42 1)⟩,⟨Z939,(R Z5108 u90 90),Z939,Z939⟩,⟨Z1834,(R Z6090 u116 116),Z1834,Z1834⟩,⟨Z2671,(R Z6842 u98 98),Z2671,Z2671⟩⟩,⟨⟨(R u38 Z262 38),Z3830,(R Z7489 u88 88),(R u38 Z262 38)⟩,⟨Z1082,(R Z5345 u86 86),Z1082,Z1082⟩,⟨Z2039,Z6320,Z2039,Z2039⟩,⟨Z2984,(R Z6952 u88 88),Z2984,Z2984⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4374 u90 90),Z7587,(R (R Z509 u76 76) u90 90)⟩,⟨Z1303,(R (R (R Z5535 u32 32) u90 90) u96 96),Z1303,Z1303⟩,⟨Z2241,(R Z6538 u98 98),Z2241,Z2241⟩,⟨Z3198,Z7042,Z3198,Z3198⟩⟩,⟨⟨Z717,(R (R Z4813 u72 72) u90 90),(R (R Z7738 u98 98) u116 116),Z717⟩,⟨Z1505,Z5821,Z1505,Z1505⟩,⟨Z2478,Z6714,Z2478,Z2478⟩,⟨Z3321,(R Z7185 u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,(R (R Z7317 u88 88) u116 116),(R u65 Z116 65)⟩,⟨Z972,(R Z5201 u86 86),Z972,Z972⟩,⟨(R Z1919 u102 102),Z6134,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u38 Z2761 38),(R Z6882 u116 116),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u79 Z343 79),Z3879,(R (R Z7512 u88 88) u98 98),(R u79 Z343 79)⟩,⟨Z1129,(R Z5377 u86 86),Z1129,Z1129⟩,⟨Z2108,(R Z6366 u88 88),Z2108,Z2108⟩,⟨(R Z3017 u90 90),(R Z6979 u116 116),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z579,(R (R Z4528 u32 32) u96 96),(R Z7644 u98 98),Z579⟩,⟨Z1375,(R Z5577 u90 90),Z1375,Z1375⟩,⟨Z2348,Z6572,Z2348,Z2348⟩,⟨Z3219,(R (R (R Z7090 u44 44) u88 88) u108 108),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z739 15),(R Z4864 u72 72),(R (R (R Z7761 u44 44) u98 98) u108 108),(R u15 Z739 15)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5959,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2522 49),Z6742,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3412,(R (R (R Z7210 u44 44) u88 88) u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z165,Z3699,(R Z7399 u88 88),Z165⟩,⟨Z988,(R (R Z5263 u32 32) u96 96),Z988,Z988⟩,⟨(R u38 Z1937 38),(R Z6179 u88 88),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z2850 127),Z6904,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z379,(R Z4054 u76 76),(R (R Z7530 u88 88) u98 98),Z379⟩,⟨Z1185,(R Z5410 u86 86),Z1185,Z1185⟩,⟨Z2142,(R Z6410 u98 98),Z2142,Z2142⟩,⟨Z3068,(R (R (R Z6996 u44 44) u98 98) u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4735 u72 72) u76 76) u86 86),(R (R Z7678 u44 44) u108 108),(R u79 Z648 79)⟩,⟨Z1404,Z5688,Z1404,Z1404⟩,⟨(R u38 Z2365 38),Z6626,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3239 63),(R (R Z7113 u44 44) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4926 u32 32) u76 76) u96 96),(R (R Z7798 u44 44) u108 108),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6010 u44 44) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2542 49),(R Z6779 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3458,Z7231,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3538,(R Z7256 u98 98),(R u65 Z29 65)⟩,⟨Z888,Z5066,(R (R (R Z7843 u44 44) u108 108) u116 116),Z888⟩,⟨Z1814,Z6059,Z1814,Z1814⟩,⟨(R u113 Z2632 113),(R Z6826 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3762,(R Z7446 u98 98),(R u65 Z227 65)⟩,⟨Z1063,(R (R Z5328 u86 86) u90 90),Z1063,Z1063⟩,⟨Z2009,(R (R Z6274 u44 44) u108 108),Z2009,Z2009⟩,⟨(R u113 Z2952 113),Z6937,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z473,(R Z4262 u86 86),(R (R (R Z7560 u44 44) u88 88) u108 108),Z473⟩,⟨Z1291,Z5466,Z1291,Z1291⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z6482 u116 116),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u127 Z3152 127),(R (R (R Z7028 u44 44) u108 108) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z705,(R (R Z4784 u72 72) u86 86),(R (R Z7718 u44 44) u108 108),Z705⟩,⟨Z1480,(R (R Z5749 u32 32) u96 96),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6682 u44 44) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3267 63),Z7162,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3602,(R (R Z7286 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z949,(R (R Z5146 u32 32) u96 96),Z949,Z949⟩,⟨(R (R (R Z1865 u98 98) u108 108) u116 116),Z6100,(R (R (R Z1865 u98 98) u108 108) u116 116),(R (R (R Z1865 u98 98) u108 108) u116 116)⟩,⟨(R u49 Z2707 49),(R Z6847 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3854,(R Z7499 u88 88),(R (R Z294 u72 72) u86 86)⟩,⟨Z1086,(R Z5356 u86 86),Z1086,Z1086⟩,⟨Z2048,Z6334,Z2048,Z2048⟩,⟨Z2992,(R Z6957 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z4380 u32 32) u90 90) u96 96),Z7604,(R u15 Z513 15)⟩,⟨Z1307,(R (R (R Z5540 u32 32) u90 90) u96 96),Z1307,Z1307⟩,⟨Z2318,(R Z6546 u98 98),Z2318,Z2318⟩,⟨Z3203,(R (R Z7048 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨Z721,(R Z4836 u72 72),(R Z7744 u98 98),Z721⟩,⟨Z1509,Z5839,Z1509,Z1509⟩,⟨(R Z2501 u108 108),Z6720,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3327,Z7191,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3665,(R Z7340 u116 116),(R u65 Z127 65)⟩,⟨Z976,(R Z5207 u86 86),Z976,Z976⟩,⟨(R u38 Z1925 38),Z6146,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u120 Z2790 120),(R Z6887 u88 88),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z356,(R (R Z3930 u32 32) u96 96),(R (R (R Z7517 u44 44) u88 88) u108 108),Z356⟩,⟨Z1153,(R Z5390 u86 86),Z1153,Z1153⟩,⟨Z2113,(R Z6379 u88 88),Z2113,Z2113⟩,⟨(R u63 Z3024 63),Z6983,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4536 u32 32) u96 96),(R (R Z7649 u98 98) u116 116),(R Z589 u44 44)⟩,⟨Z1382,Z5591,Z1382,Z1382⟩,⟨Z2352,Z6587,Z2352,Z2352⟩,⟨Z3223,Z7095,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z744 79),(R Z4881 u72 72),(R Z7765 u98 98),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5970,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),(R Z6750 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3432,(R Z7214 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3710,(R (R (R Z7406 u44 44) u88 88) u108 108),(R (R Z188 u72 72) u76 76)⟩,⟨Z999,Z5269,Z999,Z999⟩,⟨(R u38 Z1941 38),Z6202,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u120 (R Z2906 u116 116) 120),Z6908,(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4082 u76 76),(R Z7538 u88 88),(R u1 Z415 1)⟩,⟨(R Z1205 u56 56),(R Z5419 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2146,Z6426,Z2146,Z2146⟩,⟨(R Z3095 u44 44),(R Z7000 u98 98),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R (R Z4740 u32 32) u72 72) u76 76) u96 96),(R Z7685 u116 116),(R u79 Z659 79)⟩,⟨Z1414,(R (R Z5712 u32 32) u96 96),Z1414,Z1414⟩,⟨Z2377,(R (R Z6636 u44 44) u108 108),Z2377,Z2377⟩,⟨(R u127 Z3249 127),(R (R Z7123 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4945 u76 76) u86 86),(R Z7805 u116 116),(R u15 Z765 15)⟩,⟨Z1736,(R Z6019 u116 116),Z1736,Z1736⟩,⟨(R u49 Z2547 49),(R Z6790 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3464,Z7237,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3491,(R (R Z7243 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4969 u76 76) u90 90),Z7813,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1788,Z6034,Z1788,Z1788⟩,⟨(R u113 Z2572 113),(R (R Z6796 u88 88) u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3733,Z7412,(R (R Z193 u72 72) u76 76)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5297,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u38 Z1948 38),(R (R Z6215 u44 44) u108 108),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u120 (R (R Z2911 u88 88) u116 116) 120),(R Z6914 u116 116),(R u120 (R (R Z2911 u88 88) u116 116) 120),(R u120 (R (R Z2911 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4148 u32 32) u96 96),(R (R (R Z7547 u44 44) u88 88) u108 108),(R u65 Z441 65)⟩,⟨Z1259,Z5441,Z1259,Z1259⟩,⟨(R Z2158 u44 44),(R Z6438 u116 116),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z7011 u44 44) u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z689,(R (R Z4754 u72 72) u90 90),(R Z7693 u98 98),Z689⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5727 u32 32) u96 96),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2386,Z6659,Z2386,Z2386⟩,⟨(R u127 Z3254 127),(R (R (R Z7132 u44 44) u98 98) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z35,Z3553,Z7266,Z35⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5078 u86 86),(R (R Z7848 u44 44) u108 108),(R (R Z915 u86 86) u90 90)⟩,⟨Z1821,Z6078,Z1821,Z1821⟩,⟨(R Z2645 u116 116),Z6832,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u65 Z239 65),Z3773,Z7472,(R u65 Z239 65)⟩,⟨(R Z1074 u86 86),(R (R Z5334 u86 86) u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2028,(R Z6294 u88 88),Z2028,Z2028⟩,⟨Z2961,Z6945,Z2961,Z2961⟩⟩,⟨⟨Z484,(R (R (R Z4272 u32 32) u86 86) u96 96),(R (R Z7565 u88 88) u116 116),Z484⟩,⟨Z1296,(R (R (R Z5510 u32 32) u90 90) u96 96),Z1296,Z1296⟩,⟨Z2229,(R (R Z6514 u44 44) u108 108),Z2229,Z2229⟩,⟨(R u127 Z3164 127),Z7033,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z710,(R (R Z4791 u72 72) u86 86),(R Z7727 u116 116),Z710⟩,⟨Z1492,Z5772,Z1492,Z1492⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6690 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 (R u120 Z3295 120) 127),Z7169,(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3637,Z7296,(R u65 Z69 65)⟩,⟨Z964,Z5177,Z964,Z964⟩,⟨(R u38 Z1873 38),(R Z6115 u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2733 113),(R Z6866 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z3866,(R Z7504 u88 88),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1091,(R (R (R Z5368 u32 32) u86 86) u96 96),Z1091,Z1091⟩,⟨(R u120 Z2073 120),(R Z6350 u88 88),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3005,Z6967,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4470 u32 32) u96 96),(R Z7633 u98 98),(R u79 Z550 79)⟩,⟨Z1356,(R Z5547 u90 90),Z1356,Z1356⟩,⟨Z2329,(R Z6554 u98 98),Z2329,Z2329⟩,⟨Z3212,(R (R Z7077 u44 44) u108 108),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4853 u32 32) u72 72) u96 96),(R Z7752 u98 98),(R u15 Z728 15)⟩,⟨Z1520,Z5859,Z1520,Z1520⟩,⟨(R u49 Z2509 49),(R Z6728 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3359,Z7200,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z146,Z3680,(R Z7355 u98 98),Z146⟩,⟨Z981,(R Z5228 u90 90),Z981,Z981⟩,⟨(R u38 Z1930 38),Z6154,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6895,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨Z369,(R (R (R Z4006 u32 32) u72 72) u96 96),(R (R Z7522 u88 88) u98 98),Z369⟩,⟨Z1174,(R Z5396 u86 86),Z1174,Z1174⟩,⟨Z2130,(R (R Z6390 u88 88) u116 116),Z2130,Z2130⟩,⟨(R u127 Z3050 127),Z6988,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4550 u32 32) u96 96),Z7660,(R u15 Z621 15)⟩,⟨Z1392,(R (R Z5607 u32 32) u96 96),Z1392,Z1392⟩,⟨Z2358,(R (R Z6610 u44 44) u108 108),Z2358,Z2358⟩,⟨Z3228,(R (R Z7102 u44 44) u108 108),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z749 79),(R Z4900 u72 72),(R Z7779 u116 116),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5982,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2533 113),Z6757,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3439,Z7220,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,Z7247,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5005 u32 32) u76 76) u96 96),(R (R Z7826 u44 44) u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1798,Z6043,Z1798,Z1798⟩,⟨Z2594,(R (R Z6803 u88 88) u116 116),Z2594,Z2594⟩⟩,⟨⟨(R u1 Z207 1),Z3739,Z7433,(R u1 Z207 1)⟩,⟨Z1031,(R Z5314 u86 86),Z1031,Z1031⟩,⟨Z1989,Z6220,Z1989,Z1989⟩,⟨(R u49 Z2921 49),Z6921,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4190 u86 86),(R Z7551 u88 88),(R u65 Z450 65)⟩,⟨(R Z1282 u90 90),(R (R Z5456 u32 32) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2169,Z6450,Z2169,Z2169⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z7017 u44 44) u108 108),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z694,(R Z4764 u72 72),(R (R Z7700 u44 44) u108 108),Z694⟩,⟨Z1452,(R (R Z5733 u32 32) u96 96),Z1452,Z1452⟩,⟨(R Z2395 u102 102),Z6670,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3259 127),Z7144,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,Z7274,(R u1 Z39 1)⟩,⟨Z926,(R Z5103 u90 90),Z926,Z926⟩,⟨Z1828,(R (R Z6084 u44 44) u108 108),Z1828,Z1828⟩,⟨(R Z2668 u56 56),Z6837,(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R u38 Z256 38),Z3799,Z7484,(R u38 Z256 38)⟩,⟨Z1079,(R (R (R Z5341 u32 32) u86 86) u96 96),Z1079,Z1079⟩,⟨(R u38 Z2032 38),(R Z6310 u98 98),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2977,(R (R Z6949 u88 88) u98 98),Z2977,Z2977⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4298 u86 86),Z7581,(R (R Z506 u76 76) u90 90)⟩,⟨Z1300,(R Z5525 u90 90),Z1300,Z1300⟩,⟨(R Z2237 u108 108),Z6530,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3177,(R Z7039 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z714,(R (R Z4797 u72 72) u86 86),(R Z7733 u98 98),Z714⟩,⟨Z1497,Z5784,Z1497,Z1497⟩,⟨(R Z2475 u44 44),Z6710,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3318,Z7177,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3644,(R Z7309 u88 88),(R u1 Z100 1)⟩,⟨Z969,(R Z5195 u86 86),Z969,Z969⟩,⟨Z1897,Z6126,Z1897,Z1897⟩,⟨(R u113 Z2744 113),(R (R (R Z6875 u44 44) u108 108) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3875,(R (R Z7509 u88 88) u116 116),(R u15 Z320 15)⟩,⟨Z1095,(R Z5374 u86 86),Z1095,Z1095⟩,⟨Z2104,(R (R Z6362 u88 88) u98 98),Z2104,Z2104⟩,⟨(R Z3014 u90 90),Z6974,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4516 u32 32) u96 96),(R Z7640 u116 116),(R u79 Z557 79)⟩,⟨Z1369,(R Z5568 u90 90),Z1369,Z1369⟩,⟨Z2344,(R Z6563 u98 98),Z2344,Z2344⟩,⟨Z3216,(R (R Z7085 u88 88) u98 98),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4858 u32 32) u72 72) u96 96),(R Z7758 u98 98),(R u15 Z734 15)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),Z5951,(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2515 49),Z6735,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3394,(R Z7204 u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z160,Z3686,(R (R Z7391 u44 44) u108 108),Z160⟩,⟨Z985,(R (R Z5260 u32 32) u96 96),Z985,Z985⟩,⟨(R u38 Z1934 38),Z6166,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2846 127),Z6900,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z376,(R Z4030 u72 72),(R (R Z7527 u88 88) u98 98),Z376⟩,⟨(R Z1180 u88 88),(R Z5402 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2135,(R Z6400 u88 88),Z2135,Z2135⟩,⟨(R u127 Z3061 127),(R Z6993 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4586,Z7672,(R u79 Z645 79)⟩,⟨Z1398,(R (R Z5659 u32 32) u96 96),Z1398,Z1398⟩,⟨(R u38 Z2362 38),Z6616,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3234 63),(R Z7108 u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4911 u76 76),Z7793,(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5994,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2538 113),Z6763,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3454,Z7227,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3519,(R Z7253 u98 98),(R u65 Z26 65)⟩,⟨Z875,(R Z5059 u90 90),(R (R Z7833 u44 44) u108 108),Z875⟩,⟨Z1809,Z6051,Z1809,Z1809⟩,⟨(R u49 Z2606 49),Z6817,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3759,(R Z7441 u116 116),(R u65 Z221 65)⟩,⟨Z1044,(R Z5323 u86 86),Z1044,Z1044⟩,⟨Z2004,(R Z6240 u88 88),Z2004,Z2004⟩,⟨(R u113 Z2943 113),Z6934,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z463,Z4222,(R (R (R Z7557 u44 44) u88 88) u108 108),Z463⟩,⟨Z1287,(R (R Z5460 u32 32) u96 96),Z1287,Z1287⟩,⟨(R (R Z2184 u98 98) u108 108),(R (R Z6474 u44 44) u108 108),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u63 Z3128 63),Z7021,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z702,(R (R (R Z4773 u32 32) u72 72) u96 96),Z7710,Z702⟩,⟨Z1471,(R (R Z5743 u32 32) u96 96),Z1471,Z1471⟩,⟨(R Z2399 u102 102),(R (R (R Z6678 u44 44) u108 108) u116 116),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3263 127),Z7157,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3593,(R (R Z7283 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z940,(R (R Z5127 u32 32) u96 96),Z940,Z940⟩,⟨Z1837,Z6094,Z1837,Z1837⟩,⟨(R Z2672 u56 56),(R (R (R Z6843 u44 44) u98 98) u108 108),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R u38 Z263 38),Z3843,(R Z7490 u88 88),(R u38 Z263 38)⟩,⟨Z1083,(R Z5351 u86 86),Z1083,Z1083⟩,⟨(R u38 Z2041 38),Z6326,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2989,(R (R (R Z6954 u44 44) u88 88) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R Z510 u90 90),(R (R (R Z4377 u32 32) u90 90) u96 96),(R (R (R Z7592 u44 44) u98 98) u108 108),(R Z510 u90 90)⟩,⟨Z1304,(R (R (R Z5536 u32 32) u90 90) u96 96),Z1304,Z1304⟩,⟨Z2295,(R Z6539 u98 98),Z2295,Z2295⟩,⟨Z3199,(R Z7043 u98 98),Z3199,Z3199⟩⟩,⟨⟨Z718,(R (R (R (R Z4815 u32 32) u72 72) u90 90) u96 96),(R Z7740 u98 98),Z718⟩,⟨Z1506,Z5823,Z1506,Z1506⟩,⟨(R Z2479 u44 44),Z6716,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3324,(R Z7188 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3654,(R Z7319 u88 88),(R u65 Z117 65)⟩,⟨Z973,(R Z5202 u86 86),Z973,Z973⟩,⟨(R Z1920 u102 102),Z6138,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u38 Z2770 38),Z6883,(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u79 Z344 79),Z3880,(R Z7513 u88 88),(R u79 Z344 79)⟩,⟨Z1130,(R Z5378 u86 86),Z1130,Z1130⟩,⟨Z2109,(R Z6367 u88 88),Z2109,Z2109⟩,⟨Z3018,Z6980,Z3018,Z3018⟩⟩,⟨⟨Z586,(R (R Z4530 u32 32) u96 96),(R Z7645 u98 98),Z586⟩,⟨Z1376,(R Z5580 u90 90),Z1376,Z1376⟩,⟨Z2349,(R (R Z6582 u44 44) u108 108),Z2349,Z2349⟩,⟨Z3220,(R Z7091 u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z741 15),(R Z4866 u72 72),(R (R (R Z7762 u44 44) u98 98) u108 108),(R u15 Z741 15)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5960,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2524 49),Z6747,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3417,(R Z7211 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z167,Z3703,(R Z7400 u88 88),Z167⟩,⟨Z989,(R (R Z5264 u32 32) u96 96),Z989,Z989⟩,⟨(R u38 Z1938 38),Z6190,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u127 Z2852 127),Z6905,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z406,(R (R Z4058 u76 76) u86 86),(R Z7532 u88 88),Z406⟩,⟨Z1188,(R Z5413 u86 86),Z1188,Z1188⟩,⟨Z2143,Z6414,Z2143,Z2143⟩,⟨Z3071,(R Z6997 u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4737 u72 72) u76 76) u90 90),(R (R (R Z7679 u44 44) u108 108) u116 116),(R u79 Z656 79)⟩,⟨Z1408,(R (R Z5709 u32 32) u96 96),Z1408,Z1408⟩,⟨(R u38 Z2366 38),Z6628,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3241 63),Z7117,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4938 u76 76) u86 86) u90 90),Z7799,(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6011 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2543 49),Z6782,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3460,(R (R Z7233 u44 44) u108 108),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3540,Z7258,(R u65 Z30 65)⟩,⟨Z889,Z5068,(R (R Z7844 u44 44) u108 108),Z889⟩,⟨Z1815,(R Z6062 u98 98),Z1815,Z1815⟩,⟨(R u113 Z2633 113),Z6827,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,(R (R Z7450 u98 98) u116 116),(R u65 Z232 65)⟩,⟨Z1064,(R (R (R (R Z5329 u32 32) u86 86) u90 90) u96 96),Z1064,Z1064⟩,⟨Z2010,(R (R Z6275 u44 44) u108 108),Z2010,Z2010⟩,⟨(R u113 Z2953 113),Z6939,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z475,(R Z4266 u86 86),(R (R Z7561 u88 88) u116 116),Z475⟩,⟨Z1292,Z5484,Z1292,Z1292⟩,⟨Z2189,(R Z6494 u98 98),Z2189,Z2189⟩,⟨(R u127 Z3153 127),(R (R Z7029 u44 44) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z706,(R (R (R Z4785 u72 72) u86 86) u90 90),(R (R Z7723 u44 44) u108 108),Z706⟩,⟨Z1481,(R (R Z5752 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6683 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),(R (R Z7163 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,Z7288,(R u65 Z63 65)⟩,⟨Z950,(R (R Z5147 u32 32) u96 96),Z950,Z950⟩,⟨(R (R Z1867 u98 98) u116 116),Z6102,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u49 Z2719 49),Z6849,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3858,(R Z7500 u88 88),(R (R Z295 u72 72) u102 102)⟩,⟨Z1087,(R (R (R Z5363 u32 32) u86 86) u96 96),Z1087,Z1087⟩,⟨(R Z2055 u56 56),Z6335,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2994,(R Z6958 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z517 15),(R Z4395 u90 90),Z7617,(R u15 Z517 15)⟩,⟨Z1308,(R (R (R Z5541 u32 32) u90 90) u96 96),Z1308,Z1308⟩,⟨Z2319,(R Z6548 u98 98),Z2319,Z2319⟩,⟨Z3208,(R Z7050 u116 116),Z3208,Z3208⟩⟩,⟨⟨Z722,(R (R (R Z4838 u32 32) u72 72) u96 96),(R Z7746 u98 98),Z722⟩,⟨Z1510,Z5848,Z1510,Z1510⟩,⟨(R Z2502 u108 108),(R Z6721 u98 98),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3328,Z7193,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3670,Z7342,(R u65 Z128 65)⟩,⟨Z977,(R (R Z5211 u32 32) u96 96),Z977,Z977⟩,⟨(R u38 Z1926 38),Z6147,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6888,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z359,(R Z3978 u72 72),(R Z7518 u88 88),Z359⟩,⟨Z1154,(R Z5391 u86 86),Z1154,Z1154⟩,⟨Z2115,(R (R (R Z6382 u44 44) u88 88) u108 108),Z2115,Z2115⟩,⟨(R u63 Z3025 63),Z6984,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4538 u32 32) u96 96),(R Z7650 u98 98),(R Z590 u44 44)⟩,⟨Z1383,(R (R Z5598 u32 32) u96 96),Z1383,Z1383⟩,⟨(R u38 Z2353 38),Z6588,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3224,Z7096,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z745 79),(R Z4887 u72 72),(R (R Z7766 u98 98) u116 116),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5974 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),Z6751,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3433,Z7215,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3716,(R (R Z7408 u88 88) u116 116),(R (R Z189 u72 72) u76 76)⟩,⟨Z1004,Z5275,Z1004,Z1004⟩,⟨(R u38 Z1942 38),Z6203,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u120 (R (R Z2907 u88 88) u116 116) 120),Z6909,(R u120 (R (R Z2907 u88 88) u116 116) 120),(R u120 (R (R Z2907 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u1 Z426 1),Z4122,(R Z7539 u88 88),(R u1 Z426 1)⟩,⟨Z1235,(R (R (R Z5420 u32 32) u90 90) u96 96),Z1235,Z1235⟩,⟨Z2153,(R (R Z6430 u44 44) u108 108),Z2153,Z2153⟩,⟨(R Z3096 u44 44),Z7001,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4744 u72 72) u76 76),Z7687,(R u79 Z660 79)⟩,⟨Z1429,(R (R Z5713 u32 32) u96 96),Z1429,Z1429⟩,⟨Z2378,(R Z6643 u116 116),Z2378,Z2378⟩,⟨(R u127 Z3250 127),Z7126,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4948 u76 76) u86 86),(R (R Z7808 u44 44) u108 108),(R u15 Z767 15)⟩,⟨Z1765,Z6023,Z1765,Z1765⟩,⟨(R u49 Z2548 49),Z6791,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3465,(R Z7238 u98 98),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3493,Z7244,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4980 u32 32) u76 76) u96 96),(R Z7815 u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1789,Z6035,Z1789,Z1789⟩,⟨(R u113 Z2574 113),(R Z6799 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z194,Z3735,Z7423,Z194⟩,⟨(R (R Z1022 u88 88) u116 116),Z5309,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R u38 Z1950 38),(R (R Z6216 u44 44) u108 108),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2912,Z6915,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z446 65),Z4150,(R Z7548 u88 88),(R u65 Z446 65)⟩,⟨Z1260,(R (R Z5443 u32 32) u96 96),Z1260,Z1260⟩,⟨(R Z2159 u44 44),Z6442,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3119 u116 116),Z7012,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z690,(R (R (R Z4757 u32 32) u72 72) u96 96),(R (R Z7694 u98 98) u116 116),Z690⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z5728 u32 32) u96 96),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2387,Z6660,Z2387,Z2387⟩,⟨(R u127 Z3256 127),(R Z7133 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3555,(R (R Z7267 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z917,(R Z5081 u86 86),(R Z7849 u116 116),Z917⟩,⟨Z1822,Z6079,Z1822,Z1822⟩,⟨Z2655,(R (R Z6834 u44 44) u108 108),Z2655,Z2655⟩⟩,⟨⟨Z244,Z3774,(R (R (R Z7480 u44 44) u108 108) u116 116),Z244⟩,⟨Z1075,(R (R Z5335 u86 86) u90 90),Z1075,Z1075⟩,⟨Z2029,(R Z6295 u88 88),Z2029,Z2029⟩,⟨Z2965,(R Z6946 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z485,(R Z4282 u86 86),Z7567,Z485⟩,⟨Z1297,(R Z5514 u90 90),Z1297,Z1297⟩,⟨Z2230,(R (R Z6515 u44 44) u108 108),Z2230,Z2230⟩,⟨(R u127 Z3165 127),(R Z7034 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z711,(R (R Z4792 u72 72) u86 86),Z7728,Z711⟩,⟨Z1494,Z5773,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6695,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3296 127),(R Z7171 u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z88,Z3639,Z7305,Z88⟩,⟨Z965,Z5179,Z965,Z965⟩,⟨(R u38 Z1874 38),Z6118,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2738 113),Z6868,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z300,Z3868,(R Z7505 u88 88),Z300⟩,⟨Z1092,(R (R (R Z5369 u32 32) u86 86) u96 96),Z1092,Z1092⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z6354 u88 88),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨Z3008,Z6971,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4472 u32 32) u96 96),Z7634,(R u79 Z551 79)⟩,⟨Z1357,(R Z5550 u90 90),Z1357,Z1357⟩,⟨Z2330,(R Z6555 u98 98),Z2330,Z2330⟩,⟨Z3213,(R Z7082 u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4854 u32 32) u72 72) u96 96),(R Z7753 u98 98),(R u15 Z730 15)⟩,⟨Z1525,Z5879,Z1525,Z1525⟩,⟨(R u49 Z2510 49),Z6729,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3378,Z7201,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z152,Z3682,(R (R Z7359 u98 98) u116 116),Z152⟩,⟨Z982,(R (R Z5236 u32 32) u96 96),Z982,Z982⟩,⟨(R u38 Z1931 38),(R Z6158 u116 116),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 (R u120 Z2837 120) 127),(R (R Z6896 u44 44) u108 108),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨Z372,(R (R (R Z4008 u32 32) u72 72) u96 96),(R (R Z7523 u88 88) u98 98),Z372⟩,⟨(R Z1176 u88 88),(R Z5398 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2131,(R (R Z6391 u88 88) u116 116),Z2131,Z2131⟩,⟨(R u127 Z3051 127),(R Z6989 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4552 u32 32) u96 96),(R (R Z7662 u44 44) u108 108),(R u15 Z622 15)⟩,⟨Z1393,(R (R Z5653 u32 32) u96 96),Z1393,Z1393⟩,⟨(R u38 Z2359 38),(R (R Z6611 u44 44) u108 108),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3229,(R Z7104 u116 116),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z750 79),(R Z4904 u76 76),Z7781,(R u79 Z750 79)⟩,⟨Z1659,Z5986,Z1659,Z1659⟩,⟨(R u113 Z2534 113),(R (R Z6759 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3445,(R (R Z7222 u44 44) u108 108),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R Z7249 u98 98),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5008 u32 32) u76 76) u96 96),Z7829,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1799,(R Z6046 u88 88),Z1799,Z1799⟩,⟨(R u49 Z2596 49),(R Z6805 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3741,(R Z7434 u98 98),(R u1 Z211 1)⟩,⟨Z1032,(R Z5315 u86 86),Z1032,Z1032⟩,⟨Z1999,(R Z6222 u116 116),Z1999,Z1999⟩,⟨(R u49 Z2930 49),(R (R Z6927 u44 44) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4198 u90 90),(R (R (R Z7552 u44 44) u88 88) u108 108),(R u65 Z452 65)⟩,⟨(R Z1283 u90 90),(R (R Z5457 u32 32) u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2172,(R Z6454 u98 98),Z2172,Z2172⟩,⟨(R (R Z3123 u108 108) u116 116),Z7018,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z695,(R Z4766 u72 72),(R Z7702 u116 116),Z695⟩,⟨Z1464,(R (R Z5734 u32 32) u96 96),Z1464,Z1464⟩,⟨(R Z2396 u102 102),(R (R Z6674 u44 44) u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3260 127),(R (R Z7147 u44 44) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3579,(R Z7275 u116 116),(R u1 Z40 1)⟩,⟨Z934,(R (R (R Z5104 u32 32) u90 90) u96 96),Z934,Z934⟩,⟨Z1830,Z6086,Z1830,Z1830⟩,⟨(R Z2669 u56 56),(R Z6839 u98 98),(R Z2669 u56 56),(R Z2669 u56 56)⟩⟩,⟨⟨(R u38 Z260 38),Z3800,(R Z7486 u116 116),(R u38 Z260 38)⟩,⟨Z1080,(R Z5342 u86 86),Z1080,Z1080⟩,⟨(R u38 Z2034 38),(R Z6312 u98 98),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2978,(R Z6950 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4326 u32 32) u96 96),(R (R Z7583 u44 44) u108 108),(R Z507 u76 76)⟩,⟨Z1301,(R (R (R Z5532 u32 32) u90 90) u96 96),Z1301,Z1301⟩,⟨(R Z2238 u108 108),(R Z6534 u98 98),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3188,Z7040,Z3188,Z3188⟩⟩,⟨⟨Z715,(R (R Z4798 u72 72) u86 86),(R Z7734 u98 98),Z715⟩,⟨Z1499,Z5788,Z1499,Z1499⟩,⟨(R Z2476 u44 44),Z6712,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3319,(R Z7178 u98 98),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3645,(R Z7311 u88 88),(R u1 Z104 1)⟩,⟨Z970,(R (R (R Z5197 u32 32) u86 86) u96 96),Z970,Z970⟩,⟨Z1912,(R Z6130 u98 98),Z1912,Z1912⟩,⟨(R u113 Z2745 113),(R (R Z6876 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3876,(R Z7510 u88 88),(R u79 Z340 79)⟩,⟨Z1096,(R Z5375 u86 86),Z1096,Z1096⟩,⟨Z2105,(R (R Z6363 u88 88) u98 98),Z2105,Z2105⟩,⟨(R Z3015 u90 90),Z6975,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4522 u32 32) u96 96),Z7641,(R Z562 u76 76)⟩,⟨Z1370,(R Z5571 u90 90),Z1370,Z1370⟩,⟨Z2345,(R Z6566 u98 98),Z2345,Z2345⟩,⟨Z3217,(R Z7087 u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z735 15),(R Z4860 u72 72),(R (R (R Z7759 u44 44) u98 98) u108 108),(R u15 Z735 15)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z5954,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2518 49),Z6736,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3395,(R (R Z7205 u88 88) u98 98),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z161,Z3690,(R Z7395 u116 116),Z161⟩,⟨Z986,(R (R Z5261 u32 32) u96 96),Z986,Z986⟩,⟨(R u38 Z1935 38),Z6174,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u127 Z2847 127),Z6902,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z377,(R Z4034 u72 72),(R (R (R Z7528 u88 88) u98 98) u116 116),Z377⟩,⟨Z1181,(R Z5404 u86 86),Z1181,Z1181⟩,⟨Z2136,Z6402,Z2136,Z2136⟩,⟨(R u127 Z3062 127),(R Z6994 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4634,(R (R Z7673 u44 44) u108 108),(R u79 Z646 79)⟩,⟨Z1402,(R (R Z5662 u32 32) u96 96),Z1402,Z1402⟩,⟨(R u38 Z2363 38),Z6622,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3237 63),Z7111,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4921 u76 76) u86 86),(R Z7794 u116 116),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5998,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2540 113),(R (R Z6774 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3455,(R Z7228 u98 98),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3528,(R (R Z7254 u98 98) u116 116),(R u65 Z27 65)⟩,⟨Z886,Z5060,(R (R Z7836 u44 44) u108 108),Z886⟩,⟨Z1812,Z6054,Z1812,Z1812⟩,⟨(R u49 Z2609 49),Z6818,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3760,Z7442,(R u65 Z225 65)⟩,⟨Z1046,(R Z5326 u86 86),Z1046,Z1046⟩,⟨Z2006,(R Z6256 u98 98),Z2006,Z2006⟩,⟨(R u113 Z2946 113),Z6935,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z471,Z4246,(R (R (R (R Z7558 u44 44) u88 88) u108 108) u116 116),Z471⟩,⟨Z1289,(R (R Z5462 u32 32) u96 96),Z1289,Z1289⟩,⟨(R (R Z2186 u98 98) u108 108),(R (R Z6475 u44 44) u108 108),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u63 Z3140 63),Z7026,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z703,(R Z4774 u72 72),(R Z7715 u116 116),Z703⟩,⟨Z1478,(R (R Z5746 u32 32) u96 96),Z1478,Z1478⟩,⟨(R Z2400 u102 102),(R (R (R Z6679 u44 44) u108 108) u116 116),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3264,(R (R Z7158 u44 44) u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,(R (R (R Z7284 u44 44) u108 108) u116 116),(R u1 Z44 1)⟩,⟨Z941,(R (R Z5138 u32 32) u96 96),Z941,Z941⟩,⟨(R Z1840 u44 44),Z6095,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R Z2673 u56 56),(R (R Z6845 u98 98) u116 116),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R u38 Z267 38),Z3847,(R (R Z7491 u88 88) u98 98),(R u38 Z267 38)⟩,⟨Z1084,(R (R (R Z5352 u32 32) u86 86) u96 96),Z1084,Z1084⟩,⟨(R u38 Z2043 38),(R (R Z6330 u44 44) u108 108),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2990,(R Z6955 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z4378 u32 32) u90 90) u96 96),(R Z7593 u98 98),(R (R Z511 u76 76) u90 90)⟩,⟨Z1305,(R (R (R Z5537 u32 32) u90 90) u96 96),Z1305,Z1305⟩,⟨Z2300,(R Z6540 u98 98),Z2300,Z2300⟩,⟨Z3200,Z7044,Z3200,Z3200⟩⟩,⟨⟨Z719,(R (R Z4816 u72 72) u90 90),(R Z7741 u98 98),Z719⟩,⟨Z1507,Z5824,Z1507,Z1507⟩,⟨Z2494,(R Z6717 u88 88),Z2494,Z2494⟩,⟨Z3325,Z7189,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3661,Z7320,(R u65 Z118 65)⟩,⟨Z974,(R Z5204 u86 86),Z974,Z974⟩,⟨(R Z1922 u102 102),Z6139,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u38 Z2773 38),Z6884,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u79 Z346 79),Z3881,(R Z7514 u88 88),(R u79 Z346 79)⟩,⟨Z1133,(R Z5380 u86 86),Z1133,Z1133⟩,⟨Z2110,(R Z6371 u88 88),Z2110,Z2110⟩,⟨(R u63 Z3019 63),Z6981,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4532 u32 32) u96 96),(R Z7646 u98 98),(R Z587 u44 44)⟩,⟨Z1377,(R Z5583 u90 90),Z1377,Z1377⟩,⟨(R u38 Z2350 38),(R (R Z6583 u44 44) u108 108),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3221,(R Z7093 u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z742 79),(R Z4877 u72 72),(R (R Z7763 u98 98) u116 116),(R u79 Z742 79)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),Z5962,(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2525 113),Z6748,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3418,(R (R Z7212 u88 88) u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z177,Z3704,(R (R Z7401 u88 88) u98 98),Z177⟩,⟨Z990,(R (R Z5266 u32 32) u96 96),Z990,Z990⟩,⟨(R u38 Z1939 38),(R Z6194 u98 98),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u120 Z2888 120),Z6906,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4078 u32 32) u76 76) u96 96),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u1 Z411 1)⟩,⟨Z1194,(R Z5414 u86 86),Z1194,Z1194⟩,⟨Z2144,Z6418,Z2144,Z2144⟩,⟨Z3086,(R (R Z6998 u98 98) u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4738 u72 72) u76 76),(R (R Z7680 u44 44) u108 108),(R u79 Z657 79)⟩,⟨Z1409,(R (R Z5710 u32 32) u96 96),Z1409,Z1409⟩,⟨(R u38 Z2368 38),(R (R Z6634 u44 44) u108 108),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3247 63),(R Z7118 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R (R Z4941 u32 32) u76 76) u86 86) u96 96),Z7801,(R u15 Z762 15)⟩,⟨(R u38 Z1723 38),(R (R Z6012 u44 44) u108 108),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2544 49),(R Z6783 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3462,(R Z7235 u116 116),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3542,(R (R Z7260 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R (R Z911 u86 86) u90 90),Z5071,(R (R Z7845 u44 44) u108 108),(R (R Z911 u86 86) u90 90)⟩,⟨Z1817,Z6066,Z1817,Z1817⟩,⟨(R u113 Z2634 113),Z6828,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3764,(R Z7451 u98 98),(R u65 Z233 65)⟩,⟨(R Z1070 u86 86),(R (R Z5330 u86 86) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2016,(R (R Z6276 u44 44) u108 108),Z2016,Z2016⟩,⟨(R u113 Z2955 113),(R (R Z6941 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z478,(R (R (R Z4269 u32 32) u86 86) u96 96),(R Z7562 u88 88),Z478⟩,⟨Z1293,Z5489,Z1293,Z1293⟩,⟨(R Z2211 u44 44),(R Z6496 u98 98),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3154 127),(R (R Z7030 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z707,(R (R Z4787 u72 72) u86 86),(R (R (R Z7724 u44 44) u108 108) u116 116),Z707⟩,⟨Z1482,Z5761,Z1482,Z1482⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6686 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3291 127),(R (R (R Z7164 u44 44) u108 108) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R Z7290 u116 116),(R u65 Z64 65)⟩,⟨Z951,Z5155,Z951,Z951⟩,⟨(R (R (R Z1868 u98 98) u108 108) u116 116),Z6103,(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R (R Z1868 u98 98) u108 108) u116 116)⟩,⟨(R u113 Z2727 113),(R (R Z6851 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3860,(R Z7501 u88 88),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1088,(R (R (R Z5365 u32 32) u86 86) u96 96),Z1088,Z1088⟩,⟨Z2061,(R Z6338 u116 116),Z2061,Z2061⟩,⟨Z2997,Z6960,Z2997,Z2997⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4426 u32 32) u96 96),(R (R Z7623 u44 44) u108 108),(R u15 Z518 15)⟩,⟨Z1314,(R Z5544 u90 90),Z1314,Z1314⟩,⟨Z2326,(R (R (R Z6550 u44 44) u98 98) u108 108),Z2326,Z2326⟩,⟨Z3209,Z7052,Z3209,Z3209⟩⟩,⟨⟨Z723,(R (R (R Z4849 u32 32) u72 72) u96 96),(R (R (R Z7749 u44 44) u98 98) u108 108),Z723⟩,⟨Z1517,Z5849,Z1517,Z1517⟩,⟨(R Z2503 u108 108),Z6722,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3351,Z7195,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3671,(R Z7343 u98 98),(R u65 Z129 65)⟩,⟨Z978,(R Z5222 u90 90),Z978,Z978⟩,⟨(R u38 Z1927 38),(R (R Z6150 u44 44) u108 108),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2806,Z6889,Z2806,Z2806⟩⟩,⟨⟨Z365,(R Z3982 u72 72),(R (R Z7519 u88 88) u116 116),Z365⟩,⟨Z1155,(R Z5392 u86 86),Z1155,Z1155⟩,⟨Z2116,(R (R (R Z6383 u44 44) u88 88) u108 108),Z2116,Z2116⟩,⟨(R u63 Z3037 63),Z6985,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4540 u32 32) u96 96),(R Z7651 u98 98),(R Z591 u44 44)⟩,⟨Z1388,(R (R Z5601 u32 32) u96 96),Z1388,Z1388⟩,⟨Z2355,(R Z6590 u116 116),Z2355,Z2355⟩,⟨Z3225,(R Z7097 u98 98),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z746 79),(R Z4894 u72 72),(R (R Z7767 u98 98) u116 116),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5975 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2529 113),Z6752,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3434,Z7216,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3718,(R Z7409 u88 88),(R Z190 u72 72)⟩,⟨Z1010,Z5276,Z1010,Z1010⟩,⟨(R u38 Z1943 38),Z6204,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u120 (R (R Z2908 u88 88) u116 116) 120),Z6910,(R u120 (R (R Z2908 u88 88) u116 116) 120),(R u120 (R (R Z2908 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4126 u86 86),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u65 Z434 65)⟩,⟨Z1236,(R Z5424 u90 90),Z1236,Z1236⟩,⟨Z2154,(R (R Z6431 u44 44) u108 108),Z2154,Z2154⟩,⟨(R Z3097 u44 44),(R (R Z7004 u44 44) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z671,(R (R Z4749 u72 72) u76 76),(R Z7689 u98 98),Z671⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z5715 u32 32) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2380,(R (R Z6654 u44 44) u108 108),Z2380,Z2380⟩,⟨(R u127 Z3251 127),Z7127,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4951 u76 76) u86 86),(R (R (R Z7809 u44 44) u108 108) u116 116),(R u79 Z788 79)⟩,⟨Z1770,Z6026,Z1770,Z1770⟩,⟨(R u49 Z2549 49),(R Z6793 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3467,Z7239,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R Z7245 u116 116),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5002 u32 32) u76 76) u96 96),(R (R Z7823 u44 44) u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1791,Z6036,Z1791,Z1791⟩,⟨(R u113 Z2576 113),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3737,(R (R Z7429 u44 44) u108 108),(R u1 Z200 1)⟩,⟨Z1023,Z5312,Z1023,Z1023⟩,⟨Z1977,Z6218,Z1977,Z1977⟩,⟨(R u49 Z2917 49),Z6916,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4158,(R (R Z7549 u88 88) u116 116),(R u65 Z447 65)⟩,⟨Z1273,Z5447,Z1273,Z1273⟩,⟨(R Z2162 u44 44),Z6444,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3120 u108 108),(R Z7013 u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z692,(R Z4758 u72 72),(R Z7695 u98 98),Z692⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5730 u32 32) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2390,(R Z6662 u116 116),Z2390,Z2390⟩,⟨(R u127 Z3257 127),(R Z7136 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3566,Z7268,(R u1 Z37 1)⟩,⟨Z922,(R Z5084 u86 86),(R Z7850 u116 116),Z922⟩,⟨Z1824,(R (R Z6082 u44 44) u108 108),Z1824,Z1824⟩,⟨Z2656,Z6835,Z2656,Z2656⟩⟩,⟨⟨Z247,Z3793,(R (R Z7481 u44 44) u108 108),Z247⟩,⟨Z1077,(R (R Z5336 u86 86) u90 90),Z1077,Z1077⟩,⟨Z2030,Z6298,Z2030,Z2030⟩,⟨Z2966,(R Z6947 u88 88),Z2966,Z2966⟩⟩,⟨⟨Z492,(R Z4290 u86 86),(R (R Z7573 u44 44) u108 108),Z492⟩,⟨Z1298,(R (R (R Z5521 u32 32) u90 90) u96 96),Z1298,Z1298⟩,⟨Z2235,(R (R Z6516 u44 44) u108 108),Z2235,Z2235⟩,⟨(R u127 Z3166 127),Z7036,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z712,(R (R Z4794 u72 72) u86 86),(R Z7730 u116 116),Z712⟩,⟨Z1495,Z5775,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6702 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 (R u120 Z3298 120) 127),(R Z7174 u88 88),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,(R Z7307 u88 88),(R u1 Z91 1)⟩,⟨Z966,Z5189,Z966,Z966⟩,⟨(R u38 Z1875 38),Z6121,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u113 Z2739 113),Z6873,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3873,(R (R (R Z7507 u44 44) u88 88) u108 108),(R u15 Z308 15)⟩,⟨Z1093,(R (R (R Z5371 u32 32) u86 86) u96 96),Z1093,Z1093⟩,⟨Z2083,(R Z6358 u88 88),Z2083,Z2083⟩,⟨Z3012,(R Z6972 u98 98),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4513 u32 32) u96 96),Z7636,(R u79 Z555 79)⟩,⟨Z1364,(R Z5561 u90 90),Z1364,Z1364⟩,⟨Z2342,(R (R Z6558 u98 98) u116 116),Z2342,Z2342⟩,⟨Z3214,(R Z7083 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4855 u32 32) u72 72) u96 96),(R (R (R Z7754 u44 44) u98 98) u108 108),(R u15 Z731 15)⟩,⟨(R Z1526 u32 32),(R (R Z5934 u44 44) u108 108),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u49 Z2511 49),Z6730,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3392,(R Z7202 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z158,Z3683,(R (R Z7378 u44 44) u108 108),Z158⟩,⟨Z983,(R (R Z5247 u32 32) u96 96),Z983,Z983⟩,⟨(R u38 Z1932 38),Z6162,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6897,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨Z374,(R Z4010 u72 72),(R (R Z7524 u88 88) u98 98),Z374⟩,⟨(R Z1177 u88 88),(R Z5399 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2133,(R Z6394 u88 88),Z2133,Z2133⟩,⟨(R u127 Z3056 127),Z6990,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4562,Z7665,(R u15 Z634 15)⟩,⟨Z1394,(R (R Z5656 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2360,(R (R Z6612 u44 44) u108 108),Z2360,Z2360⟩,⟨(R u63 Z3232 63),Z7106,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4905 u76 76) u86 86),(R (R Z7787 u44 44) u108 108),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5990 u98 98),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2536 113),(R Z6761 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3451,(R Z7224 u116 116),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,(R Z7250 u98 98),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5010 u32 32) u76 76) u96 96),(R Z7830 u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1800,(R Z6047 u88 88),Z1800,Z1800⟩,⟨(R u49 Z2597 49),(R Z6808 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3756,Z7435,(R u1 Z212 1)⟩,⟨Z1037,(R (R (R Z5316 u32 32) u86 86) u96 96),Z1037,Z1037⟩,⟨Z2001,Z6230,Z2001,Z2001⟩,⟨(R u49 Z2932 49),Z6930,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z455,Z4206,(R Z7553 u88 88),Z455⟩,⟨(R Z1285 u90 90),(R (R Z5458 u32 32) u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2181,Z6458,Z2181,Z2181⟩,⟨Z3124,(R Z7019 u116 116),Z3124,Z3124⟩⟩,⟨⟨Z696,(R (R Z4768 u72 72) u86 86),(R (R Z7707 u44 44) u108 108),Z696⟩,⟨Z1465,(R (R Z5736 u32 32) u96 96),Z1465,Z1465⟩,⟨Z2397,(R (R Z6675 u44 44) u108 108),Z2397,Z2397⟩,⟨(R u127 Z3261 127),(R (R Z7153 u44 44) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,Z7276,(R u1 Z41 1)⟩,⟨Z935,(R Z5105 u90 90),Z935,Z935⟩,⟨Z1831,Z6087,Z1831,Z1831⟩,⟨(R Z2670 u56 56),(R Z6841 u98 98),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z261,Z3823,Z7488,Z261⟩,⟨Z1081,(R Z5344 u86 86),Z1081,Z1081⟩,⟨Z2037,Z6314,Z2037,Z2037⟩,⟨Z2981,(R Z6951 u88 88),Z2981,Z2981⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4328 u32 32) u96 96),Z7584,(R (R Z508 u76 76) u90 90)⟩,⟨Z1302,(R (R (R Z5534 u32 32) u90 90) u96 96),Z1302,Z1302⟩,⟨(R Z2240 u108 108),(R Z6536 u98 98),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3197,Z7041,Z3197,Z3197⟩⟩,⟨⟨Z716,(R (R (R Z4802 u32 32) u72 72) u96 96),(R (R (R Z7736 u44 44) u98 98) u108 108),Z716⟩,⟨Z1500,Z5817,Z1500,Z1500⟩,⟨(R Z2477 u44 44),Z6713,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3320,(R (R Z7183 u44 44) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,(R (R (R Z7315 u44 44) u88 88) u108 108),(R u65 Z115 65)⟩,⟨Z971,(R Z5198 u86 86),Z971,Z971⟩,⟨(R Z1918 u102 102),(R Z6132 u98 98),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2753,(R (R Z6877 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z341 79),Z3878,(R Z7511 u88 88),(R u79 Z341 79)⟩,⟨Z1102,(R Z5376 u86 86),Z1102,Z1102⟩,⟨Z2107,(R (R Z6364 u88 88) u98 98),Z2107,Z2107⟩,⟨(R Z3016 u90 90),(R (R Z6977 u44 44) u108 108),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z567,(R (R Z4524 u32 32) u96 96),Z7642,Z567⟩,⟨Z1371,(R Z5573 u90 90),Z1371,Z1371⟩,⟨Z2347,(R Z6568 u98 98),Z2347,Z2347⟩,⟨Z3218,(R Z7088 u88 88),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z737 15),(R Z4861 u72 72),(R (R (R (R Z7760 u44 44) u98 98) u108 108) u116 116),(R u15 Z737 15)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5958,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2521 49),(R Z6738 u98 98),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3397,(R Z7208 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z164,Z3697,(R Z7398 u88 88),Z164⟩,⟨Z987,(R (R Z5262 u32 32) u96 96),Z987,Z987⟩,⟨(R u38 Z1936 38),(R Z6178 u88 88),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u127 Z2849 127),(R Z6903 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z378,(R Z4046 u72 72),(R (R Z7529 u88 88) u98 98),Z378⟩,⟨Z1183,(R Z5408 u86 86),Z1183,Z1183⟩,⟨Z2141,Z6406,Z2141,Z2141⟩,⟨(R u127 Z3063 127),(R Z6995 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4733 u72 72) u76 76),Z7677,(R u79 Z647 79)⟩,⟨Z1403,Z5665,Z1403,Z1403⟩,⟨Z2364,Z6623,Z2364,Z2364⟩,⟨(R u63 Z3238 63),Z7112,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4923 u76 76) u90 90),(R Z7795 u116 116),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6003,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,(R Z6776 u116 116),Z2541,Z2541⟩,⟨Z3456,Z7229,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3536,(R Z7255 u98 98),(R u65 Z28 65)⟩,⟨Z887,(R (R Z5062 u32 32) u96 96),Z7839,Z887⟩,⟨Z1813,Z6058,Z1813,Z1813⟩,⟨(R u49 Z2610 49),(R (R Z6824 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3761,Z7443,(R u65 Z226 65)⟩,⟨Z1048,(R (R Z5327 u86 86) u90 90),Z1048,Z1048⟩,⟨Z2007,Z6264,Z2007,Z2007⟩,⟨(R u113 Z2947 113),(R Z6936 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z472,(R (R Z4258 u86 86) u90 90),(R (R (R Z7559 u44 44) u88 88) u108 108),Z472⟩,⟨Z1290,(R (R Z5463 u32 32) u96 96),Z1290,Z1290⟩,⟨(R Z2187 u98 98),(R (R Z6476 u44 44) u108 108),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u127 Z3151 127),(R (R Z7027 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z704,(R Z4776 u72 72),Z7717,Z704⟩,⟨Z1479,(R (R Z5748 u32 32) u96 96),Z1479,Z1479⟩,⟨Z2401,(R (R (R Z6680 u44 44) u108 108) u116 116),Z2401,Z2401⟩,⟨(R u63 Z3265 63),Z7159,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,(R (R Z7285 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z948,(R (R Z5141 u32 32) u96 96),Z948,Z948⟩,⟨Z1851,Z6098,Z1851,Z1851⟩,⟨Z2700,(R Z6846 u98 98),Z2700,Z2700⟩⟩,⟨⟨Z268,Z3848,(R (R (R Z7496 u44 44) u88 88) u108 108),Z268⟩,⟨Z1085,(R Z5353 u86 86),Z1085,Z1085⟩,⟨(R u38 Z2045 38),(R (R Z6331 u44 44) u108 108),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2991,(R (R Z6956 u88 88) u116 116),Z2991,Z2991⟩⟩,⟨⟨Z512,(R (R (R Z4379 u32 32) u90 90) u96 96),(R Z7596 u98 98),Z512⟩,⟨Z1306,(R (R (R Z5538 u32 32) u90 90) u96 96),Z1306,Z1306⟩,⟨Z2316,(R Z6543 u98 98),Z2316,Z2316⟩,⟨Z3201,Z7046,Z3201,Z3201⟩⟩,⟨⟨Z720,(R (R Z4819 u72 72) u90 90),(R (R (R Z7743 u44 44) u98 98) u108 108),Z720⟩,⟨Z1508,Z5833,Z1508,Z1508⟩,⟨Z2495,Z6719,Z2495,Z2495⟩,⟨Z3326,Z7190,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3663,(R (R Z7338 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z975,(R Z5206 u86 86),Z975,Z975⟩,⟨Z1923,Z6142,Z1923,Z1923⟩,⟨(R u120 Z2781 120),Z6886,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R Z349 u72 72),Z3884,(R Z7515 u88 88),(R Z349 u72 72)⟩,⟨Z1150,(R Z5381 u86 86),Z1150,Z1150⟩,⟨Z2112,(R Z6372 u88 88),Z2112,Z2112⟩,⟨(R u63 Z3023 63),(R Z6982 u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4534 u32 32) u96 96),(R (R (R Z7647 u44 44) u98 98) u108 108),(R Z588 u44 44)⟩,⟨Z1381,(R (R Z5587 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2351,(R (R Z6584 u44 44) u108 108),Z2351,Z2351⟩,⟨Z3222,(R Z7094 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z743 79),(R Z4879 u72 72),(R Z7764 u98 98),(R u79 Z743 79)⟩,⟨Z1553,Z5963,Z1553,Z1553⟩,⟨(R u113 Z2526 113),Z6749,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3420,(R Z7213 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z183,Z3708,(R Z7404 u88 88),Z183⟩,⟨Z998,(R (R Z5267 u32 32) u96 96),Z998,Z998⟩,⟨(R u38 Z1940 38),(R Z6196 u98 98),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u120 Z2899 120),(R Z6907 u98 98),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4080 u32 32) u76 76) u96 96),(R (R Z7536 u88 88) u116 116),(R u1 Z414 1)⟩,⟨(R (R Z1204 u32 32) u56 56),(R Z5417 u86 86),(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨Z2145,Z6420,Z2145,Z2145⟩,⟨(R Z3094 u44 44),(R Z6999 u98 98),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4739 u72 72) u76 76),(R (R Z7681 u44 44) u108 108),(R u79 Z658 79)⟩,⟨Z1410,(R (R Z5711 u32 32) u96 96),Z1410,Z1410⟩,⟨Z2375,(R (R Z6635 u44 44) u108 108),Z2375,Z2375⟩,⟨(R u127 Z3248 127),Z7121,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4942 u76 76) u86 86),Z7802,(R u15 Z763 15)⟩,⟨(R u38 Z1729 38),(R Z6018 u116 116),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2545 49),Z6786,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3463,Z7236,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3546,Z7263,(R u65 Z32 65)⟩,⟨(R (R Z912 u86 86) u90 90),(R (R Z5074 u86 86) u90 90),(R (R (R Z7846 u44 44) u108 108) u116 116),(R (R Z912 u86 86) u90 90)⟩,⟨Z1818,Z6070,Z1818,Z1818⟩,⟨(R u113 Z2635 113),(R Z6829 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3765,Z7454,(R u65 Z237 65)⟩,⟨(R Z1071 u86 86),(R (R Z5332 u86 86) u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2024,Z6280,Z2024,Z2024⟩,⟨(R u113 Z2956 113),(R Z6943 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z482,(R (R (R Z4270 u32 32) u86 86) u96 96),(R Z7563 u88 88),Z482⟩,⟨Z1294,Z5499,Z1294,Z1294⟩,⟨(R Z2212 u44 44),Z6498,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3162 127),(R Z7031 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z708,(R (R (R (R Z4788 u32 32) u72 72) u86 86) u96 96),(R (R Z7725 u44 44) u108 108),Z708⟩,⟨Z1490,Z5762,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6687 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R u120 Z3292 120) 127),(R (R Z7165 u44 44) u108 108),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,(R Z7291 u116 116),(R u65 Z66 65)⟩,⟨Z952,Z5166,Z952,Z952⟩,⟨(R (R (R Z1870 u98 98) u108 108) u116 116),Z6110,(R (R (R Z1870 u98 98) u108 108) u116 116),(R (R (R Z1870 u98 98) u108 108) u116 116)⟩,⟨(R u113 Z2731 113),(R Z6853 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z3861,(R (R Z7502 u88 88) u98 98),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1089,(R (R (R Z5366 u32 32) u86 86) u96 96),Z1089,Z1089⟩,⟨(R u120 Z2062 120),Z6346,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3002,(R Z6961 u98 98),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4428 u32 32) u96 96),(R (R Z7626 u44 44) u108 108),(R u15 Z519 15)⟩,⟨Z1341,(R Z5545 u90 90),Z1341,Z1341⟩,⟨Z2327,(R (R (R Z6551 u44 44) u98 98) u108 108),Z2327,Z2327⟩,⟨Z3210,(R Z7068 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4851 u32 32) u72 72) u96 96),(R Z7750 u98 98),(R u15 Z726 15)⟩,⟨Z1518,Z5853,Z1518,Z1518⟩,⟨Z2504,Z6724,Z2504,Z2504⟩,⟨Z3352,(R (R Z7197 u44 44) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3672,(R (R Z7348 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z979,(R (R (R Z5224 u32 32) u90 90) u96 96),Z979,Z979⟩,⟨(R u38 Z1928 38),(R (R Z6151 u44 44) u108 108),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u63 Z2820 63),Z6890,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z366,(R (R Z3986 u72 72) u86 86),(R Z7520 u88 88),Z366⟩,⟨Z1167,(R Z5393 u86 86),Z1167,Z1167⟩,⟨Z2121,(R (R (R Z6384 u44 44) u88 88) u108 108),Z2121,Z2121⟩,⟨(R u127 Z3045 127),Z6986,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z618,(R (R Z4546 u32 32) u96 96),(R (R Z7655 u44 44) u108 108),Z618⟩,⟨Z1389,(R (R Z5604 u32 32) u96 96),Z1389,Z1389⟩,⟨(R u38 Z2356 38),Z6598,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3226,Z7098,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z747 79),(R Z4897 u72 72),(R Z7768 u98 98),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5976 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2530 113),Z6753,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3436,(R Z7217 u98 98),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3719,(R Z7410 u88 88),(R Z191 u76 76)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5294,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u38 Z1944 38),Z6210,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u120 (R Z2909 u88 88) 120),(R (R Z6912 u44 44) u108 108),(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4134 u90 90),(R Z7542 u88 88),(R u65 Z437 65)⟩,⟨Z1247,(R (R Z5432 u32 32) u96 96),Z1247,Z1247⟩,⟨Z2155,(R (R Z6432 u44 44) u108 108),Z2155,Z2155⟩,⟨Z3101,Z7007,Z3101,Z3101⟩⟩,⟨⟨Z676,(R Z4751 u72 72),(R Z7690 u98 98),Z676⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5716 u32 32) u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2381,(R (R Z6655 u44 44) u108 108),Z2381,Z2381⟩,⟨(R u127 Z3252 127),(R Z7130 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z4955 u32 32) u76 76) u96 96),(R (R Z7810 u44 44) u108 108),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨Z1786,Z6028,Z1786,Z1786⟩,⟨(R u49 Z2550 49),(R Z6794 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3488,Z7241,Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33806 ok33806)
