import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s38029 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 107764957872176) (lf 57349)) (node (lf 1564827) (lf 1080963977066709046) (lf 1098959680723877908) (lf 1564827)) (node (lf 1564855) (lf 837755296490618908) (lf 1564855) (lf 1564855)) (node (lf 778331) (lf 9298239982621621616704) (lf 778331) (lf 778331))) (node (node (lf 9740061028098951421956) (lf 3227955) (lf 1098979471933562936) (lf 9740061028098951421956)) (node (lf 3825541129) (lf 1134986279256260624) (lf 846770192460939306) (lf 3825541129)) (node (lf 1053955576127045770) (lf 100066832859176) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66528037642281) (lf 8043744303011894837332) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 82208726765350394861289480) (lf 3473755) (lf 1044949469739343952) (lf 82208726765350394861289480)) (node (lf 11289668611578937106450) (lf 8855391997673941401616) (lf 9002857882564526833714) (lf 11289668611578937106450)) (node (lf 120410953392339) (lf 131953073193006) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679219) (lf 1044940126038065160) (lf 7852679219) (lf 7852679219))) (node (node (lf 31337759285257) (lf 89619862323216) (lf 9002902895471056437256) (lf 31337759285257)) (node (lf 66524279119913) (lf 12482723864) (lf 66524279119913) (lf 66524279119913)) (node (lf 8120885333) (lf 138546787385396) (lf 8120885333) (lf 8120885333)) (node (lf 16846250171) (lf 891817739512496148) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597579) (lf 3244301) (lf 120952655151152) (lf 1597579)) (node (lf 6509830161) (lf 105564055797824) (lf 9002839851673342902292) (lf 6509830161)) (node (lf 565315) (lf 9297996768450533867548) (lf 565315) (lf 565315)) (node (lf 843843) (lf 14227865684) (lf 843843) (lf 843843))) (node (node (lf 13624254603) (lf 3506491) (lf 1098981670956818492) (lf 13624254603)) (node (lf 1400875) (lf 783705503489703952) (lf 936846584397054000) (lf 1400875)) (node (lf 61028331806795) (lf 11275272232) (lf 61028331806795) (lf 61028331806795)) (node (lf 8255266891) (lf 119854821277786) (lf 8255266891) (lf 8255266891))) (node (node (lf 1204243) (lf 3342691) (lf 1099000919389798492) (lf 1204243)) (node (lf 4094074931) (lf 85767007469592) (lf 8117450199120411656248) (lf 4094074931)) (node (lf 6241820755) (lf 1135002771931267118) (lf 6241820755) (lf 6241820755)) (node (lf 68727597867061) (lf 122604942131212) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14698111115) (lf 10939531288) (lf 846753699786522636) (lf 14698111115)) (node (lf 67624059232299) (lf 14362001432) (lf 67624059232299) (lf 67624059232299)) (node (lf 50033349713947) (lf 1135007169977778230) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980549853) (lf 1044957719029415956) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 13221568645) (lf 3440925) (lf 1004413779524010034) (lf 13221568645)) (node (lf 56627600613383) (lf 131952334995532) (lf 8117504222524730900500) (lf 56627600613383)) (node (lf 116561454579844) (lf 981870486714155036) (lf 116561454579844) (lf 116561454579844)) (node (lf 8929278100447367282850) (lf 16912449656) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731940491) (lf 3162439) (lf 1044942872669577284) (lf 9731940491)) (node (lf 1548429) (lf 1080943082922737680) (lf 1044938474622779440) (lf 1548429)) (node (lf 8191291231262545068174) (lf 8855419032465845207080) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 138554573144292) (lf 860264503768612872) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 1220629) (lf 3309941) (lf 6936642379230459625480) (lf 1220629)) (node (lf 31339772796951) (lf 1080956277062172696) (lf 8560172059089269456956) (lf 31339772796951)) (node (lf 51132995510293) (lf 12885426228) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147507) (lf 909804096918732812) (lf 8121147507) (lf 8121147507))) (node (node (lf 103914386186389) (lf 1134996726765027356) (lf 7674692288364302270476) (lf 103914386186389)) (node (lf 9224227824150619963546) (lf 963886874261880856) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555817037) (lf 954865383637680186) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105595) (lf 1004423674323501094) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11208302727) (lf 3162407) (lf 882810542673657912) (lf 11208302727)) (node (lf 8486322024707362447522) (lf 138549404860536) (lf 7674674288259443916838) (lf 8486322024707362447522)) (node (lf 1035941177349128326) (lf 85769960816668) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7986815079) (lf 119853210615884) (lf 7986815079) (lf 7986815079))) (node (node (lf 9731956871) (lf 3211601) (lf 1098987173548294214) (lf 9731956871)) (node (lf 62125695688745) (lf 9298023783451228373008) (lf 1044949469739221040) (lf 62125695688745)) (node (lf 12396644407632502292496) (lf 819750797746552878) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1974385) (lf 882780300131205128) (lf 1974385) (lf 1974385))) (node (node (lf 954848892909928580) (lf 3408255) (lf 882780298319101960) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 102258474123288) (lf 8117504248913009967172) (lf 9076653869361651826838)) (node (lf 1098995421161226388) (lf 6443073588) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121032761) (lf 1004393986301149204) (lf 8121032761) (lf 8121032761))) (node (node (lf 8117414157133615939724) (lf 100066497314868) (lf 6936723450620822208532) (lf 8117414157133615939724)) (node (lf 139101174472891) (lf 131949449314328) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725718491165) (lf 105559559340096) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105473) (lf 945860936517435434) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 155655) (lf 3293443) (lf 108858027065392) (lf 155655)) (node (lf 1826967) (lf 12483584058) (lf 7674647256766074994708) (lf 1826967)) (node (lf 96716463925156082222497824) (lf 954848888547082268) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1827031) (lf 14362001484) (lf 1827031) (lf 1827031))) (node (node (lf 79174032212100) (lf 3391797) (lf 1004410481660166204) (lf 79174032212100)) (node (lf 57728186064937) (lf 702640713149677584) (lf 9002812842170206535722) (lf 57728186064937)) (node (lf 51132727140427) (lf 105564391079976) (lf 51132727140427) (lf 51132727140427)) (node (lf 13282196222757368004648) (lf 9298140914424935563348) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 114908697059469) (lf 3293533) (lf 1004423677276291154) (lf 114908697059469)) (node (lf 133603213631667) (lf 981863890047156240) (lf 9002947954557074407474) (lf 133603213631667)) (node (lf 120410819158163) (lf 1080959575597350958) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577896691) (lf 1098983321566609416) (lf 16577896691) (lf 16577896691))) (node (node (lf 84626873552489231146975240) (lf 95668450738200) (lf 8560226073697495678984) (lf 84626873552489231146975240)) (node (lf 66524816023577) (lf 105558217064472) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120967253) (lf 8855301946572114755638) (lf 8120967253) (lf 8120967253)) (node (lf 68727329235005) (lf 909808494965243924) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 872488965) (lf 3457297) (lf 134153237332016) (lf 872488965)) (node (lf 12953329809) (lf 1135012670153392192) (lf 7674692292762348781588) (lf 12953329809)) (node (lf 1614019) (lf 864776898415689756) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 119861129461846) (lf 1925349) (lf 1925349))) (node (node (lf 13624369291) (lf 3375425) (lf 1004411581708681284) (lf 13624369291)) (node (lf 1342130966160039946) (lf 7822203192758487072784) (lf 882806686598234160) (lf 1342130966160039946)) (node (lf 100949364644900102929465358) (lf 981877083783921704) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1925323) (lf 138546787582048) (lf 1925323) (lf 1925323))) (node (node (lf 5570256915) (lf 3309929) (lf 5460866824533992112136) (lf 5570256915)) (node (lf 64324987412501) (lf 981870486713761816) (lf 7674755362948341383224) (lf 64324987412501)) (node (lf 51132995625029) (lf 837769590141796404) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676557187077582389300) (lf 860288693293219852) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 15944730714125) (lf 138549404860440) (lf 990868890009862156) (lf 15944730714125)) (node (lf 94902964506261946789871642) (lf 16912449560) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 138003542139091) (lf 864793389479493690) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513900345000124) (lf 1004396186532397094) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 882786900221427845) (lf 3359007) (lf 945860937054306354) (lf 882786900221427845)) (node (lf 10846928735012546469894) (lf 1080977171206242382) (lf 9003056024455457079316) (lf 10846928735012546469894)) (node (lf 1630279) (lf 927827291588378652) (lf 1630279) (lf 1630279)) (node (lf 860261) (lf 113256140750924) (lf 860261) (lf 860261))) (node (node (lf 10537279629) (lf 3293511) (lf 1099000917779185732) (lf 10537279629)) (node (lf 25841409253391) (lf 819734303461523472) (lf 936856480001851440) (lf 25841409253391)) (node (lf 1712209) (lf 1134999473396383784) (lf 1712209) (lf 1712209)) (node (lf 7449960495) (lf 666607518017028104) (lf 7449960495) (lf 7449960495))) (node (node (lf 83417800140907063963435012) (lf 3449251) (lf 8559955857719852957704) (lf 83417800140907063963435012)) (node (lf 93696104730989123407855654) (lf 864786790262095896) (lf 8117477222917199183932) (lf 93696104730989123407855654)) (node (lf 134705007206611) (lf 1080969471201902644) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880279) (lf 945832893937762316) (lf 16577880279) (lf 16577880279))) (node (node (lf 88521223348365) (lf 864783498371137576) (lf 7674728317161321299980) (lf 88521223348365)) (node (lf 35738222026781) (lf 1135023662652096536) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718605901) (lf 981886981401952314) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105535) (lf 93464864096298) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11208417415) (lf 3326247) (lf 891813887665029176) (lf 11208417415)) (node (lf 1384489) (lf 819734300642705424) (lf 8117414160427787976742) (lf 1384489)) (node (lf 50033081294923) (lf 783718697629237288) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040927463) (lf 8053850188) (lf 16040927463) (lf 16040927463))) (node (node (lf 13892706443) (lf 3162451) (lf 936859779543466058) (lf 13892706443)) (node (lf 35737416572945) (lf 119856431841296) (lf 1098999263142838320) (lf 35737416572945)) (node (lf 14027440272) (lf 864786791067549742) (lf 14027440272) (lf 14027440272)) (node (lf 13577380161132323012656) (lf 1004411577682149384) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 3691192343) (lf 107212047581200) (lf 1098953083654111240) (lf 3691192343)) (node (lf 31339772813353) (lf 113254932578328) (lf 9002956971651933814852) (lf 31339772813353)) (node (lf 5839151175) (lf 113256140750900) (lf 5839151175) (lf 5839151175)) (node (lf 8389615707) (lf 81370236190740) (lf 8389615707) (lf 8389615707))) (node (node (lf 778273) (lf 10939367476) (lf 6936741465019331723284) (lf 778273)) (node (lf 12953559197) (lf 7084306414808068325404) (lf 12953559197) (lf 12953559197)) (node (lf 139103053766869) (lf 927847084408291392) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067521) (lf 1044928579018416170) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1138821) (lf 3424519) (lf 114354578513968) (lf 1138821)) (node (lf 2214830105) (lf 1080966176089964602) (lf 6936804515414115024916) (lf 2214830105)) (node (lf 96718788228421268019740704) (lf 100066027552796) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 6510321697) (lf 983116) (lf 6510321697) (lf 6510321697))) (node (node (lf 92368641532036) (lf 3408183) (lf 936852082962071612) (lf 92368641532036)) (node (lf 128105521160359) (lf 756683905725431824) (lf 7305757423382114566186) (lf 128105521160359)) (node (lf 51132458688525) (lf 864783495485456424) (lf 51132458688525) (lf 51132458688525)) (node (lf 132506789388457) (lf 981902372954128470) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 114909770817677) (lf 3440993) (lf 1098993770618060882) (lf 114909770817677)) (node (lf 1089973376620322978) (lf 1134986279256850448) (lf 7231970454783723536440) (lf 1089973376620322978)) (node (lf 133605092909203) (lf 927837188803641390) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880275) (lf 666609717040283660) (lf 16577880275) (lf 16577880275))) (node (node (lf 6107389979) (lf 105564055535640) (lf 9003056017858387312648) (lf 6107389979)) (node (lf 105565532897448) (lf 981890277923356696) (lf 105565532897448) (lf 105565532897448)) (node (lf 1549304248956272724) (lf 131953610063926) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 14020102025498824769596) (lf 1004417076045676564) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 1409392645) (lf 3277077) (lf 860290894866645042) (lf 1409392645)) (node (lf 1466531) (lf 1335392) (lf 9002857866071852417044) (lf 1466531)) (node (lf 1613893) (lf 117658213859356) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 14630518874) (lf 1925351) (lf 1925351))) (node (node (lf 42332338626571) (lf 3522881) (lf 936856481008582724) (lf 42332338626571)) (node (lf 15772016811) (lf 9297942718657935556624) (lf 945857082320945200) (lf 15772016811)) (node (lf 114912858300559) (lf 1134999473396219944) (lf 114912858300559) (lf 114912858300559)) (node (lf 15772246187) (lf 122606687084582) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013707411) (lf 3408241) (lf 7674476113383164837896) (lf 12013707411)) (node (lf 7852204085) (lf 92362466721816) (lf 8560226100085774745656) (lf 7852204085)) (node (lf 64327135158293) (lf 1080963973643681844) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664461525) (lf 1004406080392364044) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 51131384569877) (lf 837759151358033948) (lf 9002812825677532119052) (lf 51131384569877)) (node (lf 103916399648939) (lf 131948912148504) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003407855819) (lf 131953878499386) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056863) (lf 1004403883113906214) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2617319431) (lf 3490079) (lf 1004423675128807474) (lf 2617319431)) (node (lf 100617059377319) (lf 1080981569252753494) (lf 936839987327270950) (lf 100617059377319)) (node (lf 12027664488512300269574) (lf 9298113862040845713436) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1908965) (lf 963886874261880908) (lf 1908965) (lf 1908965))) (node (node (lf 1140973575) (lf 3260747) (lf 1004417079401119814) (lf 1140973575)) (node (lf 131403384971431) (lf 837748700628860944) (lf 936857579513495600) (lf 131403384971431)) (node (lf 62128917192783) (lf 837765192095268910) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194319) (lf 74773166424072) (lf 16175194319) (lf 16175194319))) (node (node (lf 83418980840616371454885892) (lf 3375485) (lf 6936723444023752441864) (lf 83418980840616371454885892)) (node (lf 135802102669491) (lf 954858784151683096) (lf 8560226102284798001212) (lf 135802102669491)) (node (lf 134704470319253) (lf 14227767348) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577650871) (lf 1004423672578670604) (lf 16577650871) (lf 16577650871))) (node (node (lf 121508719763613) (lf 981877088682983464) (lf 8117477196528920117260) (lf 121508719763613)) (node (lf 68723570860061) (lf 117655797940248) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057749) (lf 12885524544) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056383) (lf 882810541734133802) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1122313) (lf 3309867) (lf 936853738202202168) (lf 1122313)) (node (lf 7046766631) (lf 79169937670160) (lf 8560172046994641551398) (lf 7046766631)) (node (lf 99739700883462732043010058) (lf 783718700582027304) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911047) (lf 8043744299713359953998) (lf 16040911047) (lf 16040911047))) (node (node (lf 7600842263877932630150) (lf 3293523) (lf 1044946171204460618) (lf 7600842263877932630150)) (node (lf 11215908654132681310224) (lf 138548129792016) (lf 7305739413381651562546) (lf 11215908654132681310224)) (node (lf 1728595) (lf 8855301942174068244526) (lf 1728595) (lf 1728595)) (node (lf 16175194321) (lf 936853734980976648) (lf 16175194321) (lf 16175194321))) (node (node (lf 12282159251) (lf 819744752043212816) (lf 7674674271766769500168) (lf 12282159251)) (node (lf 35737953558553) (lf 131948911951896) (lf 9002947967751213940810) (lf 35737953558553)) (node (lf 118211661586583) (lf 1080980466318344244) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255135803) (lf 1004400583371014164) (lf 8255135803) (lf 8255135803))) (node (node (lf 86441664369572614215221262) (lf 138549404860468) (lf 828743699055116308) (lf 86441664369572614215221262)) (node (lf 1135012671898730652) (lf 756690507358601244) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 138553297944788) (lf 963875879816708160) (lf 138553297944788) (lf 138553297944788)) (node (lf 8657969249) (lf 105015306240048) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1204359) (lf 3227913) (lf 115461539381296) (lf 1204359)) (node (lf 2214797329) (lf 105564055633984) (lf 7674674278363839266836) (lf 2214797329)) (node (lf 1153027620231151800) (lf 102265050841116) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942181) (lf 13825212494) (lf 942181) (lf 942181))) (node (node (lf 5033517067) (lf 3277113) (lf 990895278490615868) (lf 5033517067)) (node (lf 127555698237606) (lf 7600815242275805528080) (lf 9002857878166480322602) (lf 127555698237606)) (node (lf 51132458639373) (lf 116559507521576) (lf 51132458639373) (lf 51132458639373)) (node (lf 128108541542568) (lf 1135024762163822678) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 936828446616682632) (lf 3539297) (lf 1044956066809110620) (lf 936828446616682632)) (node (lf 33538930286643) (lf 756690501989793816) (lf 9002857885863061717048) (lf 33538930286643)) (node (lf 8929188018558074372242) (lf 963865985822670894) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16309182643) (lf 860280996711710732) (lf 16309182643) (lf 16309182643))) (node (node (lf 14698127515) (lf 10939367448) (lf 7674512144379207122956) (lf 14698127515)) (node (lf 105565532897448) (lf 1135012667535654936) (lf 105565532897448) (lf 105565532897448)) (node (lf 51133398278219) (lf 954863183003811894) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050869) (lf 990873288258060308) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 4630683653) (lf 3408153) (lf 1004410480989077554) (lf 4630683653)) (node (lf 1315106070263562244) (lf 1597560) (lf 9002893894868871446548) (lf 1315106070263562244)) (node (lf 11953940561512599404548) (lf 10469965852) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990891) (lf 983136) (lf 1990891) (lf 1990891))) (node (node (lf 81000833945388945089052676) (lf 3227973) (lf 990899682979577924) (lf 81000833945388945089052676)) (node (lf 8633913991695749628042) (lf 9664102416) (lf 882808885621522480) (lf 8633913991695749628042)) (node (lf 131405532717255) (lf 9298113868637915480104) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980517093) (lf 122608834625599) (lf 16980517093) (lf 16980517093))) (node (node (lf 12013756563) (lf 3539313) (lf 6272559592575707807752) (lf 12013756563)) (node (lf 7852171285) (lf 954855485616750616) (lf 9003002001051137835064) (lf 7852171285)) (node (lf 7852433477) (lf 954865381221548084) (lf 7852433477) (lf 7852433477)) (node (lf 134706416615636) (lf 891817738975625228) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 85837127663781805736280084) (lf 927831143905607708) (lf 8117396131735627300876) (lf 85837127663781805736280084)) (node (lf 138001260109979) (lf 113256140750872) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956933029675162) (lf 102261024456762) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974959) (lf 1004411579695415334) (lf 974959) (lf 974959)))) (node (node (node (lf 4765048839) (lf 3227941) (lf 1098983324385181746) (lf 4765048839)) (node (lf 127005875314855) (lf 10939727968) (lf 9002812839971183280166) (lf 127005875314855)) (node (lf 127008023109831) (lf 981870487116922908) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876165) (lf 981902372551442508) (lf 1876165) (lf 1876165))) (node (node (lf 3154239495) (lf 3359055) (lf 1004423676470984774) (lf 3154239495)) (node (lf 1071961176664227982) (lf 7822284257551779889168) (lf 1044946171204288560) (lf 1071961176664227982)) (node (lf 53331750395921) (lf 95663954493486) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040911055) (lf 1004400582565707784) (lf 16040911055) (lf 16040911055))) (node (node (lf 85771907383428) (lf 3506557) (lf 9002776794681489833992) (lf 85771907383428)) (node (lf 135801968418983) (lf 1080959575597105176) (lf 7674737355146901635140) (lf 135801968418983)) (node (lf 134704470204565) (lf 16107044916) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131113) (lf 1098983321835044876) (lf 8121131113) (lf 8121131113))) (node (node (lf 121508719730829) (lf 11678277678) (lf 9002947933666353479692) (lf 121508719730829)) (node (lf 68723570810909) (lf 1135026961187029016) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725987057693) (lf 131954281152576) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958111) (lf 1004411579963850794) (lf 1958111) (lf 1958111)))) (node (node (node (lf 9739988966106397196292) (lf 3244337) (lf 990896933730746424) (lf 9739988966106397196292)) (node (lf 57727112241161) (lf 981863889643962384) (lf 8560235097389424853030) (lf 57727112241161)) (node (lf 129207314800843) (lf 954855485616848936) (lf 129207314800843) (lf 129207314800843)) (node (lf 15503777959) (lf 113257751511118) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175837705) (lf 3277145) (lf 1099000918181838922) (lf 26939175837705)) (node (lf 1466419) (lf 79172890886160) (lf 7231970451485188653106) (lf 1466419)) (node (lf 102157552558725185994768402) (lf 116559910174766) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17248952529) (lf 1004418174752014344) (lf 17248952529) (lf 17248952529))) (node (node (lf 14429905047) (lf 927831143100301328) (lf 8560136001704948105224) (lf 14429905047)) (node (lf 35737953542185) (lf 100062001020952) (lf 9003056057440805912656) (lf 35737953542185)) (node (lf 1108007568553951382) (lf 1080981565829988404) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980598971) (lf 1004406080929234964) (lf 16980598971) (lf 16980598971))) (node (node (lf 1564833) (lf 100066497495094) (lf 909808493555744788) (lf 1564833)) (node (lf 516151) (lf 8855220867485170778140) (lf 516151) (lf 516151)) (node (lf 1135028616763703452) (lf 1080969471202164800) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249050817) (lf 101161445556272) (lf 17249050817) (lf 17249050817)))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 107758515421232) (lf 90117)) (node (lf 1826971) (lf 100066497855542) (lf 6789203541226405904404) (lf 1826971)) (node (lf 1564847) (lf 864776894657495068) (lf 1564847) (lf 1564847)) (node (lf 778327) (lf 1135012667536113728) (lf 778327) (lf 778327))) (node (node (lf 92918464454791) (lf 3309875) (lf 1099000916973879352) (lf 92918464454791)) (node (lf 7046897705) (lf 702640710196887568) (lf 936842186350526506) (lf 7046897705)) (node (lf 1053962173196812426) (lf 7084387486198430908456) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13282196226605860044900) (lf 963886874932985940) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 82209907356971112272592904) (lf 3490139) (lf 1044957723055947856) (lf 82209907356971112272592904)) (node (lf 11289920813158069854226) (lf 954842293893496848) (lf 9002893911361545863218) (lf 11289920813158069854226)) (node (lf 133605092925651) (lf 11677925422) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986896979) (lf 1044909887320743944) (lf 7986896979) (lf 7986896979))) (node (node (lf 1677893641) (lf 1134996725959720976) (lf 8560199052099731406856) (lf 1677893641)) (node (lf 66524279119897) (lf 102261024309272) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120967255) (lf 1135039055815114804) (lf 8120967255) (lf 8120967255)) (node (lf 16846119099) (lf 891794096455729172) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1335443) (lf 3293453) (lf 122610311200816) (lf 1335443)) (node (lf 6510092321) (lf 107215269396544) (lf 7231970434992514236436) (lf 6510092321)) (node (lf 581699) (lf 105563585773596) (lf 581699) (lf 581699)) (node (lf 942187) (lf 131955623329876) (lf 942187) (lf 942187))) (node (node (lf 11476787339) (lf 3522875) (lf 1099000917242314812) (lf 11476787339)) (node (lf 32438747488267) (lf 6715398548333900709904) (lf 990889780730806320) (lf 32438747488267)) (node (lf 61028331806791) (lf 138549740404776) (lf 61028331806791) (lf 61028331806791)) (node (lf 7181262891) (lf 1135026961187078234) (lf 7181262891) (lf 7181262891))) (node (node (lf 3422724115) (lf 3178857) (lf 1099005865245966440) (lf 3422724115)) (node (lf 64325524299827) (lf 927827290380009496) (lf 8560172056890246201400) (lf 64325524299827)) (node (lf 5704933445) (lf 1080959576134516782) (lf 5704933445) (lf 5704933445)) (node (lf 66528305913909) (lf 860285394758287372) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14698373275) (lf 131952334995480) (lf 882782497342357516) (lf 14698373275)) (node (lf 32439015923739) (lf 786456) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961242) (lf 1080963974181027894) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980549821) (lf 1098983322371915796) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 10000375941) (lf 3473693) (lf 936853737799548978) (lf 10000375941)) (node (lf 30239724199943) (lf 138549404860492) (lf 9002947938064399990804) (lf 30239724199943)) (node (lf 125357547602052) (lf 85768350040092) (lf 125357547602052) (lf 125357547602052)) (node (lf 1876069) (lf 954876376337989708) (lf 1876069) (lf 1876069))) (node (node (lf 10537246859) (lf 3211591) (lf 1044957722250641476) (lf 10537246859)) (node (lf 12617859212) (lf 1134986279256490000) (lf 1098981670956531760) (lf 12617859212)) (node (lf 8781650092566125297806) (lf 9298140890235679752232) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 630578720997998600) (lf 1957999) (lf 1957999))) (node (node (lf 29139004497941) (lf 3342709) (lf 7305577260705321746440) (lf 29139004497941)) (node (lf 30239992635415) (lf 1134999473395925016) (lf 9002893916859104002108) (lf 30239992635415)) (node (lf 64327672045589) (lf 105558217064500) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147479) (lf 936853735249412108) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506572230805) (lf 783718705078321192) (lf 8560136003903971360780) (lf 121506572230805)) (node (lf 9224227823600260169882) (lf 981901273039798296) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057755) (lf 963872581281824826) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105591) (lf 1044926379995160614) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13355786375) (lf 3211559) (lf 882806688410271800) (lf 13355786375)) (node (lf 8486285992611741450374) (lf 702640708586242064) (lf 8560118003799113007142) (lf 8486285992611741450374)) (node (lf 1035945575395639430) (lf 1134992876326617116) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274567) (lf 119854821228620) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745239183) (lf 3244369) (lf 1098987168514957382) (lf 11745239183)) (node (lf 35737416622097) (lf 9664299024) (lf 1098992666072973360) (lf 35737416622097)) (node (lf 12396716473473078771728) (lf 837765193303277614) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129454063665) (lf 1004410478170505224) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 116558702747780) (lf 3506559) (lf 936823494652854280) (lf 116558702747780)) (node (lf 9076653868811560468630) (lf 105557411659800) (lf 8560226106682844512324) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 131948912148532) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 113643749955258445950943288) (lf 860280997248581652) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8117414155484147122316) (lf 102265520603188) (lf 8117315071340380995604) (lf 8117414155484147122316)) (node (lf 12685107357) (lf 138546787581976) (lf 12685107357) (lf 12685107357)) (node (lf 105181121531399715726983244) (lf 1080969471202000960) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8658067577) (lf 1004418177033715754) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 122608834625584) (lf 155659)) (node (lf 1564815) (lf 102265520750650) (lf 7748434233061047418900) (lf 1564815)) (node (lf 96718788228421268288241712) (lf 85768349843484) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1827023) (lf 14630469708) (lf 1827023) (lf 1827023))) (node (node (lf 756683911430455428) (lf 3424565) (lf 891817742196850748) (lf 756683911430455428)) (node (lf 57727649128457) (lf 702640714760290320) (lf 6936804527508742930474) (lf 57727649128457)) (node (lf 44535388921869) (lf 864783492532666408) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282196226605860044840) (lf 116556286394452) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 114908697059465) (lf 3318163) (lf 1044950575089516626) (lf 114908697059465)) (node (lf 133602945163411) (lf 981863891657768976) (lf 9002956961756329164850) (lf 133602945163411)) (node (lf 133604958691475) (lf 95665565302830) (lf 133604958691475) (lf 133604958691475)) (node (lf 16846332147) (lf 1098953083654496264) (lf 16846332147) (lf 16846332147))) (node (node (lf 1269787) (lf 107214061027352) (lf 9002947931467330224136) (lf 1269787)) (node (lf 66524279021593) (lf 927847081589604376) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510256153) (lf 864791192066850870) (lf 6510256153) (lf 6510256153)) (node (lf 14020102025499227619388) (lf 1004413777510744084) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 1409359877) (lf 3490065) (lf 134148203995184) (lf 1409359877)) (node (lf 105563922071696) (lf 1335372) (lf 7748479269057321205780) (lf 105563922071696)) (node (lf 1630403) (lf 9298023790048298139676) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 14362083414) (lf 1990885) (lf 1990885))) (node (node (lf 13624500363) (lf 3408193) (lf 909834889686761540) (lf 13624500363)) (node (lf 1342130966965346314) (lf 783705506442493968) (lf 891813885987192880) (lf 1342130966965346314)) (node (lf 100949364644900102929432590) (lf 92365419806760) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1925291) (lf 122604673818632) (lf 1925291) (lf 1925291))) (node (node (lf 5570453523) (lf 3342697) (lf 630578717843881992) (lf 5570453523)) (node (lf 4094107701) (lf 85768349646872) (lf 8560199078488010473528) (lf 4094107701)) (node (lf 64327672045651) (lf 864791188308672564) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434528969722038816768052) (lf 828739303625916428) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 18143888187405) (lf 756694358065217564) (lf 1044912086343614476) (lf 18143888187405)) (node (lf 94905178124558541550665770) (lf 113254932774936) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733439131) (lf 8855301948771138011194) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056891) (lf 122606686961702) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1105927) (lf 3408159) (lf 1004418177570586674) (lf 1105927)) (node (lf 10847144912193109426215) (lf 1135020366734786638) (lf 765703199339659302) (lf 10847144912193109426215)) (node (lf 47834057990151) (lf 927827293198991388) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564549) (lf 1080977167783411788) (lf 7852564549) (lf 7852564549))) (node (node (lf 10537246853) (lf 3342663) (lf 909835989198389318) (lf 10537246853)) (node (lf 61026049810471) (lf 8855256889685120040976) (lf 990899676335603760) (lf 61026049810471)) (node (lf 53331750412365) (lf 1080956277599633448) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449731119) (lf 1004384089891045384) (lf 7449731119) (lf 7449731119))) (node (node (lf 83418980732527781374738436) (lf 3473785) (lf 9002677715489687502856) (lf 83418980732527781374738436)) (node (lf 93696104730989123407855638) (lf 11677319192) (lf 8560199080687033729084) (lf 93696104730989123407855638)) (node (lf 121510330785941) (lf 105561169854516) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880247) (lf 1004418175020449804) (lf 16577880247) (lf 16577880247))) (node (node (lf 103914654638229) (lf 11275624488) (lf 8117450174931155845132) (lf 103914654638229)) (node (lf 68723839311931) (lf 981902372551442456) (lf 68723839311931) (lf 68723839311931)) (node (lf 51133398229021) (lf 102262635233338) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056439) (lf 1004400584847409194) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13355901063) (lf 3162411) (lf 1004411580903374904) (lf 13355901063)) (node (lf 3288670247) (lf 837748699420622864) (lf 8560136018197622521894) (lf 3288670247)) (node (lf 58829174317131) (lf 7084333443002902364200) (lf 58829174317131) (lf 58829174317131)) (node (lf 16577798375) (lf 131949449314380) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745222791) (lf 3195219) (lf 1004418179181199434) (lf 11745222791)) (node (lf 62126769446953) (lf 9664462864) (lf 1099005860212703280) (lf 62126769446953)) (node (lf 131955422773392) (lf 7600923345159537033262) (lf 131955422773392) (lf 131955422773392)) (node (lf 111225898279995991730552880) (lf 909832137216704520) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5838675991) (lf 734172510832263184) (lf 9002812823478508863496) (lf 5838675991)) (node (lf 31339772813337) (lf 116553870114840) (lf 9003002007648207601732) (lf 31339772813337)) (node (lf 7986667591) (lf 1080977167783411764) (lf 7986667591) (lf 7986667591)) (node (lf 8389615675) (lf 122605479002132) (lf 8389615675) (lf 8389615675))) (node (node (lf 221207) (lf 119857706909748) (lf 8117333085738890510356) (lf 221207)) (node (lf 16980123837) (lf 92369446043676) (lf 16980123837) (lf 16980123837)) (node (lf 121510733455517) (lf 954868680561950784) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658034801) (lf 1098983323848310826) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1204357) (lf 3457287) (lf 114362027737136) (lf 1204357)) (node (lf 2214830097) (lf 102265521111098) (lf 7231952420594004721684) (lf 2214830097)) (node (lf 106115557171361) (lf 819740900531290140) (lf 106115557171361) (lf 106115557171361)) (node (lf 106390194929471084095471648) (lf 16912449612) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 1138699) (lf 3424567) (lf 945860937725395004) (lf 1138699)) (node (lf 128104447402121) (lf 7084306408210998558736) (lf 7674692304856976687146) (lf 128104447402121)) (node (lf 51132727140421) (lf 9298023796645367906344) (lf 51132727140421) (lf 51132727140421)) (node (lf 131957033582820) (lf 981902374564741206) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 114909770817673) (lf 3473761) (lf 1098993765584724050) (lf 114909770817673)) (node (lf 1089971177395601554) (lf 1080943083460100112) (lf 7305757431078695960632) (lf 1089971177395601554)) (node (lf 133605361344659) (lf 954858784957300782) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880243) (lf 1004384090159480844) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537361555) (lf 107215269134360) (lf 666609713886167052) (lf 10537361555)) (node (lf 105565532897448) (lf 105559559241752) (lf 105565532897448) (lf 105565532897448)) (node (lf 1549291054145634328) (lf 12214796342) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16980599029) (lf 945860935041040404) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 106501) (lf 3293461) (lf 1004406082942500914) (lf 106501)) (node (lf 160532187643908) (lf 1597536) (lf 7674728321559367811092) (lf 160532187643908)) (node (lf 55531042086981) (lf 119857237147676) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990887) (lf 131956025983066) (lf 1990887) (lf 1990887))) (node (node (lf 42333143932939) (lf 3547567) (lf 945863686705791044) (lf 42333143932939)) (node (lf 12550758539) (lf 819734300642934800) (lf 990893079265738800) (lf 12550758539)) (node (lf 131405666967751) (lf 927833888658145320) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980517099) (lf 14965792816) (lf 16980517099) (lf 16980517099))) (node (node (lf 14161191059) (lf 3457393) (lf 8117197971152999383048) (lf 14161191059)) (node (lf 64325255864341) (lf 11274616856) (lf 9002947957855609290808) (lf 64325255864341)) (node (lf 6241820741) (lf 100063611633716) (lf 6241820741) (lf 6241820741)) (node (lf 1135041812513980628) (lf 882810539720867852) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 51131384569869) (lf 864780749122306076) (lf 7231952416195958210572) (lf 51131384569869)) (node (lf 138001394393267) (lf 8053686296) (lf 138001394393267) (lf 138001394393267)) (node (lf 120410684874907) (lf 12483231802) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007735) (lf 1004406082137194534) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4764803079) (lf 3522847) (lf 1044940128856637490) (lf 4764803079)) (node (lf 96218610196615) (lf 117658683899990) (lf 990883183661023270) (lf 96218610196615)) (node (lf 12027736546106338197510) (lf 8043744272225569259548) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16443580645) (lf 981901273039798348) (lf 16443580645) (lf 16443580645))) (node (node (lf 3154255887) (lf 3293515) (lf 945864779774967878) (lf 3154255887)) (node (lf 855780147877691534) (lf 837748701971038224) (lf 1098987168514752560) (lf 855780147877691534)) (node (lf 53331750412305) (lf 864786790262145070) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194287) (lf 122604673695752) (lf 16175194287) (lf 16175194287))) (node (node (lf 83418980840616371656237060) (lf 3391869) (lf 7674593206973476683784) (lf 83418980840616371656237060)) (node (lf 101717107859607) (lf 963865983540641816) (lf 9002947960054632546364) (lf 101717107859607)) (node (lf 134705007206597) (lf 14362001460) (lf 134705007206597) (lf 134705007206597)) (node (lf 1112522164304265398) (lf 1044940126306500620) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 103914386137229) (lf 92369916264488) (lf 8560199054298754662412) (lf 103914386137229)) (node (lf 35738221977629) (lf 1135024762163740696) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332555767837) (lf 116561118134336) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023663) (lf 882798991828877354) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13745036271623) (lf 3326251) (lf 936849883938816056) (lf 13745036271623)) (node (lf 26940786663433) (lf 927820693310210064) (lf 8117477210822571278374) (lf 26940786663433)) (node (lf 99740291179273090748661770) (lf 8855220874082240544808) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911015) (lf 963883576398102606) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187857) (lf 3342675) (lf 1044957722653294666) (lf 1187857)) (node (lf 11216124835161333678120) (lf 927820693310636048) (lf 7674674294856513683506) (lf 11216124835161333678120)) (node (lf 63228026216531) (lf 864786794020339758) (lf 63228026216531) (lf 63228026216531)) (node (lf 132507192074449) (lf 936823495659749384) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14429642899) (lf 837759150552727568) (lf 8560117987306438590472) (lf 14429642899)) (node (lf 66524816023607) (lf 8053489688) (lf 8117513262709334491216) (lf 66524816023607)) (node (lf 135804116066455) (lf 1135023662652096564) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599027) (lf 860288693830090772) (lf 16980599027) (lf 16980599027))) (node (node (lf 1319067) (lf 837769597188259894) (lf 846758097833033748) (lf 1319067)) (node (lf 1564735) (lf 7084333436405832597532) (lf 1564735) (lf 1564735)) (node (lf 121510666338460) (lf 963875881427320896) (lf 121510666338460) (lf 121510666338460)) (node (lf 8657969217) (lf 97862910623792) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1335431) (lf 3293449) (lf 115455096930352) (lf 1335431)) (node (lf 4362346521) (lf 927847087293972544) (lf 7748461254658811691028) (lf 4362346521)) (node (lf 9445602264933595545760) (lf 837755297698627612) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 827459) (lf 131955220676686) (lf 827459) (lf 827459))) (node (node (lf 9597722763) (lf 3359035) (lf 1004423675799896124) (lf 9597722763)) (node (lf 127554691580040) (lf 756683908678221840) (lf 7674728333653995716650) (lf 127554691580040)) (node (lf 12249052440094493458500) (lf 117659019165736) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 131957033582760) (lf 1080981566367072342) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 936836693155233932) (lf 3162467) (lf 1044957723861254236) (lf 936836693155233932)) (node (lf 3825639475) (lf 783712100156669976) (lf 7453367412465659838520) (lf 3825639475)) (node (lf 8929206032956583854226) (lf 981880382721572910) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9224480056519836713138) (lf 765688908842614796) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12550627475) (lf 13086851096) (lf 9002677717688710758412) (lf 12550627475)) (node (lf 12886417576) (lf 622616) (lf 12886417576) (lf 12886417576)) (node (lf 67626206978123) (lf 963870382258569270) (lf 67626206978123) (lf 67626206978123)) (node (lf 141304224719069) (lf 1004423673115541524) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 565253) (lf 3424537) (lf 891817741525762098) (lf 565253)) (node (lf 160535408967684) (lf 16912769148) (lf 9002902902068126203924) (lf 160535408967684)) (node (lf 11953940565910645915652) (lf 138548935098396) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925283) (lf 16912449632) (lf 1925283) (lf 1925283))) (node (node (lf 9887797105876965343236) (lf 3260741) (lf 990899676537126980) (lf 9887797105876965343236)) (node (lf 12684976269) (lf 79169937899536) (lf 891816085010481200) (lf 12684976269)) (node (lf 113813078204559) (lf 8043744278822639026216) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974501) (lf 127558314950719) (lf 1974501) (lf 1974501))) (node (node (lf 14161240211) (lf 3178869) (lf 666607514862911496) (lf 14161240211)) (node (lf 93091568025198314593337364) (lf 963862685005709336) (lf 7453367414664683094076) (lf 93091568025198314593337364)) (node (lf 5704818709) (lf 102261024309300) (lf 5704818709) (lf 5704818709)) (node (lf 1135041812513980628) (lf 891789698409218060) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 85837127663781805736280076) (lf 89620667432988) (lf 8560117989505461846028) (lf 85837127663781805736280076)) (node (lf 7010609527555859234970) (lf 1080977167783411736) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029609626) (lf 1080966172667117626) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974943) (lf 1004413778718703654) (lf 974943) (lf 974943)))) (node (node (node (lf 79187223900077411688054791) (lf 3260709) (lf 1098976173398679602) (lf 79187223900077411688054791)) (node (lf 100617059360903) (lf 138549404860512) (lf 6936804525309719674918) (lf 100617059360903)) (node (lf 118211393151111) (lf 981870488727535644) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443547845) (lf 117654187327564) (lf 16443547845) (lf 16443547845))) (node (node (lf 5301723143) (lf 3408207) (lf 1044943978019749958) (lf 5301723143)) (node (lf 8781505959233624260750) (lf 864770299735310352) (lf 1098989367538040880) (lf 8781505959233624260750)) (node (lf 62127843418129) (lf 1080959575597154350) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911023) (lf 860288693024784392) (lf 16040911023) (lf 16040911023))) (node (node (lf 954848892909928580) (lf 3539325) (lf 801715503818473480) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 95665565057048) (lf 7674755369545411149892) (lf 7010591510958326464662)) (node (lf 1098999269653364932) (lf 983092) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66528306077753) (lf 1098955282677751820) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6936696433977169445004) (lf 95668451147822) (lf 747678905225494548) (lf 6936696433977169445004)) (node (lf 11658900736126696718364) (lf 131948912312344) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 68725718556749) (lf 12885884992) (lf 68725718556749) (lf 68725718556749)) (node (lf 1958079) (lf 909832139498405930) (lf 1958079) (lf 1958079)))) (node (node (node (lf 9740061023700435124228) (lf 3309873) (lf 1044940129259290680) (lf 9740061023700435124228)) (node (lf 3825606697) (lf 79171279847440) (lf 8560280133385698639910) (lf 3825606697)) (node (lf 120410416439435) (lf 963862685005807656) (lf 120410416439435) (lf 120410416439435)) (node (lf 9076870068535266164902) (lf 1135020364117311566) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44531361882121) (lf 3293529) (lf 945870277333106768) (lf 44531361882121)) (node (lf 32439284441139) (lf 8855364976076177129488) (lf 7453331380370105925682) (lf 32439284441139)) (node (lf 102158438002440724053245970) (lf 117659421818926) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153054011731804368) (lf 990896930509520904) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 963870385950048390) (lf 89619862126608) (lf 9002857859474782650376) (lf 963870385950048390)) (node (lf 35737953542169) (lf 1080963973643681816) (lf 9003002015344788996178) (lf 35737953542169)) (node (lf 1108007568553853078) (lf 119853210615860) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846315739) (lf 882810540257738772) (lf 16846315739) (lf 16846315739))) (node (node (lf 1826977) (lf 927841589735833654) (lf 936830091722620948) (lf 1826977)) (node (lf 516143) (lf 783712105122873372) (lf 516143) (lf 516143)) (node (lf 138553297895580) (lf 105561170116672) (lf 138553297895580) (lf 138553297895580)) (node (lf 17248952513) (lf 105015977410608) (lf 17248952513) (lf 17248952513)))))) (node (node (node (node (node (lf 155653) (lf 3260675) (lf 122608700391472) (lf 155653)) (node (lf 1237135) (lf 1135007172595253302) (lf 6936777493816350752788) (lf 1237135)) (node (lf 1581121) (lf 10469408796) (lf 1581121) (lf 1581121)) (node (lf 778319) (lf 13825065036) (lf 778319) (lf 778319))) (node (node (lf 92918464454789) (lf 3326259) (lf 882810542942093372) (lf 92918464454789)) (node (lf 7046766601) (lf 6862891436130552741904) (lf 6936777505910978658346) (lf 7046766601)) (node (lf 8634058124478159274122) (lf 102265856147496) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 108807751488355205487820840) (lf 981901273442500692) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 82209907429036952849072140) (lf 3244381) (lf 1098992666073096272) (lf 82209907429036952849072140)) (node (lf 11289920815357093109778) (lf 963849491537641488) (lf 9002902918560800620594) (lf 11289920815357093109778)) (node (lf 118211795902611) (lf 927837185985052718) (lf 118211795902611) (lf 118211795902611)) (node (lf 8255332435) (lf 1044957718224109576) (lf 8255332435) (lf 8255332435))) (node (node (lf 3825410069) (lf 89620666875928) (lf 9002920909869565952008) (lf 3825410069)) (node (lf 35737953443865) (lf 102262634922008) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510272537) (lf 837769592691966006) (lf 6510272537) (lf 6510272537)) (node (lf 9298289549712696230074) (lf 1004411578487455764) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 7158066364012550996100) (lf 3326221) (lf 127556167467056) (lf 7158066364012550996100)) (node (lf 10805813393) (lf 1080969474624847936) (lf 7305757411287486660628) (lf 10805813393)) (node (lf 614467) (lf 864776896805077020) (lf 614467) (lf 614467)) (node (lf 13060808272824844976194) (lf 14228062292) (lf 13060808272824844976194) (lf 13060808272824844976194))) (node (node (lf 13624270987) (lf 3277117) (lf 891820491177246788) (lf 13624270987)) (node (lf 58827831894059) (lf 7084333429808762830864) (lf 1098976173398310960) (lf 58827831894059)) (node (lf 61028197556295) (lf 927833887450169384) (lf 61028197556295) (lf 61028197556295)) (node (lf 1958123) (lf 131949449314400) (lf 1958123) (lf 1958123))) (node (node (lf 5570207763) (lf 3211625) (lf 1099005860212703327) (lf 5570207763)) (node (lf 3557187605) (lf 954848888546885656) (lf 9002893914660080746552) (lf 3557187605)) (node (lf 7852433491) (lf 9298239972726016966702) (lf 7852433491) (lf 7852433491)) (node (lf 68727329169461) (lf 801717705861644300) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8043618171440365453450) (lf 10939727896) (lf 909804095509233676) (lf 8043618171440365453450)) (node (lf 67623924949035) (lf 16107044888) (lf 67623924949035) (lf 67623924949035)) (node (lf 104576584825608357357895706) (lf 1135007169977974838) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104664395965) (lf 1098959680724262932) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13221601413) (lf 3490077) (lf 936846585403932722) (lf 13221601413)) (node (lf 56628540203047) (lf 981897979403911246) (lf 9002956945263654748180) (lf 56628540203047)) (node (lf 1026937276495052932) (lf 85769960652828) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852597349) (lf 963883575726948428) (lf 7852597349) (lf 7852597349))) (node (node (lf 86321394720901) (lf 3227975) (lf 1098986074036666436) (lf 86321394720901)) (node (lf 1433647) (lf 7084369458605781860368) (lf 891820483057057840) (lf 1433647)) (node (lf 8781650092566125265038) (lf 1080956277062631464) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211023) (lf 666607515869544456) (lf 7584211023) (lf 7584211023))) (node (node (lf 46731190542357) (lf 3252619) (lf 7453151213295266594824) (lf 46731190542357)) (node (lf 65424633258023) (lf 95661001654296) (lf 7674737350748855124028) (lf 65424633258023)) (node (lf 64327135043605) (lf 954868679756480564) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147447) (lf 936825694683004940) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506572230797) (lf 819747502097350696) (lf 9002857861673805905932) (lf 121506572230797)) (node (lf 1548349) (lf 116554675683352) (lf 1548349) (lf 1548349)) (node (lf 53332555816989) (lf 963872582892437562) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105583) (lf 1098969576328912934) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11208351879) (lf 3227943) (lf 1004410481391730744) (lf 11208351879)) (node (lf 8486322021408760414342) (lf 783705503086870544) (lf 7231970444888118886438) (lf 8486322021408760414342)) (node (lf 8486466157489704943750) (lf 9298239962830412316700) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274535) (lf 1135026961187029068) (lf 7047274535) (lf 7047274535))) (node (node (lf 13892722831) (lf 3293521) (lf 1099000917913403462) (lf 13892722831)) (node (lf 62126769446959) (lf 113259361976336) (lf 1098993765584617520) (lf 62126769446959)) (node (lf 132505178595473) (lf 837765194645454894) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577380161132323209296) (lf 891817738707189768) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1237015) (lf 3539327) (lf 990866690986606600) (lf 1237015)) (node (lf 1515577) (lf 426008) (lf 9002947964452679057476) (lf 1515577)) (node (lf 1098999269653250196) (lf 138546787221556) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056315) (lf 1004396185324437524) (lf 2056315) (lf 2056315))) (node (node (lf 8117414157133615890572) (lf 105564055535668) (lf 9002758786880050085908) (lf 8117414157133615890572)) (node (lf 16980091067) (lf 6420223628153316507676) (lf 16980091067) (lf 16980091067)) (node (lf 105180088500219139439820828) (lf 105561169952832) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8658067569) (lf 1004423674591936554) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 9518817189505810874372) (lf 3326211) (lf 111057050353712) (lf 9518817189505810874372)) (node (lf 1826959) (lf 927843788759089210) (lf 8560090972305744085012) (lf 1826959)) (node (lf 96718788228421268288241696) (lf 1080949679992504348) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6510321745) (lf 786508) (lf 6510321745) (lf 6510321745))) (node (node (lf 92368171745412) (lf 3506485) (lf 1004411581171810364) (lf 92368171745412)) (node (lf 57728185999369) (lf 9297861653864642740240) (lf 7674674290458467172394) (lf 57728185999369)) (node (lf 51132458688581) (lf 864783493874843688) (lf 51132458688581) (lf 51132458688581)) (node (lf 13282196226605860028456) (lf 1135023662652194900) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 88520417976457) (lf 3375457) (lf 1044950569250971730) (lf 88520417976457)) (node (lf 133603213598867) (lf 1080943082923098128) (lf 9003001997752602951730) (lf 133603213598867)) (node (lf 133605361377491) (lf 927837187193028654) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662547) (lf 1099000913752653832) (lf 16443662547) (lf 16443662547))) (node (node (lf 3959660571) (lf 10939170840) (lf 8560280116893024223240) (lf 3959660571)) (node (lf 94300641405253634983526424) (lf 954868679756480536) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8120868889) (lf 12214435894) (lf 8120868889) (lf 8120868889)) (node (lf 114852675792889672658288700) (lf 936853735786283028) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 73733) (lf 3522833) (lf 134155384815664) (lf 73733)) (node (lf 1368227) (lf 14362632278) (lf 8117414150532183326740) (lf 1368227)) (node (lf 1663171) (lf 10469605404) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 131955757547606) (lf 1876163) (lf 1876163))) (node (node (lf 7453250302387237781643) (lf 3440961) (lf 909834883244310596) (lf 7453250302387237781643)) (node (lf 12550791339) (lf 8855220860888101011472) (lf 909828284765110320) (lf 12550791339)) (node (lf 114912858300615) (lf 1080956277062467624) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943819) (lf 122605479125012) (lf 16040943819) (lf 16040943819))) (node (node (lf 10134659219) (lf 3285391) (lf 6789032397843495747592) (lf 10134659219)) (node (lf 64325524332597) (lf 85769960259608) (lf 7748569360841078079544) (lf 64325524332597)) (node (lf 64327135158341) (lf 954863182198259764) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676543674628493180980) (lf 860290892316508172) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 33537050976269) (lf 89620667072540) (lf 1098955282677366796) (lf 33537050976269)) (node (lf 94905178124558541550665754) (lf 117653516156952) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139083) (lf 12482871354) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056887) (lf 1004400584578973734) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1006706695) (lf 3440927) (lf 990896933328093234) (lf 1006706695)) (node (lf 10847144907794660253702) (lf 1080980469741125716) (lf 828753594659766310) (lf 10847144907794660253702)) (node (lf 56630687883271) (lf 8043735265026314502172) (lf 56630687883271) (lf 56630687883271)) (node (lf 958565) (lf 113257751363660) (lf 958565) (lf 958565))) (node (node (lf 702640716170477700) (lf 3162443) (lf 1004413780866187334) (lf 702640716170477700)) (node (lf 91277957943850287122169870) (lf 819734305072136208) (lf 1044942872669356080) (lf 91277957943850287122169870)) (node (lf 62127843434573) (lf 1134999473396580392) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194347) (lf 1004393985495842824) (lf 16175194347) (lf 16175194347))) (node (node (lf 83418980840616371656237074) (lf 3187075) (lf 747672308155727880) (lf 83418980840616371656237074)) (node (lf 101717107957927) (lf 95662612267032) (lf 9002920938456868274236) (lf 101717107957927)) (node (lf 134704470319301) (lf 622644) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781975) (lf 990896930777956364) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506840682645) (lf 92369916100648) (lf 8560172032700990390284) (lf 121506840682645)) (node (lf 33539064504349) (lf 117654187327512) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718605853) (lf 1135009369001033786) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 860288695306485802) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13356032135) (lf 3195179) (lf 909828286174543928) (lf 13356032135)) (node (lf 3825541159) (lf 864770297587499024) (lf 9002857875967457067046) (lf 3825541159)) (node (lf 58829979623499) (lf 95668786282536) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638257863) (lf 138546787582028) (lf 15638257863) (lf 15638257863))) (node (node (lf 13892706439) (lf 3227987) (lf 990902975072010314) (lf 13892706439)) (node (lf 62125695639569) (lf 131951059927056) (lf 6936804531906789441586) (lf 62125695639569)) (node (lf 131955422773392) (lf 7822284274044454305838) (lf 131955422773392) (lf 131955422773392)) (node (lf 13577380161131920359472) (lf 909801897895477256) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 3691175955) (lf 756694357259911184) (lf 6936804508817045258248) (lf 3691175955)) (node (lf 66524279136309) (lf 117653515960344) (lf 8117504252211544850506) (lf 66524279136309)) (node (lf 5839052823) (lf 963886874261880884) (lf 5839052823) (lf 5839052823)) (node (lf 8255332443) (lf 860285395295158292) (lf 8255332443) (lf 8255332443))) (node (node (lf 221199) (lf 10939531316) (lf 9002776801278559600660) (lf 221199)) (node (lf 139101174472861) (lf 756690504405811228) (lf 139101174472861) (lf 139101174472861)) (node (lf 139103053766813) (lf 8855392024062220468288) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034785) (lf 1098971775352168490) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 114355585286192) (lf 1335429)) (node (lf 4362346525) (lf 1135009371618508858) (lf 7305739396888977145876) (lf 4362346525)) (node (lf 141300197728441) (lf 9297978754052024352796) (lf 141300197728441) (lf 141300197728441)) (node (lf 843877) (lf 116562057658446) (lf 843877) (lf 843877))) (node (node (lf 2885787659) (lf 3506487) (lf 1004418178241675324) (lf 2885787659)) (node (lf 128105521160329) (lf 92368640737296) (lf 7748479281151949111338) (lf 128105521160329)) (node (lf 44535388872717) (lf 11274911784) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110461608) (lf 1080981565830070358) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 720655664502898824) (lf 3490145) (lf 1099000918718709842) (lf 720655664502898824)) (node (lf 1089973376418857106) (lf 9298239956233342550032) (lf 7674692312553558081592) (lf 1089973376418857106)) (node (lf 8929206034056162730178) (lf 8855392014166615818286) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315731) (lf 747674510333100044) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537361547) (lf 1335320) (lf 6789068428839538032652) (lf 10537361547)) (node (lf 12886417590) (lf 1080969471201902616) (lf 12886417590) (lf 12886417590)) (node (lf 1549304248285167640) (lf 100062001201206) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16980599005) (lf 945837291984273428) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 4630618117) (lf 3326229) (lf 882810542271004722) (lf 4630618117)) (node (lf 160535408967720) (lf 16107462768) (lf 7748515297854340235284) (lf 160535408967720)) (node (lf 11953940565911115702338) (lf 10469769244) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1892547) (lf 14630715482) (lf 1892547) (lf 1892547))) (node (node (lf 42333143965709) (lf 3178821) (lf 945863680263340100) (lf 42333143965709)) (node (lf 15772115115) (lf 837748699420852240) (lf 1044936275599491120) (lf 15772115115)) (node (lf 114912858267791) (lf 7896161319033439420456) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974507) (lf 122607895044152) (lf 1974507) (lf 1974507))) (node (node (lf 12013723795) (lf 3482023) (lf 8559919828922833928200) (lf 12013723795)) (node (lf 4094074901) (lf 92364077334552) (lf 8560235107285029503032) (lf 4094074901)) (node (lf 7852499029) (lf 864793387331960884) (lf 7852499029) (lf 7852499029)) (node (lf 138554908754148) (lf 882782499154460684) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 85835946946058649289785356) (lf 10940022812) (lf 7453313345080875483148) (lf 85835946946058649289785356)) (node (lf 138001394393243) (lf 138546787221528) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956933029675210) (lf 138550948364346) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007727) (lf 882796792805621798) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4764852231) (lf 3178789) (lf 1044932977064927282) (lf 4764852231)) (node (lf 127005338443943) (lf 1080983768276009050) (lf 1044926379994775590) (lf 127005338443943)) (node (lf 12027736550504384708614) (lf 963856088607408156) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241477) (lf 116554675683404) (lf 15638241477) (lf 15638241477))) (node (node (lf 5301739535) (lf 3342667) (lf 1004418178912763974) (lf 5301739535)) (node (lf 1071961176664260774) (lf 105562780467216) (lf 936859778536783920) (lf 1071961176664260774)) (node (lf 62127843434513) (lf 11677368366) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943823) (lf 860285394489851912) (lf 16040943823) (lf 16040943823))) (node (node (lf 117108525670547) (lf 3416479) (lf 8560036922513145774088) (lf 117108525670547)) (node (lf 135802102669479) (lf 981880382318559256) (lf 9003002003250161090620) (lf 135802102669479)) (node (lf 121510330671253) (lf 14630469684) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147497) (lf 1044912086343999500) (lf 8121147497) (lf 8121147497))) (node (node (lf 121506572181645) (lf 1134999476013858856) (lf 8117504218126684389388) (lf 121506572181645)) (node (lf 68723839311925) (lf 119853210615832) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725987057741) (lf 117660629778496) (lf 68725987057741) (lf 68725987057741)) (node (lf 2023647) (lf 1004410480452206634) (lf 2023647) (lf 2023647)))) (node (node (node (lf 22541666230281) (lf 3359023) (lf 945860937456959544) (lf 22541666230281)) (node (lf 31338833174537) (lf 954842291477086224) (lf 8560199068592405823526) (lf 31338833174537)) (node (lf 99740291233316286277107722) (lf 783718702192640040) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577781959) (lf 963883578008715342) (lf 16577781959) (lf 16577781959))) (node (node (lf 26939175854093) (lf 3178841) (lf 1098989372571549770) (lf 26939175854093)) (node (lf 11216124826914795094032) (lf 79171280273424) (lf 8117396152626348228658) (lf 11216124826914795094032)) (node (lf 50033618214931) (lf 9298023799943902789678) (lf 50033618214931) (lf 50033618214931)) (node (lf 17248952553) (lf 945860934235734024) (lf 17248952553) (lf 17248952553))) (node (node (lf 12282159239) (lf 864780748316999696) (lf 9002839845076273135624) (lf 12282159239)) (node (lf 31339772715033) (lf 864791188308672536) (lf 8560280156475442823248) (lf 31339772715033)) (node (lf 1108007568553951430) (lf 981902372551442484) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599019) (lf 828743701672427540) (lf 16980599019) (lf 16980599019))) (node (node (lf 1319063) (lf 864791194952532022) (lf 882786895388868628) (lf 1319063)) (node (lf 532543) (lf 95667980976156) (lf 532543) (lf 532543)) (node (lf 1135028616763703452) (lf 981890278326222912) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8657838145) (lf 122607492284464) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1204363) (lf 3326217) (lf 122609640030256) (lf 1204363)) (node (lf 6509830169) (lf 963875884313002048) (lf 8117396136133673811988) (lf 6509830169)) (node (lf 1153027620231151776) (lf 837755299040804892) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 876647) (lf 13825409102) (lf 876647) (lf 876647))) (node (node (lf 10403029131) (lf 3391803) (lf 1044940129527726140) (lf 10403029131)) (node (lf 1044936279962468488) (lf 8855193839290336739344) (lf 828760191729549360) (lf 1044936279962468488)) (node (lf 1695823) (lf 11275075624) (lf 1695823) (lf 1695823)) (node (lf 131957033566376) (lf 1135024762164019286) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 936836693155233928) (lf 3195235) (lf 1098999268176199772) (lf 936836693155233928)) (node (lf 31339638579221) (lf 864776894657298456) (lf 7674728341350577111096) (lf 31339638579221)) (node (lf 8929206034056095482002) (lf 1080959575597514798) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 105012756086796) (lf 2007157) (lf 2007157))) (node (node (lf 14698111123) (lf 117658683621400) (lf 8560036924712169029644) (lf 14698111123)) (node (lf 1531963) (lf 13825064984) (lf 1531963) (lf 1531963)) (node (lf 51133398212635) (lf 981884780768084022) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249050845) (lf 1044940126843371540) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 9463472261) (lf 3375389) (lf 1004411580500721714) (lf 9463472261)) (node (lf 1368103) (lf 119857706909772) (lf 7674755343157132083220) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 954848888547278876) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 16107110512) (lf 1990851) (lf 1990851))) (node (node (lf 9887797112474035109892) (lf 3293509) (lf 1004423676336767044) (lf 9887797112474035109892)) (node (lf 1548459) (lf 954842291477315600) (lf 909830483788398640) (lf 1548459)) (node (lf 131405532684431) (lf 9298122875837170237480) (lf 131405532684431) (lf 131405532684431)) (node (lf 2072817) (lf 127556167467103) (lf 2072817) (lf 2072817))) (node (node (lf 14161436819) (lf 3195253) (lf 6567707497755597504520) (lf 14161436819)) (node (lf 1499191) (lf 981877083783626776) (lf 7674728343549600366652) (lf 1499191)) (node (lf 7852433429) (lf 1080966172666970164) (lf 7852433429) (lf 7852433429)) (node (lf 138554908639444) (lf 1004411577950584844) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 85837127663781805736230924) (lf 1080953531236483100) (lf 9002839847275296391180) (lf 85837127663781805736230924)) (node (lf 9224227824150620029098) (lf 113257751363608) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956382669815962) (lf 927843784262795322) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 909407) (lf 1004417077253636134) (lf 909407) (lf 909407)))) (node (node (node (lf 9597689991) (lf 3309861) (lf 1099000916571226162) (lf 9597689991)) (node (lf 127005875364007) (lf 131952335061104) (lf 7231952430489609371686) (lf 127005875364007)) (node (lf 1035945575865442498) (lf 9298140883638609985564) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1892455) (lf 117655797940300) (lf 1892455) (lf 1892455))) (node (node (lf 5301985295) (lf 3457359) (lf 1044943972181205062) (lf 5301985295)) (node (lf 35737416622121) (lf 8855301925681393827856) (lf 945870276460675120) (lf 35737416622121)) (node (lf 62128917192721) (lf 7084369475098456277038) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040714415) (lf 860290892048072712) (lf 16040714415) (lf 16040714415))) (node (node (lf 116558702747794) (lf 3359103) (lf 828737101985349640) (lf 116558702747794)) (node (lf 9076653869361651925158) (lf 1135002771930857496) (lf 8117477227315245695044) (lf 9076653869361651925158)) (node (lf 990909030104334484) (lf 16912449588) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121131065) (lf 1099000914021089292) (lf 8121131065) (lf 8121131065))) (node (node (lf 8117288054694580748428) (lf 107214061436974) (lf 6567788569145960087572) (lf 8117288054694580748428)) (node (lf 12953559227) (lf 8053850136) (lf 12953559227) (lf 12953559227)) (node (lf 51132995575837) (lf 138551351017536) (lf 51132995575837) (lf 51132995575837)) (node (lf 1827007) (lf 1004413778987139114) (lf 1827007) (lf 1827007)))) (node (node (node (lf 9740061028098481635332) (lf 3162419) (lf 1044936275599810616) (lf 9740061028098481635332)) (node (lf 3288670217) (lf 1080943082922508304) (lf 9003056034351061729318) (lf 3288670217)) (node (lf 1053962173398212802) (lf 92365419610152) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1908841) (lf 1080977168320561230) (lf 1908841) (lf 1908841))) (node (node (lf 44533509398541) (lf 3342681) (lf 990906280049344592) (lf 44533509398541)) (node (lf 32439150206995) (lf 927820696129224720) (lf 7674692309255023198258) (lf 32439150206995)) (node (lf 102158438020455122562727954) (lf 119858445107246) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1990771) (lf 990866691188293640) (lf 1990771) (lf 1990771))) (node (node (lf 1677910037) (lf 107212048171024) (lf 7674728314962298044424) (lf 1677910037)) (node (lf 66524816023605) (lf 100063611633688) (lf 66524816023605) (lf 66524816023605)) (node (lf 9076798001593970114710) (lf 1080983764853276724) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315707) (lf 882786897200971796) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269911) (lf 981884785264377910) (lf 990873288056373268) (lf 1269911)) (node (lf 1581247) (lf 9297942725255005323292) (lf 1581247) (lf 1581247)) (node (lf 1826911) (lf 1135012667535917120) (lf 1826911) (lf 1826911)) (node (lf 141304157569216) (lf 103360468844592) (lf 141304157569216) (lf 141304157569216)))))) (node (node (node (node (node (lf 90119) (lf 3285391) (lf 108864469516336) (lf 90119)) (node (lf 1564823) (lf 864793393975787578) (lf 7231925398996240449556) (lf 1564823)) (node (lf 35738222010417) (lf 85767007666204) (lf 35738222010417) (lf 35738222010417)) (node (lf 1827035) (lf 14227767372) (lf 1827035) (lf 1827035))) (node (node (lf 756683911430455428) (lf 3375413) (lf 882808887433527356) (lf 756683911430455428)) (node (lf 31339370061833) (lf 85771570872336) (lf 7674647268860702900266) (lf 31339370061833)) (node (lf 44535388921925) (lf 837761894768394280) (lf 44535388921925) (lf 44535388921925)) (node (lf 13282160193960349040680) (lf 981901275053113428) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 79724190736521) (lf 3277149) (lf 990907373118521426) (lf 79724190736521)) (node (lf 102816619585683) (lf 963849493148254224) (lf 9002920932959310135346) (lf 102816619585683)) (node (lf 133605361361107) (lf 95663954690094) (lf 133605361361107) (lf 133605361361107)) (node (lf 7718199347) (lf 1098953083654234120) (lf 7718199347) (lf 7718199347))) (node (node (lf 3825410057) (lf 92369915805720) (lf 8117504215927661133832) (lf 3825410057)) (node (lf 66524816023593) (lf 12885426200) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120885273) (lf 105565330604086) (lf 8120885273) (lf 8120885273)) (node (lf 2072701) (lf 909832138022010900) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1089541) (lf 3375377) (lf 127550328922160) (lf 1089541)) (node (lf 12953329821) (lf 105564055994432) (lf 7453331363877431509012) (lf 12953329821)) (node (lf 680003) (lf 8855301932278463594524) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 138552693194836) (lf 1892581) (lf 1892581))) (node (node (lf 11476885643) (lf 3350935) (lf 891820484734795844) (lf 11476885643)) (node (lf 1342104577880973322) (lf 95667175669776) (lf 846777889042399280) (lf 1342104577880973322)) (node (lf 43435743043599) (lf 954855485617045544) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056427) (lf 1135039055815114848) (lf 2056427) (lf 2056427))) (node (node (lf 5570224147) (lf 3260777) (lf 1099005867393450088) (lf 5570224147)) (node (lf 7852171315) (lf 963856087935844376) (lf 7674737348549831868472) (lf 7852171315)) (node (lf 5704933397) (lf 1135002771931463726) (lf 5704933397) (lf 5704933397)) (node (lf 112434676557187077582389332) (lf 1004400582834143244) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1286173) (lf 13087211544) (lf 936825693676109836) (lf 1286173)) (node (lf 67623924883483) (lf 983064) (lf 67623924883483) (lf 67623924883483)) (node (lf 121510733439179) (lf 105565599039546) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980353213) (lf 1099000914557960212) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 13221666949) (lf 3522845) (lf 1004417078058942514) (lf 13221666949)) (node (lf 56628003266567) (lf 113260637192270) (lf 9003001981259928535060) (lf 56628003266567)) (node (lf 1026937276495052932) (lf 1134992876326453276) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258181) (lf 981897974504865868) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731940485) (lf 3260743) (lf 1098986069003329604) (lf 9731940485)) (node (lf 26941189349415) (lf 100065222246416) (lf 909834881834975280) (lf 26941189349415)) (node (lf 8781650092016033906830) (lf 92367030583336) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210991) (lf 860268901815189512) (lf 7584210991) (lf 7584210991))) (node (node (lf 46732801155093) (lf 3408249) (lf 7674512142180183867400) (lf 46732801155093)) (node (lf 93694038668630720082395158) (lf 819750793317302296) (lf 7674755365147364638780) (lf 93694038668630720082395158)) (node (lf 121510330785989) (lf 105559559241780) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986667575) (lf 945860934504169484) (lf 7986667575) (lf 7986667575))) (node (node (lf 121508719730843) (lf 837761900606865448) (lf 7453367388276404027404) (lf 121508719730843)) (node (lf 35738222026805) (lf 116556286296088) (lf 35738222026805) (lf 35738222026805)) (node (lf 51133398294557) (lf 981886979791339578) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105567) (lf 1099000915765919782) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13355835527) (lf 3309863) (lf 891817741928415288) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 79168327057424) (lf 7748479278952925855782) (lf 8486322024707295297670)) (node (lf 1663051) (lf 1134992876326813724) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 131948912312396) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745222795) (lf 3342673) (lf 936859785985917002) (lf 11745222795)) (node (lf 62125695688721) (lf 116557896908816) (lf 1044956066809086000) (lf 62125695688721)) (node (lf 16107839694) (lf 105564793733166) (lf 16107839694) (lf 16107839694)) (node (lf 13577312605488242360368) (lf 891787499385962504) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1677910023) (lf 89619861536784) (lf 1044909887320358920) (lf 1677910023)) (node (lf 35737953558581) (lf 5100699672) (lf 8117513256112264724548) (lf 35737953558581)) (node (lf 1761367) (lf 981897974504865844) (lf 1761367) (lf 1761367)) (node (lf 8389615723) (lf 105013292957716) (lf 8389615723) (lf 8389615723))) (node (node (lf 270351) (lf 1335348) (lf 6567806583544469602324) (lf 270351)) (node (lf 139100906021021) (lf 756690502795198492) (lf 139100906021021) (lf 139100906021021)) (node (lf 105181121531399715726983196) (lf 927847082797678656) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 8658067553) (lf 1044940128319766570) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 122609103093808) (lf 1106053)) (node (lf 8191210140627507527822) (lf 102265520914490) (lf 9002812830075578630164) (lf 8191210140627507527822)) (node (lf 96718788228421268288176160) (lf 1134992876326256668) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 8657838173) (lf 16107044940) (lf 8657838173) (lf 8657838173))) (node (node (lf 92368641532038) (lf 3359031) (lf 1004413780195098684) (lf 92368641532038)) (node (lf 101716168335497) (lf 6420223621556246741008) (lf 7231970447087142141994) (lf 101716168335497)) (node (lf 42336231399437) (lf 8855301938875533361192) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404841) (lf 1135023662652391508) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 114908697043081) (lf 3408225) (lf 1044957723190165586) (lf 114908697043081)) (node (lf 837769598262853778) (lf 79172891050000) (lf 9003056040948131495986) (lf 837769598262853778)) (node (lf 120410953375891) (lf 8855364992568851546158) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662515) (lf 860268902083624972) (lf 16443662515) (lf 16443662515))) (node (node (lf 6107144219) (lf 100066497314840) (lf 9003001974662858768392) (lf 6107144219)) (node (lf 106115288719529) (lf 963875879145439256) (lf 106115288719529) (lf 106115288719529)) (node (lf 8120967193) (lf 12214599734) (lf 8120967193) (lf 8120967193)) (node (lf 14020102025499227422780) (lf 936830092729516052) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 4630585349) (lf 3178773) (lf 860288695843356722) (lf 4630585349)) (node (lf 1400995) (lf 14362894422) (lf 8560136008302017871892) (lf 1400995)) (node (lf 1728707) (lf 116558702215196) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 14362280022) (lf 1876131) (lf 1876131))) (node (node (lf 1155085) (lf 3506497) (lf 1004413780731969604) (lf 1155085)) (node (lf 11745452171) (lf 783705508053106704) (lf 936849882931986480) (lf 11745452171)) (node (lf 131405666967755) (lf 92367030419496) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250187) (lf 105013293342740) (lf 16846250187) (lf 16846250187))) (node (node (lf 10403094675) (lf 3375473) (lf 7453115184498247565320) (lf 10403094675)) (node (lf 3825639445) (lf 1134992876326060056) (lf 8117504242315940200504) (lf 3825639445)) (node (lf 46734814781461) (lf 100062001020980) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664576213) (lf 846753702135431180) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 51129237020685) (lf 819744752848519196) (lf 6936777489418304241676) (lf 51129237020685)) (node (lf 94905178124558541550600218) (lf 6443073560) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733373595) (lf 12483035194) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056879) (lf 860288695038050342) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1543577607) (lf 3473695) (lf 990889780932476978) (lf 1543577607)) (node (lf 10847144912192706764806) (lf 117658683703382) (lf 846767993437683750) (lf 10847144912192706764806)) (node (lf 12027736550504854511682) (lf 954848890963263516) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 827461) (lf 1135020364117164108) (lf 827461) (lf 827461))) (node (node (lf 1171471) (lf 3244363) (lf 936857580520210502) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 102264245534736) (lf 1098986069003108400) (lf 91277957943850287122137102)) (node (lf 44535523155985) (lf 819750793317351470) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194343) (lf 105012487651336) (lf 16175194343) (lf 16175194343))) (node (node (lf 83418980840614172431630340) (lf 3219847) (lf 6789149491433807593480) (lf 83418980840614172431630340)) (node (lf 101717107957911) (lf 927837185984806936) (lf 8117504244514963456060) (lf 101717107957911)) (node (lf 117112149942421) (lf 13825065012) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781943) (lf 990868890211549196) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506840682637) (lf 963862690173468712) (lf 7674755338759085572108) (lf 121506840682637)) (node (lf 68723570860085) (lf 1080981565829988376) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555767885) (lf 1135009369001230394) (lf 53332555767885) (lf 53332555767885)) (node (lf 2056415) (lf 860290894329774122) (lf 2056415) (lf 2056415)))) (node (node (node (lf 7305658333200028598407) (lf 3244331) (lf 1004413779926663224) (lf 7305658333200028598407)) (node (lf 2751782921) (lf 9663873040) (lf 7674728331454972461094) (lf 2751782921)) (node (lf 58829979639883) (lf 783718699239850024) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638257831) (lf 954876377143345230) (lf 15638257831) (lf 15638257831))) (node (node (lf 13892968591) (lf 3277139) (lf 1004423676739420234) (lf 13892968591)) (node (lf 62126769446929) (lf 9664659472) (lf 7231952437086679138354) (lf 62126769446929)) (node (lf 16107839632) (lf 864786792409727022) (lf 16107839632) (lf 16107839632)) (node (lf 16175194345) (lf 1004413776705437704) (lf 16175194345) (lf 16175194345))) (node (node (lf 5838921751) (lf 89619861766160) (lf 7231952413996934955016) (lf 5838921751)) (node (lf 35737953558569) (lf 6442876952) (lf 8560226109981379395658) (lf 35737953558569)) (node (lf 135804116164807) (lf 116554675683380) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255332411) (lf 801722103908155412) (lf 8255332411) (lf 8255332411))) (node (node (lf 778267) (lf 131952334995508) (lf 801722100888240148) (lf 778267)) (node (lf 16980091037) (lf 8855193845887406506012) (lf 16980091037) (lf 16980091037)) (node (lf 139103053717661) (lf 954868682172563520) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658034753) (lf 1099000916034355242) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1138823) (lf 3211529) (lf 122609505796144) (lf 1138823)) (node (lf 6509830173) (lf 12886237248) (lf 7453313349478921994260) (lf 6509830173)) (node (lf 869299194305118368) (lf 7084387479601361141788) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 876645) (lf 117661569302606) (lf 876645) (lf 876645))) (node (node (lf 5033271307) (lf 3522871) (lf 990896933999181884) (lf 5033271307)) (node (lf 101166412513416) (lf 756683907336044560) (lf 8117414162626811232298) (lf 101166412513416)) (node (lf 51132727140365) (lf 113260972589096) (lf 51132727140365) (lf 51132727140365)) (node (lf 1080992019110461608) (lf 117655798022230) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7674566190327676371080) (lf 3514795) (lf 1044956072647655516) (lf 7674566190327676371080)) (node (lf 8929061901273685835922) (lf 1134986279257047056) (lf 8560136028093227171896) (lf 8929061901273685835922)) (node (lf 8043744303020015894674) (lf 963865984212058158) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315699) (lf 1004393985764278284) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550643867) (lf 1597464) (lf 6936642381429482881036) (lf 12550643867)) (node (lf 12416630952) (lf 105561169854488) (lf 12416630952) (lf 12416630952)) (node (lf 1794139) (lf 927841585239539766) (lf 1794139) (lf 1794139)) (node (lf 16980598973) (lf 1004418175557320724) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 172037) (lf 3375385) (lf 882803389875388466) (lf 172037)) (node (lf 160535408869380) (lf 1335416) (lf 8117450179329202356244) (lf 160535408869380)) (node (lf 11953868503918561476612) (lf 131951865233436) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1892515) (lf 16107044960) (lf 1892515) (lf 1892515))) (node (node (lf 9887580933094851559428) (lf 3195205) (lf 1004418178778546244) (lf 9887580933094851559428)) (node (lf 102816082649227) (lf 864770297587728400) (lf 1098979471933243440) (lf 102816082649227)) (node (lf 131405666967695) (lf 954855486422417448) (lf 131405666967695) (lf 131405666967695)) (node (lf 2072811) (lf 122608163479612) (lf 2072811) (lf 2072811))) (node (node (lf 14161207443) (lf 3506545) (lf 6124985639985762959368) (lf 14161207443)) (node (lf 7852236853) (lf 927833887449874456) (lf 9002956965054864048184) (lf 7852236853)) (node (lf 6241820693) (lf 12482723892) (lf 6241820693) (lf 6241820693)) (node (lf 138554908754132) (lf 1004410478438940684) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 85837127537679366701088780) (lf 89620667269148) (lf 7674674273965792755724) (lf 85837127537679366701088780)) (node (lf 138001260109995) (lf 963883575726948376) (lf 138001260109995) (lf 138001260109995)) (node (lf 8191345281055680184474) (lf 927843783054819386) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007711) (lf 1004410480183771174) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4764917767) (lf 3195173) (lf 1044957721042681906) (lf 4764917767)) (node (lf 100616656707719) (lf 131952334995552) (lf 6936777503711955402790) (lf 100616656707719)) (node (lf 98531217821735768159698950) (lf 963856090218020892) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007269) (lf 1135023662652096588) (lf 2007269) (lf 2007269))) (node (node (lf 5301723147) (lf 3457357) (lf 990900782491205702) (lf 5301723147)) (node (lf 1071961176664260750) (lf 864770298393133072) (lf 990902974870536240) (lf 1071961176664260750)) (node (lf 62128917192781) (lf 954858784151732270) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943791) (lf 801715506838388744) (lf 16040943791) (lf 16040943791))) (node (node (lf 117108525670533) (lf 3473789) (lf 9002758780282980319240) (lf 117108525670533)) (node (lf 100617327796375) (lf 95663954444312) (lf 9003056046445689634876) (lf 100617327796375)) (node (lf 134705007206549) (lf 786484) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926621122665) (lf 1044957718492545036) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 121508719730837) (lf 864786796906020910) (lf 8560226075896518934540) (lf 121508719730837)) (node (lf 68723839311901) (lf 119854821228568) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555702301) (lf 12885688384) (lf 53332555702301) (lf 53332555702301)) (node (lf 2023615) (lf 891817740988891178) (lf 2023615) (lf 2023615)))) (node (node (node (lf 79790579942186610048679940) (lf 3211569) (lf 1004418177973239864) (lf 79790579942186610048679940)) (node (lf 57728185999399) (lf 963849490866044944) (lf 8560226090190170095654) (lf 57728185999399)) (node (lf 99740291233317385788735498) (lf 11274715176) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781927) (lf 981897974907617358) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175854089) (lf 3211609) (lf 1098989367538212938) (lf 26939175854089)) (node (lf 11216124835161333628944) (lf 1080943082922934288) (lf 9002839868166017318962) (lf 11216124835161333628944)) (node (lf 102158438020456222141603906) (lf 11677564974) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175145169) (lf 945830694914506760) (lf 16175145169) (lf 16175145169))) (node (node (lf 14429642887) (lf 89619861962768) (lf 7674692286165279014920) (lf 14429642887)) (node (lf 66524279136281) (lf 12214255640) (lf 9003002014245277368400) (lf 66524279136281)) (node (lf 999917328870719638) (lf 117654187327540) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599003) (lf 860290892853379092) (lf 16980599003) (lf 16980599003))) (node (node (lf 1319055) (lf 12215148598) (lf 891794094777827348) (lf 1319055)) (node (lf 516155) (lf 783712103512260636) (lf 516155) (lf 516155)) (node (lf 138553297944732) (lf 981890279936835648) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050865) (lf 105015708942384) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1335435) (lf 3178765) (lf 120959097602096) (lf 1335435)) (node (lf 4362346513) (lf 981890282822516800) (lf 8560117993903508357140) (lf 4362346513)) (node (lf 1153027620231119008) (lf 8855274910680699322396) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 942183) (lf 117661971955796) (lf 942183) (lf 942183))) (node (node (lf 11476770955) (lf 3440955) (lf 1098983325056270396) (lf 11476770955)) (node (lf 127555698237576) (lf 756683910288834576) (lf 846774590507466800) (lf 127555698237576)) (node (lf 44535523139655) (lf 131952670539816) (lf 44535523139655) (lf 44535523139655)) (node (lf 1925227) (lf 1080983764853325914) (lf 1925227) (lf 1925227))) (node (node (lf 936836693155217544) (lf 3309923) (lf 1098999263142862940) (lf 936836693155217544)) (node (lf 64325255864371) (lf 10469212184) (lf 7748515317645549535288) (lf 64325255864371)) (node (lf 1744981) (lf 95665565466670) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 76972189679628) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12550627467) (lf 117660831105048) (lf 828739301008605196) (lf 12550627467)) (node (lf 33539064487979) (lf 14227767320) (lf 33539064487979) (lf 33539064487979)) (node (lf 67626072694859) (lf 100063611977782) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249050813) (lf 1044916484390510612) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 10000343173) (lf 3391773) (lf 909832140035276850) (lf 10000343173)) (node (lf 30239724216359) (lf 10939531340) (lf 9002920916466635718676) (lf 30239724216359)) (node (lf 125358554259650) (lf 963856087936237596) (lf 125358554259650) (lf 125358554259650)) (node (lf 1990819) (lf 138554572243056) (lf 1990819) (lf 1990819))) (node (node (lf 86321394720907) (lf 3342661) (lf 1044942878508122180) (lf 86321394720907)) (node (lf 1400973) (lf 79171280076816) (lf 936852081955274800) (lf 1400973)) (node (lf 8781650092566125297862) (lf 981877084186689576) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2072805) (lf 134153237332063) (lf 2072805) (lf 2072805))) (node (node (lf 7748434236364146507923) (lf 3277173) (lf 6789068426640514777096) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 92365419511832) (lf 8117450201319434911804) (lf 31339772796967)) (node (lf 64327672045637) (lf 1135009369000722484) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023543) (lf 909832137485139980) (lf 2023543) (lf 2023543))) (node (node (lf 86322065875085) (lf 89620667629596) (lf 7231970430594467725324) (lf 86322065875085)) (node (lf 9224227824150620029082) (lf 1135020364117164056) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810525) (lf 954865382027067450) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 1004418176765280294) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 10134560903) (lf 3326245) (lf 860290895269298232) (lf 10134560903)) (node (lf 6715398561535624495238) (lf 1135039058432458864) (lf 7453313359374526644262) (lf 6715398561535624495238)) (node (lf 963883583311200390) (lf 1080949679992864796) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449944167) (lf 1135024762163740748) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731956875) (lf 3490127) (lf 1044957722384859206) (lf 9731956875)) (node (lf 26941189333009) (lf 864770301345923088) (lf 990906273405468720) (lf 26941189333009)) (node (lf 12396716473473078771788) (lf 8855256906177794457646) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 8855513644349823500462) (lf 882810539452432392) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 116558232961156) (lf 3383707) (lf 846751500763267080) (lf 116558232961156)) (node (lf 9076653869361651925142) (lf 100059182432280) (lf 8560199085085080240196) (lf 9076653869361651925142)) (node (lf 1098999269653364884) (lf 116553870311476) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8658034793) (lf 747678908379611156) (lf 8658034793) (lf 8658034793))) (node (node (lf 8117414157133615939732) (lf 95668451344430) (lf 6789149498030877360148) (lf 8117414157133615939732)) (node (lf 106115557187741) (lf 138546787385368) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725718556701) (lf 927847081589702720) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445859000902036996286) (lf 936842187357421610) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9740061028098951421958) (lf 3195187) (lf 1098983324787834936) (lf 9740061028098951421958)) (node (lf 7046832169) (lf 79172890460176) (lf 828755793683021866) (lf 7046832169)) (node (lf 981897982089117834) (lf 1080956277062271016) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66527500754985) (lf 1135020364117508174) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 44533509398537) (lf 3391835) (lf 990906273606893648) (lf 44533509398537)) (node (lf 63225878470707) (lf 954842292282884112) (lf 8117414167024857743410) (lf 63225878470707)) (node (lf 102158438020456222074355730) (lf 11677728814) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679251) (lf 1004423672310235144) (lf 7852679251) (lf 7852679251))) (node (node (lf 2214797333) (lf 1080953530431176720) (lf 8560172030501967134728) (lf 2214797333)) (node (lf 31339638497305) (lf 864793387331960856) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510272597) (lf 131948912312372) (lf 6510272597) (lf 6510272597)) (node (lf 16846250203) (lf 1004410478975811604) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269903) (lf 100066497658934) (lf 1044916484390125588) (lf 1269903)) (node (lf 1564859) (lf 819740897712701468) (lf 1564859) (lf 1564859)) (node (lf 794719) (lf 1080969471739166784) (lf 794719) (lf 794719)) (node (lf 3162371) (lf 122608163455024) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p38029 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x52ee02293b6a78f08b49e348ef808e23baa5cc6530e6952de36986faa96b04740328262a967244441dc94910750b5e12f82650ce60b5aa58c13302c1212e42581f0a95f00e421d54ad8c661cd2a55c04702b1224e4a48892a953019410753c1a7820c0aa53c19703b5529639594a3887622f44a054a18246512aa4fc227083952764198940a9371acc35c8640a93306840ae546b80da19e4232523581d6039c012443b884210ea579c4d715e53206292853d0a7248d21bac37528d62ccc1b88c80a8d70e14a354375970e361c1ba8c88a92f100c0718162a92b08541e49493831a06e2a48c6510d31211e4598846a91f1de41de444580821112a46c66f0d31522e36786cd0c8152263378694a90f018401f8086a90b48e42939368a897108401c814f289610eaa41c1950186076a972d2cf240214bc9725481974e01d4577547f976602d453f43bf87fe0efa439c8a710e551f6099851aa8f70c5c01282b7033e0f02a3cc06104c9145630386090a2951de33b86730fbd51d615683bca8e70b9c6794519885e04cc28c54718ef20efaa37c7f9083551b62178518a8d72ddc1b78b86a8d3198c029868900fa519e494881b9216206a497c22d0cde098243ac92f10e9519606982ce87830ffc1e0546387fe1de41e054618fc61c843c6545f844a032408d42d988060b62a2ec3fd044e105aa2dc6470d11516616a86d78db61b5c32054578ad2165221bc421086d515604a82aaa8a7161c2c28e38a6bb191c21d512d892e1254245935c9a97340c6ed82e315dd34ce699915d01f6467a699c0fd01fe44b25b9cb7516e6352c69583891a65352e1b883771a952dce5ba8b7316be0dcc5b1545181320aaa45ec90b1179513e0928037067214c49e98831029d20ce4858832a89b195c3d18734a89722fc41ac8a71069512631886330f094eae33c93aa859b1b1c1fd82e701a60b32498c95312aa24c2a23c0e3023551161f694438ff21072a20c7e9081950fe2ff87f109ba184aa1ec22908394e1e06480c3270e0194012543b90d62152a1cc11f105d50de215860b0c12119243ec0990551047e4a6887c8233047c0fb8118954b0b841758aa4a86b04f428e434b87f20d2aa19c817116d50c60178438a85f10ac03380ef08c950b61a693aa861700949d7830b06bd50ae050847ea85318249d880250326083a579c4dd09a22bcaa13c8a9284b257c43a542383f2082c08b41b78bfe184c0db9421921e1dd64aa883e8ee71dd43b98640a83f08a4071811ca83b4944137916284c708b4131541b814212029d5c22d27555066357848108fa007c3bd8640883f0ff420f44c38c1603bc26154178142120aa0ac77b0a0e16e2a07c5ff0446503c3099413915e245648b8914a82308a408e540f84461042a06c3ff0f021b343ef4443808e110aa05c719027a0c4aa04c0e3280f08a408a41e58e121ce20f1c1e303e60792a02c3290a8a048c0a854038c9208e2a00c66700b211529ffc26f27fb08dc9fdc07b27f3215c40bc94f102d4fde0218158a7eb010c9f9c1d302b14fc6278855aa7df0a1411b53ed900222d29f5c27f046d4fa6019823aa7cf0cdc11d53e58532023a9f1c75102f20d7a466c8cd129a22d29f0c6e109d54f7e00b801101114f7600b801127b7043c04453d98dea1bbc3ef53d78e2e1e0c18a53d58a6204940a853d38c9a0ce411d53d18ea205e42bc53cf82a220c642d892d10614f36466894d103d4f2e0228442a79307dc0fa82d90fa60d820b1c6d305b105763bb85b88123058c009815c811f0244007808e901710b440553c78cde0a441a9806904c94f169e1815890171ac405584809007191440b881b1006202c49e89290e56187c34453c3825e04b410753c190fa253449d53bf8852196422144c38dba130a9dec40305ad4eee30586dd098d4e1e0df81c90186083c096822d019a00940df81c9270d4e9611893a490d3182c261480f901e21a2464c90b119124be4af892e918325344664801900223029dac7590d11235e49a88d691df10a49da486b929a21aa403c80711dd4ee63318452924b200c49248c38d12187c393487f9006230a431c863129e21fa440c88110e14ed632d93b4a76f10a432a8442a76b156422242d388060b4a469c4290885220640588d290db218c4a7886c90c32534430486f9102251443753b3922620a649a8828a76305cc0bb8024a75f05d40b88024883b0ff420e53ad8ca21bea9d5c06d04c94ea61ef82270839362e44d895f12a1103e1fa840e96fb04c4189473d8106021401247378e7a18ac39b4b7596fa362c1c1836d16e9362e5be8d8b06d62e5a5bec37d06ce0dec5be53a78b1616242bf8bd0a74b04c43878312a74707d40fe81e086472ecc73485851cb90c669d1831925e60c8c9994319865a0c6498453a3a5fa4c5418f9352a74307dc0ff81e0a73f0d341ca5397845a18cc1848266a7274e5c9cf9392a35f46bc19391c4a73f0cc418d9300a72f0cac9cb539586564e529cec7c90f82065c1df539b864e4a7a9c9d39727254e6609880250c7a0c529cbc33706424bda9cac337256d4e4e976832726314e3e9c7938b2723383426e8ae2a71f383c9c6ce3709b22bb29c5c4d7099a38629c4c065270f01a4107538585ca0bbc5575383808a111a9c0c04302c14dfe210853b086d44a60168037006644a29bec2230819) (ReplayFast.packedGroup 6 0x535aaa6d1a9234612348d2554b855a0b0aaa4c7490fbd551e23486cb8d9612a2aa2c77d077e550e38987deaa83089ca9fc7fb083954f6344953b924a215aa9cc7c505b154dea9b849909224b1aa9bd2cb091e4b5aa9ac781078154ce06986c7105954c615694f303fe518aa97c3d70fd2103aa96c2132a4e51961e89464aa57034c1718104aa53502c2de55278bb21f9c3095525855a1f043e283c103fe53caa91d4f32a431f341e0551f8ed60ebaa8ec5bd28160efaa8cc7e92a31546e3fd86faaa33103ca8bc78f2a2b24b4455551384a20d841028162aa23237c48e550f81ca517aa86c0450881542e42f88beaa131dc423485a4aa0f02140638118aa0b4ebc1b0550385820462a80c6bb0c8153fe06380c1004953f62de85bb0a0217eaa78d4f10af951963b585d90fce5192a7dc25116e553e617180d329ad53de02180cca9af103ca6b8104a9df1b1c17294eea9eb038ca79c2ad277953c6a0583c2a9df536ca76c9390dd11ebe3f285e1031e1da4234878f0f5e1692a75c78f108f211c4ad54e981c6517aa73c06104c55396a328612a9c719bc13154e18cb210faa6fc6d101ca1bec9d69485098953760cc85ba914f19e423147af914e2562376c7d30af51b9e37687af0dcd536e10a94d98fe6103aa6bc82b115d535607193bca9a71fd420754d181c65302a67c7f5081e504ea098612a99b4b2c24a91a8a9971ddc2dd4939916224e2a64c0b50379531ea18808aa98b184c49bc915126d530e07182ad29831b4c9de54bf8dba4ef2a42c66d0d314b9664092e4a8f7195421f5475900e22ea2d1c7690b4551963c79459925a243aa20c87310a150c602e805f041d50663288694a81f07c448e482d820a1ba44168938a80b1b4426253ff802e021a9f5c65129114f9e36982d4a7a7228c48c53c9827a1c6418a53b9801e00640b05399925a1e429c3c23128f54dfe02193868617100418548c38c8a230a16bc22d05ad4df62019458836f085c0db535d805a4ffa552cc81290925961fa940e92c708c49cc4961805e4d724afc3fb28c92576201947492ab0bb4552495387ea51024a7c421286121f6351887c929b07e49e4494988464ee24a2c03727a524fe32693e6926b10b4a0c491780725012485c64927d510461fa841088ef109423b46138bfe184a227c423089d11562118454859f0fec1674473884a11ca1a4c3f906910d1e1fc834687570fdc1d5490387ea4df2206c3f50819102e1fa840a88130fd42044439884210e2459c03926fd10d62108434887b108421e44fb884e13ea228c42308a1114e211845288af108c22b44f7884e13da27fc42709fd13e621384f88b4b18042d244a98c0a12a2424c8b3109122c645988b0914722cc45148979166225a416c8b3105907c648b81f0908b245c42248df922e237a453c917120520ae48b882a801b229c006485f914e217a412c8a710492076453881c910b229c442480992162022484c90b121123ee48588fa91cb242c47248239216208a478c90b11e1203649a880c926724d449948dd926a237202dc94900b5222e4a4888a925b25544a948ff92aa23fa44ec955113922264aa88889237257c48d481192be204246cc95f11b1226e4af889a911f257c4474921925a24fa483c92d120d23e649688f8914b24b44524899925a2262482c9451209238e4a288e2919f25144674879928a21e2410c945104123de4a788f691c3253c4704877929e21da429c94d10a51ffe4a687fe91d3253447447bf92ca1efa48fc9610f7d24764b187be923725743df4625923a1892429c91b0c4921464908624909f247c31241f190a207c2426c84f03e1212642981f0902721340f84811909207c202dc81100b52036409805a801b2034006480990120032402c80500191ffe3ff800c907f085c2ff8613121e255441f818d0372254c3b5878d121a257c44d8329075952f60238555088d0ea61fb83a8875b0fdc1d643af87ee0eba2d1c6010b4512ae30284aa88e310942384475884a11d227ec42709f952663039498a91f0ffca474445885211120aec60702b951be1fe946ea8f308b4a3c538388524e0aa38c3ff28e151f6217947ca85b19e4a16543f844250faa28c6a328a1511e1149446a85710b4a1554358e3250d2a0bc42d282d4f5e11893d6a83710b4a0d540188465002221c42908854f2e21493caa82b181ca0a41638806058a16ac40305a90b6e20182da898f182c26345b58c0e16d2220c4290881111e2148446887f10a421f4485885a121223fc42d08fd11f6216847c96fb08c45be44c18c16130225fc60b097d131630584c486bb10041ae436188020d821b1c40106c50f0e1ff83c2877b0ffc1de43bb87fe0eea132c22d04c90986116826084cf08b4133430f84620c3a189c23106251476217851c8a2f10bc28b425f845a097a231c42b08c515f6304857c8af718242bd45798c1215e21adc40106b50d7e200835ea7530ffc9d4431784620c5a188c23106210c561188314857308bc15c446588561192230c42b08c11176215845c88bf10ac22f4481885a1202241c42d0905146e217851a8aeb18242ba45778c1215da20cc3fd0831106e1fe841a882f0ff420b45bd8c0e16f22dcc6070b7116de30385b68b77181c2dd546b885651aa28ac42f0a2951161139444a7a318249e8540b8462502a9f1c40127c5)) (q (ReplayFast.packedGroup 6 0x108c1ff8401062e100c15c80530166120c7ed809700a6108c1ff8401062e40fc40087ff08aa049409185670a3a4122059c51f2d5e02cc82990592d67060c79fc759174d02ce19281230166500c11c864d224502ce42a885d0ffe20cc05981509d830ffc20182b91ea63c3c79c8f231d823cfc19280530902500c24e894990aa20044a456b1812a04acb588236a07f2154b0d8237064a19248294fdb9f0e432c7ed8eeb207e108c04a8053064a048cb58961a9e7f3d4c7878f391e463cfc7608f1908460c9409180530132500cb58c80910b9508e264820b0fb65ab426288d300820114a118ae595ca38642678aeaad5f1f44100854d0aa616e2b56c40108065aae33c806d04cd5aa6b5487610eba448ab54d07b0eb241fab53c037065e0604b2f56a5802e099ab51c6a9282d5a8632a8442ad3f1d64395569d81125a6e00b80ccad33061c03e56978caa52f2b4ac09710ba208c05e5693895a202ab48d56504755a3e331844ead1b169ca0b568b80c6118ab44c0990d4611d2b43c09701795a163ac853d0e555a0632d96808e53216c4908728ad071c3439956818aa64e0ab3fc3ff080204f438c8316acfb1aa4360486f8caa5902001c003000a0aac4378304acf71e1c3605679a93a053ab3bc14f293a1caab3acd4905c6336ab39c49f1ad559c638783109a7f0f2469f566f8aae59b60ea8090acd700740af566990422162b33c51f28f559960ea9380acc71c34601c7a10e7530066018c010796303ab30c7591ab5597e0a78831280559761fe965b88020e52b2cc66300a61152b2bc0372cab053c4188238aca7198ca2d56518cda118ab27c707025613eab26c40107fa2dcab25c5512c9304cc0af4faf88020ff41ca8b731f5d591e11d96458e56590e490885aac830104469563f8cb61112b1ec7010e5558ee32a8444ac731c34a3e563788020ff41c856358802100cb19c06104bd56a636395a8a80b1394a02563187aa254ab17c3f70ed6246ab16d62d1a820f2c69b562d879e0f546d3562b980a35741e88d36ac5300ec21a9627aa1608dab12c63308c25882b11c22f045a0b52b10c5110af9550e38b9542ac3f1d1417d836d069158763b5878eaafb009491a957cac3700dc11956198cb64f2ab0bd3bd05b20ac412a8640ac2b07dc43456138d561b02b08c1fd0b791b2e06e86caab2f170c3b487e7042e549c1ec9596ac1f01f4b06d3f90471582e0d187830b71582606f80e10049581e0c6876b075958161f29462ac071f9c2e18612ac030fa420e55ff8bb206eaafec893113d57ee42f8850abf31764a7555f78c9e10eaa2cd4590f2157d6afa828504fa4ad2afad15d04fe45caa75c3d129d53a369d8857a8b8f17342e38e8cabe7163c2c18575174155fe10b957eabe3161c2c68e82abdf2e8caf6d4531c552e7e5cf8ba6abd705e42be4b2f8b862cbaaf4c76929c9579eaf28e2f0b1e2e82af2c5830b0a2e9aaf1c58f064504de09d8137041d578628485f698bb17542eb85c118b9577e020808cabbb14042ba55dbabb617542ec8b20abb72ed42eb8b2ea96752cc0c455d98b1638925cfc589173d575e2ea85d70b9e3142aeac21b07aa1fa41bd840caba7574c58784cb15f9574e26c84cf1cf157461ff8197041d573e0cb83c0ab9b2b7c2698de8ab972c5c2698e7e9cd739ac7524e7dab963a9458984d31cf9572eae584dd09aa39e2ae5cb0f09a22bf2ae4c6dd01de1312ac4c16f2b11571eacd9392aaa30f9caa854d38446534a572c4cb09b22b92ae2d5c31d4a4e2c73455c3ab8239ae73584cb1cf9570626b8e10ab7b56f45878b1309ae2be2adfc19728e156f6ade84d909ba39aaadecea509b639a2addc5590e7156e63878738859b087c16687f3284a22a4208557f831a1dc42e283af2afe06ea34dc69b0c4e1a72082d3b30209555e0cb9556aac71fc41109562908305bc3a381f1112a0d2a12dc0eb04b60b6241ec5010af103d60c683f7042620f40da80f501f2204c41d8188907b210441e883b102203dc0c455b7857e0f02adac6570e6956ce028824eab171b74ac555b185a608141b155af837256b60f58188ab571da43c755a985ce1ba241cc89d1071569eabf81b8ab4b569463085e11cd156962ec85d51889568e01f8088ab4312a4acfc8dd1225064e0c9815503b9567617d83acab2b05bcaca559b82620c3aaccc1790af5565ea2c878cab2b180c1fb874705f6564e1a588970f7d564606a80d31a2153963f394e4ab1f0b64129825b072d563691a82d8ab1703bc16c55898e8e0d2aac3c90d0c25561600c8158ab0706741075579871e107c3e187c52af1560642381baaaff211445054eb831a1daca7581ba907f176441f557d855e4ef2abdc3f7113620441d6816505f20d7aabbc25105aa0b4c3e99576aaf3094416c9577840a0d82abac50127a1557e1ee955eaae70ab4a5fc0ef297d55161ff9544aae300fca188024aadf07fc08e556d8cea118aa67c223299d0c1e1598306aad746241389152aa57184c9d9952aaad323fc4875567908a22baab2d50b0875558e36280d510595586368951aaabf5494156841d03e607dca91555d8f9a53ca183c3070049556e3fd943caab3064c0ca873caaaf0ab4a31551f831a547aaaac193032a0092a8fc3d12a3d510e1149442aaa706640f05551832e518aaa7c19302aa077aa6bc7e90796) (q (ReplayFast.packedGroup 6 0x40d27ebcedb0802100c3378267002e012c007892f04d20a4c7eb8edf20021934198802d0472217440d90d721b603cc07c8f3303aa033286bc64d1dbe00b4198823910b6229442e881b2002005c025800f217243840c3807701e603340d381d321ae4212870c64d1dbe00b4198823910ba206c800804b1e6603e486dc18700ed435e203878907b53f5e20084030cde099c00c800f125e09a47eb909ca19700ecab28236a17f00bc21d943300f54276325833120f300ecb774fd78a3e057a7c6c2c30d560ae276dc401080619bc13380170096003c497826905220a4cb5690611db6193c01d823710ba206c03d8fd701e603342008403125e0a441498edb007609a4b56864f046e217440d88bd08763f5c7c681d50a6641e2817c6f70d253e362008403125e0a441498edb0076193c3378267009609a47b98f8d10ba08e419296ed205d422e351944128a10a36146802f117e22dc40e892500fa0ddca2d4fd7a0ce3fdc79480531fad417e40d8f009a6b011469a86490c9e42fa69ac0451a6a3eba826c893102540fe31886c0a00f195c3998ee58c721b0243ac2e72b5221d44af4ced85de0b9c6764edd8d52506a601c657180534d676e8d351dc93f9e2a294a09dcb59747724f3980765bc411c4f0180a601f2772d6a91ab5350e3ad8d5a9a6b5bcc69a80371dba5ab42108d4321b63b94142823910ba22f429d89609dcb00dc32b96ad0802100c772963500c24384134900704ce419c11c863310b6229439a87870f461e8484590d703623bae20383da9a871c748268d431e023bac13482832c6a58dc76d4f01806e195c20084031e0258d4030826904ce08e4319885d117a10ec28f85410e761e8488b4d438246060c29d944a9a6b3b74b5696f31a6a350c79c8f9d040e1f5c2bd8d530ad240ec8854fd781f201ea79cc03b0842195c20083fd050a417cb7087a112c2147c1ca873916e61c3483c852920e9350e038871d209a00ec21086571dba5ab41ff90db1f020a1411c885d117a10e44b0851f1a863f5c7f383652dea3ce488e4fe78cae5ab420084031ea6422c3d1873b053e18cc1304f5387fe3ce61cf8d369a870afcb6f8f39091e432a69ac71d2de6413432b96ad07fe0ff47a9903f1dca4384b58900720ce1e8c3d0908b21ae101c69a8d43073e12647eb82bf1e713d4e32b83ff07fa3c0487096b1204a41ec3d187a1213a445c2038d351a860e7c24c8fe7057e3d4a81fd6f31dd60a0c81f4eebadca00ec21086570fa2080420084030472215442e8801117a10ec21c851f0e6e1ce43d086330dfa18e4386826710a616e4025801700c2114c241846b1dd55bce20083fd16e60e5483056b18802100c03094ad04cd417e3318657050a08e442b89250d0e1b8436090538c721cd276ed6ad07fe0ff4b768edd214a40d4b79842306420c9418d90c5210a40fc7bd90610cae1e8c870905f07e23b7c2a881d3057a00b402990b31e665ac47e8503b8e1a04cc2a8946c9dbb1004201803b207641341908325063640fc8298657223a3b7415e82c1046e217441188bd2dee5be403082670c665132b7cd6f51d8d5bde1ff83fd07e2069cb7a8f0f1ec63d9c07c8095016d5bd682f96db8a3e10ea82fc40108061cec3198267001e00640af4edd8076417c8708edd2dc210ec28f85230e761c34849511d80761e8c3d0905f212e14cc21d96e11dba43861479634a0a740fc01d96ad07fe0ff48709123213e3e8c83f86632c6e0a3c78480532db610ec21c905307e21e9c299911ca0a7075c0e9911d09323d6281fc2692c6a09a420083fd207e09fc1428ecea09b5bb482c9053209a09a414296351da9413601d82370cae217445e843b0a3e1ce439b870d0f424124294904ca07700ecb7696ad064e0cc4817903b20a658dc134823710ba215c45e892508761c8cb2956f3864e40d2b78c857124a594ab77d56504715bb61ff840108060c4418786330032099ab75c3ff08024314b389034add3027c15c56e7812a02eab72d6ad0802100c32e866304ce018477256e390ba22f421c5627ac4e10e2b70c02d2c4d5b7e1ff84032dbb1ac405582b8adb710041fe88bf116e207442f892500fa500c3448383072a41fab6cc02d064e500a022c65900895b5ea9d8686adab5b3472d95e317595b4eb66942317595b1e3518472808b0114b6696c6ada3004c22356cf8ffe215411c56cd8ace0c8c2c18587175d5b2e3188480ad93003c46956c7808a1f5c7d796ad040e15ec5d68e5d0fae3ebcb5682070af6508e2c78e5a808b3ebca11843f008a234ab62c58f1d215b0e1ff84012ce13f6e32283291fb55b0622a861f09f55afe22a84fb2d7b201c46349278c8a1a2449389210e4e17542e48ea0ad772f5cb5cc5851d415ade326832704715ad62c3858f16092c1e5838a7f0b0a2c3ab57c0f927f9597e9fc8236a7c3181406e81f0a07f0e4483d4f8d90363b060c1807c8167048c192965e808b147cb5683ff0802100c00780110026009c0238041008a097c13382690c6218cc32e866f062e3b0405990db1dca3e0481d8efb8c92048c192823710ba20cc0c1814e816702cc7ce8f8d1d8e1924029823710aa217442b880110362494229807b0d0e127407993e081670ffc20083170a3e02cc7808ed50c92048c192823310ba216c419892102a206bc77d85531e123f6e38096848167) (ReplayFast.packedGroup 6 0x14ec07b8f2304863c6409183250c9e00ec210804507fe10042018d2d1a72335c17f823f0472215442f82448487048c192853b008a0ffc20084031a5a34e41218cd68547193c01d969084870a8c327803b084208fc12196ce90a304ac4284d2987fe0ff40ec87a507e1214638384fc854b03dc4289085054a3cb265ad3e112390a9601d864f20623ddc1928cb510aa10849fc8fcf054a14bc2a085452126425c695909e99a3195c39d42a5808a0ffc20084031a5a34e466b82ff054932d6022823904d63fea428c0f703f2080465a8f331e463c3c0ed803b0c9e0c8411d885510be2142122c04507fe100c1224851824610845ff8d2919a20e7c4288f1899a3108402283ff0806334412187ff01263b52428c04507fe100c1fe82ff0792334c122c245048621443ff869f01260ae2694c53b181132d607b8cb501ee40d4190804507fe100c9fc8fd1073e51046684cb587fe32d478e8f6d064234e41cf8d289e3b193c01d8eaf866a5a4265accb50a763db265accb50a7634a2695c6572cc534a69fc8f62996b0c847a94885860a22144284bff87fe10041fe8d291a560f245ff4b39843e535a1f9c24b0c3e0c0a18bc8331fad0926430824c81ef0be407b864f0c9a5baa07bcfe12d625b8459c80f71eb25b84b588fe1167203dc787967f1e8e00ec65a804504d63c7207bd67f008a03dc124910b062e0fcc135902487e700ec65a4317ad86448a124d67f049214bc2a296c32221092601d967f08020ff412483f3062e0ce411c885d10663abc0d393d516e641d2757c3ff08023dcc187431787e600ec022823d07fe100486b8eaf047221744198151034e3dcc18b86330c5643d47c3c03d2d393dce009801d01993abe1ff8401065e41fa1f9d6af0089092620083fd04920e4c86b96c30076011413482951e1201440c1823708420ffc200885510ba1ffc41980930296069c18780130199092620083fd07260ce401d82692ddd03de1ff84011f3a0c44b3f8f932d5a5b0c7d186ff0a5a0be47b386392b523d8c31586331ee63abc01d804507e609ac163823710aa2164435886111d221e443e8f87282e1a4c34c85970dc20a5427e84f72c6a0bd476380090252087c07b884104915ab601d804507fe100413682c11eee0cac11c885910f20c4431986390c5656a43498f630dc25ab47b34b39ac9a2ce286bc12121ad2ce6b7096b11fc25b9459c4f59ad863d6259cc03b2df22ce4b7a854506725bbab7ad6c301e659fc02291111e1214bcb7b4b39adf200ecb3f83ff08022ce483a8cb520ff59c483f4b39807659fcb618b39221632d48914b39840e1f5c14a85790ac22ce265ac3392dea08e259cc53b196a32dc2c28b38adf359fc7ce8f931ee65b0c7d1852d2df23b1c14a856119315be6b3f8f932d863e8c29680f3008a5bde02890bea05f194481756e5808a09ac134840107fa0e447fb56e1ad6259fc17c804521663dec01b96e52dc25bd411c900184d64002b7ac6ff0a620494b76c85510ba216c4748833124213ec0a785870e555b9619c96eaadc7161c27d56e185f25baab58c3ff0802566a152c245054a214ab57c26b04da3fdab56c4072c6b0b1c17955a987fe100cb745565808a08f414b50f5852e1a627f0c3ff0802566c7f050ab8eb61caa7f0d0ab2cfe3f847c98523007610ec45f885f12163d9a86dd56528053f86855803b008a09c4ad4940310ba22f486d83ff08023f84b388f589fc300ec02282712806217445e90f51fc20ffc2008403013e0ae431c83109fc359fc7f0852f087543d601d804504e2500cb3f83ff080243d4b389110a1eb011433283ff0802049429783110dfa1c3c87a55a9a15600ec02286652cfe0ffc200840306720c3c1888121003a1bf431c870f05723d647f591110a5e43d44859028a1eb108442a88e910a613f435185972d4643d2855c2f907fe1004855959b2dd60ce47bd50abacfe42cc2138f33008a199413882f907fe1004201830f2b360c44b758121003a3dec37e8639006e14c415c94031fa22154474885309fa1a8c2cb96a3215552867e89441858e40029fcc3ff08061aacb7451178b3211d2870c85f0469429637186869faf06140a74faf8cc61a1a7c0c81f118211ca57dc6fb02361b8c07e8afa9dbf0b9c1778b489db74fe4b0d4ed587fe100c7c64d35adc608e2022cfaf008a34d476d8f811dbe00ec20084030cde099c00c804b001e24bc13482930c9e3f5c195831b2dda40c476a8ff102b2074cb578f229faf193c2008403125e09a411c885d117a1004201866f04ce006400796db02bd3b7e7c08fd71db61004201892f04d20a4cb5690a51dbe431401693a5206a0c6c88e82329f033f5c76d8401080619bc133804b125e09a41498f811dbe3dec0168181065e01f440bc81710ae08ca86bc12521ad3e062008403125e0a4c33782670032012c13496ad0c9e00ec8708ec71f02445c11c911d90ba206c0c38f00a22f0c6cb768f6ca1c300ec327832f04722174419881b0a7606140a78123024a435c03e8ed4a1af0ffc200967f062e1c3c8884fd79db61004201866f04ce005c025800f125e09a41498fd721ae43840c381851d8d4386325803b066208e442e88bd103601f476390db8a8a10ea86bcedf20023dec3268331005a060411c885d1066206c03b80f301f23ccc06681a7289e052485981232cfe)))) (q (q (ReplayFast.packedGroup 6 0xa9e02d8041008e009c007812b024a44f415388550c9a08ec198913f046e09a489d890b04d6452489b866f1e650a9e09280470082016ca70824108520cc419b91410256002c27882a70f4e157a153c047008244fc4358ecb1d8e44f43268659004e004c00786c1057a0a9c3709139227618cc389871727b24524485827f10ae249434e86c98eb21a1234ec61d0cca0aa489b82c5069a099a214c04700820494095913d1d963b1c09380090c9a1bfc28f8659004e005421484270476216c490872d0e561e1c360875922921bbc37a95430c821974429864d0a3e216c490872d0e561d743f187670cba21847628ec90eb245243379137227609ac2cb42a7857a0c54189913922760e741a682a7058e44da2cbc24d049e1b243a295928483016c37f94e10a3e19640208047004e004c00784270d3e18c431c86a90482002c0958125227a4514326859710aa216c43588c110a6248434e872d0e561e1c3ac875d229244fc34c8291226e199c8a18461093a11cc2459025228d1a7619b831522820e741d894552271165e326863904760cc4189913f069a44dc11b844d84d644ea120d4e100b61aa431c869f0dfe147c0208047004e004c00784270b2e45143268097089a215411d80d9066e0cc418a8313228244fc1ce83b1069a44e489b9455046e422c438824110111136318869f084e23a442987ff09f6159c22690b88b2f016ca708f630c9a0ce437f851f11e6250c27d872b0b0e513a209c0970922445a123c91f035322741d640d9864e0ce489e405b8082016c8c2804722960494a70851f004e004c00886a90906165c06c886b11d213f442886230c321bf48b58fe122f60af48ac9455073a0c5206cd4e10022010402d91850d52120c2cb8047229604947848f0d0a3e196401380150026003c214842710aa0364192833522d645ec9eb82bd20021a748ac91910c32025427e88f3001a435c320871302cf4f6434940d990aa20bc3548f091e1a147c0a881ad035e45ec8c787a70b5a1b048008233232209a49ec866b2921016e020804722960494a70851f0cb2009c009800f0826091c8c7805b2322036440f882f02a206b48bd87a7057a40948ac918b091640c206cc097024a109c47487ff21ae036430c8f1881b3109c04b81250ffe21ac123918f10263c1c7858fe1047645ec42e87a7057a20cc8ac8151029e515443e81ab0352059c06c81f11142409487a918b09163c3a409c6170d463f848ac82bd22f5091e04b8125035e12442cc8151105e230447484750c4613f202dc1250c923f848bd80971e0e3c2c21382bd2002456442a885d0d4621ac3ff883328aa21f40a8814f01b206ac0d4816703e2204c45090f510a6091c331805aa1eb1c1438383ac8827010404b80472296049432c80270026003c2138325066a0cbc8b5917b22ea104c248848b231e462c3d382bd22b21a8c81291910c92400442a886b28aa0e7418a830f0dfa0d341239156a04b1bdc3608631205d104e0088041008e452c192916b066a45ec1979175012e0494a70851f0cb2009c009800f0826400434e91910c2e18648128f0f103d40960078013004e010432c94e1008e452c008832522d60cd48bd832f22ea104c34e86190c2e40048c88097024a147c21380bb204a2354468800d100e435c78cc4fb0ace15a478c502581e6025c239849d21ea40948c550f58dee13aa787c427118223a43ff847309f6435c24e856908c24602209c0971e123c3442a885d10d6230441180bd0176069c0d780f3231e1e9c15e91590d46515443e847308ea0e74162849d0b2e0c3c1f881a501e20d3c209820e8d3b0c948b58f091e1a400411b919104d21a7437786f52a8645a4787826b22ad435e337866d22ae01648c050c58cda1182426d0c502a12036406884c848f1a8c43587ff10a6091c43e50c589fa23a441750b988c6450a859c4fb00121152842c27f2dad41fe351809508ea2354439882510be0aa405d82df046d40d627885bf206941863ac8590a06b16d42cc84911ca540c6b73902581fa45a2800c649047608dc192832f04d209c48b5917522ae0d34787863304c93f8619a81ad279e08ea7e8c6a909013f3e31882629f3b1ac42414f93aa7608da7bdc5f1033217ea7bbc1990b793db61d883149ec7217c4a24f5990b62484b424f538cc63d1e02984529e670d341324f2d8cca56ca791c6630d113c6623191809e1f0cbc189834d22e93abe1a683129a731d44af54d2d8c52189c2568461002e1202694c03b047521960958321060a0fce1f9823a862f093417a887910c90bfe327803b046d0a9613582368497169ca3e4245807657da121c0f70486091412582ff054a0c841928f7685ff193c01d851f1eda3abc81842a58c9e00ec28f96908497091412180f72cba193c01d82c10a3e01147918f0f1e52048c192826d04720c5c42e4245848603dc7999035008a3dec122833f2cba4182122c0452002048c192803710c6431412290850466048c28f885510ba047c419830302a21c1c0d890b30a9242e2122c037064a048c02282ff0495090e15282430489218e326870104720c0c1f9c11f10a9092e1f988550472186430a830310c6092a1f9c861023e0fca17fc2bb2941091679980f7206a3dec1928403048a335c15d8fd128820112122cf7b0a7a14dc8628d292171090e15282c11e1e) (q (ReplayFast.packedGroup 6 0x155c7d08ebb02863c163278d289d771284b6190c302fa3d5c01a851f22b2123c21b88bf104a5a1a72fc70f1ed93916b6190c302fa3d5c01a84a10a3e45642478437117e209404b85150b32443c2a88fa1035e02f22d0c6070c1650aa0bed6c32186128428a91450c0e182c82b911b0aae3e840c18f05285643cc0be84872d8a440a0bec4a120ae446c8fc93d52286182c303942b21e617bcb6190c30a2a155c7d080390a92443c28f91451d7618242fe95f11cb2397c72288b50b4205f29eac4a120ae446c8a285150aae3e840c18f050a9252728fcd0572236145430390df8f4217da82bc4a10a3e1454303860b284657c445a88e927aa580c82b85510086443c2b490df23f2056282bd14527aa161ca1195f1117e20d42df96c3094218243038fa10aba10bca1a9057228a5abc0a18d5aad5f048cb6190c30072128428f96aeac0745149ea8585284657c445d8907117e20d42df96c32186128428f86090c0e069c2f296031f42157401c842f286a415cb67c1232d5f0c940a85603894214543038551221e1664b5190f2a7ab508caf888b511d22304250851f0a2a181c9ea8551221e5a8c879859909f213dc005862308e957c6b6190c30942147ca27c03b086d508eb6190c3091a45629eac6070b7e5b0c250855d0c121454386851d003245147d081831e0a00f49ed86092206183471551858cb65902893c6090b1e57c2800d68103f6080c30388ef2001128628a84a12186449c4778fa0a24f145425090c30cb645140c184451e0924663d285f089431454818910f0a46449a229c0590cce114a0bec7690fce161410e88e9084e04940be84fb01ae1c0c42489190f7e1284b015127a28a387e30489179c3e161471045158c12181c89394232d86430c763864b21e61234247911b1eae5abca2785f30be2069c0ea87871f4200e419c9185221e10bca1a851520ae1bf448b51858dfe46149ea56afa28a5b3c78296af2d86430cb678f05005e147ca118ec721e6123c7ab848d2236449c32591450c0e152c0ea910f0bee1bfc3c3843b1176248439385870b1e450ab67d6c32186508c76390f3090e440c305848f1eae5b1608784e8ad87182ca1186072d9e3d5ca1590f30cb25434b208f052d8a5b0c88d56cfa28a3b1c8798491223652f432c8fa12c82060c78255e38c12578a402c80710095b168a2969d030616647d09593221d5b0e8a285552d5f060c7d05423a8465ab2af1d5e31cb5508e8a2860928455ab63048322a847161ca11569da28a182430396912d723a4ab48c6090c0e161cb62567f80c650daa27c5450a5a513c7d0567b8a9a40c2ad9c6090c16229aa4ec6090c16443c2b488a721bd245e19486072a1a56cc2f885f321861e1c0d3864b0e5a527448b508b8c0e422ab31c7a10c0e155c2f854bd8cb252f2b1ac48f087957b605795eb83f6080c30385f3165e076aad9c6090c0e147c2a285312186443c22080130a2d56a63038c590b06316aac9c54f1ec5553621e950b1a5154de2aa85f2a9af181c30580ab0d6212122fac7a50be952863878314a89f3d8c887518f8c0e5104234918ea883182ca274bb1899613445d84bbb9756135c5dd40d781ae036c3ff518b92421c9a8a2cec721e645143059441231611a4a27cbb90b062ef28c5c60717aa462c8a25441ad9a45129f0d5150f152f0e3038bc2a79f18243038f3ca3f3007400c8131286e415c3188851090a1664879519386c60e528c8c4990879463e5ea918b8b062f5a8c0cb2b23022ca28c2d49d0e5946062e08b20a2f72f7c5b7872117b91a16342917b17aa17645ec517b8b8a17345ef4bc397862f142e28b24a2eb1c3c39a51599d8e43ca8a1c6090c0e3a443058e731cb650ac8a151578b8239428a4c593228f23dc45b51458c1618245db860717963b1c5d6914388d243ca89ec02901f2448eb2f80809e4f18242c795ec9e433d5c3238f271e42448c8655139858e093289bc7a10aae1cda891c51f0a463d8c7a54f219e423d5a88bc6090c0e1bf437f8f4b21af04cc28e4f279eae3c4c7938f5d21731d64798c3391ab53c9e7ab8f131e623c9c6ad4f319e2600e4323853b087622fc41a8f132172445c793d0d71e62513438783251e4d445e304814f0b1e43d62c38d76a1af0cd478950b98c12181c090812502463d2c79387190a39422e3d085f09ec718243038f62a0631c3428a500183b617ca7b1c1330a2d3cf621794349e4309fc7904f198f4e075c2fa4f0f867a0c0a783cf3d28d63c5a763c6070c163b16354847c965f181c3d385f0914f018c22f47918fce1e42438c78303460f02417d5372a99204e8c991f9091e47d23b3c22d05311a7603688a68d0b2ca45978b2a889b153422244298c8e09de3b082770d110a9eb5a8b0681b31e9c2fb405b804e0a9c02d864d29c2147c06c83390dfe5bb44a24241906623c4b71814e8477016412640d9854e016c32686ff29c2147c0208047004e003c12080d90476215442d88e9124213ec39585670ad21d648a196512291090602d864d0dfe538428f8041008e009c120913f066208ec42d89210eba1caa120c04700820904153805b0c9a1bfca70851f0cb2009c009800f085208dc42a885b10ae23a4490892509f6159c2b4914308c6197433691490eb21a1439386e12cf510a6134844d1e6610a2226c63306260d34214c44d226d) (ReplayFast.packedGroup 6 0x39847238e65116a22fc460882508ea02e435084d3044253920b6cf8503f6080c0578e4303b6129c7bf817d02da3b2c03188d1286e3e9c3138633051b1e9439d416d891e00d4323860b0c123e14a358f61012e109470e8ead0bfa09e4028841308723e9c45a88b72062218446087ff124a3e5c127847502da04ac3448687051a1a843f58596894f2cbc0be86090c0e154c7d38759094d390e30388d121be3e9a468c17d0c0e1d6471a44138c8a014413c8029012e10e445a88bf116e2184460881d124a093c126847508e201ec34486870e8a037436386a101f61d5ca8884aa801b02bc0fd8203001a104c7cd8f8b03ba234270ec6090c1619943318f6128d63e12468c4911f4e05f43ac8e1d188a1714734444b9872171471c4413801a112c468841309225ab270ec6071cc5104e225800d08262344248959302fa1d6430391150b32398430486070b063962468c17d21f21d64312c6091c72579471746118c12182c33286631f7651ac866459d8c461874859459b8c8e0a14344456b8c12182c33286631f6e51ac85444f584fe4012209c44b001a05f420990af21921d642b58fb709ea19943ac8645084a166485b887311a21bf431289250adb09c4344456ba1921d6429a8645084a1824303860b28d642a433184f50b3242dc217943510e640e446886fd10a624ec193872a89eb182430384a7ad763a4a252c59d0b36503a229c6090bfa181c3058e1d1c7238d471784a7094a1844307859d0b3615b42b5940e88270034225817d08261d6472184f4882705f420986650cc63132209c17d006a191c2999191116a230487c8413117e2074400842109ea1d848418e5110e618cc729885308a63f1c7938e751e1a0a147804e75807e0a3c72ec0610119114e303940108a6160c2c3846f17a9394e304860b08ba4392728c6090c0e156c88a85991d0a160c7404e43806a191c303861f0cca198c6268e430a7e156c8c88e871d1622ec2e1918a9c8700d430486070c1610bca1a8f630a3e464445d89210e56390ca3583272079390e1938fac989b18243058fc728d6439227ac499006a191c210860709ea43e42999191116a230420988531cc62346304860b08de39e473a8585288121ce304860721ad104e30486070c461bf420990d7222913d601a86470f9e1f1c303853f232222d445d892109ea156c7438e8b0b8617143938e8f189e1bf438086ff0f520f9c694904a89eb14fc32384210c12181c21794350266147437e87270e561e241938853208240cc35182bd1f95112e006817d0c12181c8779121012e1914225851f10e613d485e88d1221210bca1a90510e021d6419394a491a343bc0068097089605f4890887327e213d60be91210c8a564c88487590942109430486070c1622242b490d928d656cc7e08eff00a209e4344892312521ffc40d84f52d7201f2444c6090c0e182c7498e7508d23972439c51f094200040028035005242f477f95932b66442486c86ff0ad25afa225c03322423d8c88486ff02fa19148778097088242f4296848f0c12181c3058e511ca6390c21e84f508de112c45a4441808e1102250c6090c1619943318fc128d64362006c00d094223bc468888910e642f2225c8c1084a112c2394873891e00d40be86472062442404b84250c12181c3058c4d1ca2394c721843d09e613d423788b508971ffc429804b089621ca626d0310a464422444c8d1189a14cc24880af111131362489031015e1f3c0fd82030c0e42dc2cc90351cc217442e98e6518820fbc0f048d1a06202bc87590ef215e1264294888983f6080c3038e531caa170c2e28e57187a1e8c0f044a1a06202bc0fd82030c0e3e6c7c581dd1f2e16642508521189912867c58f9b20623e5c2cc84910f9e40d430385d31cc100360be851f001a3e6c7c584a10a9a3dfc32380352322212e45f885f12163daa250cf9b015e07ec10181dd0922181c7cb85990c9212847bc81b31881128601982bd1eca41fc7b544378c924fa2006c17d0a3e15642a8843710960254250910921de42f421386a30c8e00d4247843d116a22fc43588e911123914828812b0e0e13ec00688530ad2012c439c65d286e4362250c17d0a3e15642a884371096025410187cf10e643ac8578647006a126421e88b5117e23a446886231d6e12848204eb78aa243ac213851f0c12182c09584fb001a15a4025845f21992346474886b084e02544448e45208204ac38384fb001a214c2b4804b0cba50dc86648738d463adc85b8599082623544688873100e214481c88891c893ade35184910c8e00d421e88b5117e230442f841312164072722c70f1a5304c418a4889873a5152425c7cf04063f547ee8fe31fca191c01a85992c6a22d447488511f9612863878131062a51341e0443782fa0af428f85590aa202bc30481fb0406181c0f08437216e42bc85e90890b3206ccad48c52886f00cc324843b0066192445a88bf118223a4412885f1a5208dc134828304e20a14425848f012e02f405d80f30942426c84a8599086d212e8478321109510de38e8851086e212e7dd906f208214561a693a4886f2144247809708e202f423a80bb0c4603cc10980d509fa049c0948437094306cc77f94871f8110de2fe8eb706762224425417dad3a5b0c861817d1eae00d4250851f0a2a45148ac848f086e22fc42f8e452236))) (q (ReplayFast.packedGroup 6 0x185430f860b289615acb66918f0b821844250942b01b6049c62680312cf25a12310c6090c163efca3590d48a57185430f90aa87431824305845c864718243058ee928d63b32155c6090c1641aca358fb082530a14b6c400381b2212c236800d02fa181c32e86210c2a19943318c4d024e5a8c30880031f723eb4a1b804b00c614ac766802d2db2215442e88bd057e3ea404c87ff02563efcac98f632db615aa001c17d0c12182ca3582bf0cc640f419386072d46184430f861d1fb20264160908d073e0aac001886b10aa24fa093c6090c163c1a06cc00d02fa182430580d90cca198c783817d01b219944258663189a198432f861f0c42197430e846d0262181c02196a30c220afc9f9864902624f3c3e782030bfa0f04acd834d1d623efc7dc8fa91f6650dc04c83370096018c2958ecd046a00b442a885d10b62024435881b1242049c0949451055201f403d83a101a608640af88490a3e1efc3ab872a81b305f4324846d02624f3c425800d0c0e03647ae911500865a8c87c83231f8e09c40ac815f03a6075428f91210b320afc9e79115084e1f3c1018fef07821a8c18a86fd10a6213c42a88f1046e001427e4323808604c43e78203069a0afc756959a81b3212c06c8322924f0a3ca3c40d988da0d345be862b2b3604c49e787cf0406181c49383c112c6074c9c0844301b2156a4b1c46d001a1f1c7908f37008e566c098839527520562493c46d069a566c098800d03f6080c1d882bf1ca23c8479b81e1295514ae13882851d990c8e0be864908da04c49e7884b0f9e1f1c1018323008605640ea81d30f520afc0618ecb0782258cacd831500960cf431c862b0d821b8434389231256218442f824f046a0cdc7d9432388da00340be86090c0e3d2c6b391171e2e14ac1388759124e0c8a425c46d02fa212c4779663217a00ec72391090c92148c21d88bf10be242c8114d6788da00347288f509097212c0be864908da00343038b2f1ace5a8c7698ebb215e00ec294843b117e217c30396a31216403a769c2c11c8e1f3c10190950642412cadb8e449d77166475d4ecb84fe09c47d54ebb8c12181c7188e290b0638d275bc0430f9e080c0988e45004a027c756d3f307813a1e40e88ca9d0b1a24870892a9ca70144b074d759aea43d45b74d758b06163c5b6484b909605f4324846d1c8e195c00686071ab62cbc6b396a31aea108401d823910aa217445e84390876147cb3187390dfa394c246852921d5394e32484a121de11ac4294d758c0e5a8c7238609215e42dcb3190bd0b3235ec2c18d749c8f15447b14d679e423cda597c8ef08d9212e236800d02fa09fc13882851c8e3eac30396a304d205f45978d5b0d02212a597ced3021e521a425c60b0c1251ac3ec87c72016405c37d9673201d11b6006817d1e26212c2364885869a0c42425c6492c323dfc01d884b0c0e5a8c7c584390876123428f908b1f3511b60068f1302fa3ab47bf803b1f4e394c30396a31f1610943248e1d0c123a1c21c843b091a147c2968f9b1f2e2cbc21794350a2e3de47b88121066e11ac442839f1d0911ae303860b08da11ac6b34e878c0e5a8c7c584250c92387445a8e8710a53ab60068f131d2719649e54e8b8c9209fc8524e878d463a1615f8f649cc7181c30580a10909394e30486070dfe1c047cb8f3d1ee11c9e3ac87269ca33c84a5e8f369c8f3c844778f369c8715248184afb803a0582468c01d02b110de028935c817322fc41296e6801b3b1c00680b9006605f432494bd15f623448028e43117e217c7288fff1c8e10dc816832102da3fd2728c6071e31391e19b843691a32bec019817d0c922f1c42e88bd11a2390e23a9663082643ac87c852d08752beea5e803302fa192428f855715f61b84721827f178e217442b88bd124a10ec2b586c92191390e0198649201e401481696351c861d6445b8ed3124a0a143464afba97a00cc32480af041a07ec3058afb087622fc42f8bc7205a1d6472181151cfa13b480b4e43807e11d480e86490eb21bfca528337064e3ffc7fa81d71c3f04c40ac4bc78066242a57dc0330c9240142b590c904fe1d6448cd53d046d234623a94bd216e05f4b3190c90eb214943a0ce1f178d1a86332805104f209322fac64927dd165e3248236894f075c30385570be911d62a58f6282db1c3c0b64413891e10e20b6c557180502e60068f8b017205b47c8849f1f2202bc0be87d9041a1f1c0fd860b15f63daa0b6c0af2bd605b47bf817d091e025c30484130eb23e9c2a48f970ad2578c5d644139efe00d40be8647087222dc49288bf104a387430586830dc213b407980ba82db02bc0be80db1f4e57ac3ac8547111215a47cb40db8c0e154c48c900081733e1405c8f7f0cb2182430596c908bd02e600695ed02fa3e147c5848f006a191c006860b0c1251ac7b08e1d0a3e10f445b892501721e8413893b51f4d02e600680af03f6080c30380b903b617da05ccf8b091e00d40be86470a3e10f445b8925117e209445a88c1117a3e14006816d0c161824a358f61012e109470e8ead0bfa181c209884f08e61db413885f70d121a1c0d387eb0d8a02e426a88b7124a22d443086890e82247446f84ab01b6037412644138d460af47b2416d812e16fc057817d03f6080c303860b1c86069c0ed83c5094e3dfc3238035091e05b428f85ef087a) (q (ReplayFast.packedGroup 6 0x1c3c1f9946b1f560a6c89e8b3d166e2cfc59d81270b0613cc344892310a61a7c23784a687e70fcc0688323005a0a143248fb9201620241a6913d0c620c440938e63073a0ec48668fd9121650eca2844a181a20c8c01682850c12181c33e842f286a197c2508c4d2062391c28f8efb08d912863048607085e50d432f80d106460a14b6c885b12423f6c0688323050a1824303842f286a197cb6c885b12420c9c380864909425a7a253ce631f75128633e800d024e11b430486070c16147c7b18621094e51ac27e90a90a52128486c44fd8cfa11b428f8f630c4223bc27e44a78cfa11b428f8f630c42129c27ec5251899129e33e846d0a3e3d8c310800d024e181c2538fb70a5212847e044a78a3e109632d93828683049409183410c421c6432f43f38c12182c2bf43a1906218420d5c51f0a7a149c33040d1ab660e8484681ab21a2034431886270c0e182c33e83f301e6043c093900b001a00c45e3885d104611f4b2082bd219a42a47ec848f2dcd0fcead981ab21a2182c27443a1ab6606ac868860b07425b1409341abab66129c846900b0dc61f1c264867d0fb21bec7dc81ab01a218c40018649074209fc0938e63219a10942368037066a0fca212c4250c12181c3058e470c4213f46b58d791afa08d423784f32bf513f6190832b0cbe145415544a7ab66402c37187c7099219f43ec86fb1f7206ac06886310c0e09fc27e800d08da049c72384a71cc6188486c90cd0b3233046be8259051e4e94155831b0cbd13f6ad98fb92016018406886330fba083401b83f3064a0cbc32f82ab069a0a3c23ac31108d70ec416b43f380060fca1d0c1ab01a218cc33e8649001a0d0401b8fe10a3e40c42938620868318243038121024a147431041ab81a218d462683412b6606aa1a0c6090c0e1bfc3808621286a197a0d5cc4d0c8a03443198631000619f40d58341001a11b409388731cc61884866842710a61a8c15f8fd88683313419c80370c8a402c13f8f59047106ae322893b03560ce4b4241ab927621547dc864501a218cc313867d08da1d0401f81ab047200ec8548e7505561d6c395851f088d06ae19383310cbe0aac1a68b7c81a3034432f8475055659fc0d5833109f906ae068865f08ea0aacb3f867d035642a41a0846d0742350c62643a18cb61564adc41ab81a2197c23a82ab050619249e786212cfe19f401d823910ba22f41d08127001a06ac76390cc874300ec324967f0c0e182c1d0942b219a121cb6290d08743034432f93cf0c42148c21e434181a2197c9e7862108ea0aac01b82830c9208e442e8833060b04942938fd6841314c439541ab8a5e58d2068d67f1f720184038856b00061f6410682090bfa1f5417c83a105560d7c132826704d24ef4324831b29ae433421285f3189a1f3c09180370472215442e811f1066208c42486210e0e214c1818305057e0d0409380970ffe11ac05e80bb031a06ac068880c909340c428f8fd68f9f19f400682bf024d17ce6a182aa874359fc7dc892707423ee414780610c12181c3248325006e402c13f823910aa047c2f986fd0e0e188428e801301191d0613f900a87e7192413f8e8b2a7608e21d0cfb90cfa39d423640038cfa1974332866300060c8cb3f8fb9074211b41f9865f0f9e39d415543f38cba19943318003064659fc1f9847505561d0427ec32b189a4234387944c88eb59fc27e43a18cca198c001832307e619747dc8325065e197c23a82aa8007199433183a10cbe1f3c15583f30cfa0c9400147cf86360fca1d0c6630cca0e8415581870ec22e9a1d0c6630cca1f3c0c183a11e7e31321d0c7cf07e61c3c19a86650cc619741d088098fb208347dc908d069a0c4c188801907624ef413347cf8cfa000a32fc6090c16197a3a0c33107e519fe14282388cc3313481886208be70cf41a6903d02460c0a2b5c6090c163ae4a358eb08a57590c11c44fd9f7211d614780611e650fce332866307e6598462643f388ea13f433186650c2a187c32e86090c0e0fcc310842f286a391c818854d0e1a38742b5851d0072048400c843b289650dc45a81831f723ba481e811f0be50fce23a84fd0cc6199430a861f0cba182433e852b0cc20fcc23685591ade16146b643f3824a00dc0c183232b663ee4493833d069a40f41f983028cc314ac23a867f0cca198c19184750c2a19f4016828504722174419881b00fa0024330467f89fa198c332861f0cba19f4ad98fb9124e0a3c0308f33067a40f40958303110620cc330cb2f0c2300dc0a745f39e1e249a2bfd08d28d63eca295c56b08ea18543ab867f1ab512860ea85f288eb198c332851f08ea3134818852b0c42148c2b544758cc6199433e85250a6a14f431084a108ea11b2295c51f0cc6199433e90310c42149c290800d09425a0409344fd8cc6199433e857f001a049c330862109fa14842918525094215acb408c4c89fb199433186610c420aac33e857f050611b400681270ec2185430f86070eae15ac2d086110e823134295893b128623a442f8239000a13f42cc84a103aa54da3a0c5590e811d5e01d90da8cc319f42bf846d0cca198c15587610c2a187c72395931ec631342b5851f007652922bfc6650cc60aac3b086090c0e182c0c289a70afe04940918621286a197e81e946b1f5915fe3318665055606143b08bdd0c122f442bf860717ae) (ReplayFast.packedGroup 6 0x52e3048607187e314c2e08c54801b16fc06c80552cf6196c0fd82030cfa3d2c006814103ba06bc303964107e63be206cc0550cb6590433e80550cb659ec068968111de03640a5817f2d9a19f402a80d12cf65a04477846d02963be40c1865b01b205fc2d0918f21d505fe23686090c0e59040bf8ef88297196cb3d968111de036423685a10ad25904304860702963bbc0bfc183175a2f2c2e08bcc82971824303859917965a4444440d988da168430486070c16442487785692c823bfc0c18bad179611a45db40d78ad2593a02ac67d109606ac0bf8055279e03643238039087622dc49288bb11f20344224814b279e1f54106405580aa05fc0d580d90c8e00e421d88b7124a035ca258003064a411c7458ff481af048425380d6841b57cc5d1414baca6515c23a40d7824a048c8254057824611aa02ac4c902fe06ac06c80d10c8e00e421d88bb11f222fc41a88b511d2200400185fd08a616fc72184a108aa16542c9800900ae01543af814b042e184c48680d708ea13e40c7881104fe3aca06bc5bf035603640688647007210ec45d88f902fe16543af8593117e20d400188b510021154004814b042e184c48688d928961d843aa805500ae113c7218427116e249406b86090bfa181c34386c50952083483b8eb51796167c251420d8e3a1824303828f041a32ec15595970f4a32f2250c4531c8605fc21381ab01b203443238039087622dc49280d7000615a423a945b0ec2160c83b828f167d114e0bf81ab01b203443238039087622dc49281410c121284253855d17822f142b4858308a5129e30486070e1a1472250c17f035603640688647007210ec45f883502821824090944b0296069c25093cf0aba2f045e1856922111286250832520a1128615581a70c0e1e8c342417f81ae109c03081ab01b203443238039087622dc49286090c0e05fc386851d00263c9c04682692ca511be030808882ff06ac06c80d10c8e00e421d88b7124a05fc2c3856908a711d4b29417f88a606ac06c80d10c1238ac3238039087622dc492817f116a2004001844f08aa015430486070b1e1a0c36284d10fe2184c48688d9095238a423495e288a706ac06c80d10c8e00e421d88b7124a22ec47c81410c12181c2df855d224e594c229859122ae3a02229c0d10ad211d2213c1ab01b2191c01c843b117e20d40a08609084e11bc2df84530aba245a229c6070e1a182428e8121085e50d40c18ed9064a05442298d5288df109c2378e4303063bfa237c42701a206ac06c8647007210ec45b8925116a23a4400860903063be42b481251c56087422480030bfa1f54af981830b0a1a0c77c8eab089e13ec36284d10fe21c0c382891b2b0d109e5d18609084d06ae30484a1035611bc77141ab8942182430384f3216e1c3428e81210026036432480370356129c06b8061030a4194147808c89e7128406c80d101ae18242b481ab09e60614832828f09ea31ea279c649024a00dc253c4f52ca9128633e884a88eb09fc80e4341865e08e2155c325066a40ca06bc0d10c1219f406b8fb706820aac766846f83062e8c213d5e517410d0630486070c1600342368f172b2616847df8fbb0ad2385c71484691c11035e06880030cfa191c01d80d7001a11b478b84271f7e3d8c2a883410c49109e21186090ad2148c5168a2f087622d440088e90b3a1154429804b0dfe1c1c7e38eb71f59035e01d864701a23ac421180030c1217f430580d9087622d445f88bb116e20044748835124223e4492846f1f8212842138fbf0ad213ec27c8e171c561154381876d01ae015c23a84a38296515c3af818f042e07c4408891d121a128c30944278c12181c21794351c86109a250c6090c0e04940918fbf1e7a3eb223ac0030c12182c79386830dc2514c70b8e2b09a2139c7de446f8c12181c2378e291c561704704446f8076034432380d9087622fc41a86090c0e15a47df842f286a3eb409196cf08a611ae192944a88a716140a18d568897000421d44279f5a3f6c7e343f383064602155c04101b2050430481fb0406181c1f98fc105563eec2d08f1703ba06bc6188c351866160c22543f381a218241d883411c4a38bc2a385691f7d0ec632d8553088d0aae0688eb1028218240fd82031f820ec47e3865b0556113478b81dd1f7e06bc2b48c3087631d6422942ab8b423eec30486072d02196c7e0844d1f7e15a4155439382461c049e08fda86831d647e3420d8f8e07ec030828f069a3ccc1c98633062210741a687dd041a11aa0d5c7dd041a0ce419a832f064a06ac7e390a321064174030828f069a3ccc319847483570c941978335230a3edc844906520720a3c38781aa86470ab4b0241ab8fb2083403081aa8557166471441ab869a097c18883b12779036606c81ab0a7614f486441ab8a4e036428f90310a7642da06cc6590a3e111428f80d10c12181c06c938303565b4428b41ab83563be429880db1e1906ae0a0912900a6000c324828503063c04a3488151002160422a41279192217206cc51f01b240c429b853d2241036629b8527221103460938c4d01a20c8c01686490cfa06ac33f812906720cc432f80d9055506ae0938c4d01a20c8c14286490006215c49293b4824f19f442581ab01a20c8c14283412d4e0aac2508621084e00b432480030c12181c305867d030602ccb2a865f066a))))) (q (q (q (ReplayFast.packedGroup 6 0x15d27ffc17906c64f447fac231085e1c64320494d871e55e4128894c9fdf00f40464fe58bae184a7f1c22f045a31327f0c5030ae93f7628193d09fb317541ea941312a53d6611183d31eb13f5e1be8b449fab0dec6ad47239c82389c3918d5c9f9716f40fe857c9f8f2474710858d1c713f062c78e409f7f11a49a347258e4a356a7decb9b09962e727ddc58f195d3ee623385bc9f6f224c1a54fb384fe09ac8aa4fb18fc657541ea87211e79391e7238bc105353eb613f826b24ed3eaea7394b49c87390c14d4fa98fea086c2ea94132ba917b62f694dc9f4f574c57c4fa19a16133c6884ee39dc6341c2678d0c9dc7134c26c8d048757050c7714347911e226c1a382c707553e6e0bc83629dc70f64771475f89b21d7a7cbc7ed0e42176442483d928b13e46038829a9f17094414c4c4f98c2162c6274f85925a1e427bfc86704753de65cf8e369ee30e5414c4f6d88921c127b5c27d22fd3d8613f8f609ecb07f41b14f6382d21a0a7b0c27d23113d662eb8f589ebb1fd47acd4131069251e49689469eaf1fc441f4f51853609441ca829e9aab583403b4d5380a6354c7d747af8f5e35527a5c58f1bb53cfe01691229e7b4e644554f39853609441ca4f378cce115a6bccd79046d3cb601685f500a64fea793c17906c13c8601d82388493092442a4f198032022278bc03b2c4d35e66bc88549e274ecc081423b8cce08ea787d1dd064e479243bc87710ae08da786c2151e0f0f5c4a94f0189ce046247fc8ff11553bfe01996e71df759a411b4ef9831e5604ad54eef806e08da774c2130bb221247718911121e03e441d87752b5d3b6619c8ed89dc71764424942103793b662a280d09da71f9c41f4ecd88c203ac1694ecb9d5a01b436e859c9d8f3a945f08e9b8b0a3a6a75dcb9b1ba20e247084eb983361cf2534ceb91d76299c1b68a689d770ddc1c18ab29d732b346ad836b14fd368e6d18d5b1a620ddc5b84da39b460e0c1b68b7a9b47368c1b58be09d6f017c2be4eb598ee3ace599814317d537be2c58dee9d63068c1e14ccb8b1e332a756c06d04c53aae0288c7a9afb039c6be4b9f8b1e38f248ec91d173d3a1e2c78a7c9d0338f471b858f1749398e3b595949cb3163c6ad4e519692163c67748c99aae163c5b2486d8022005c046424d90da0932433c86711925002723c4b31c8701b42304e1d81fe42fa6dbc1d7012135f604f82d29af321ac43e4c3f987e252a6b5c2050229359e4578143108a06f26a9d46700f53306114841e997b0d8c1cb4cbb895e202a63dc02f18f5329603190c498f701ec629d433129d313607182d2987f24cc3724c338e420df498c4c3183e607fc08a4bd1844a076a5e5c4af28352f0e49287590d192f060318460976f502c2bc415182a2002c05e4bad844a04525d0c2e70d0d2cf6116937e89eb00b427a48658e0e219259dd6232af92cde36b96169083180c4204b2f81d6563a31ec2e72a650c2e31e830a94a719148554409843e10223abc6470ead104e01a8412945f09f489e4863864e218a516c0331fc1269e2e195e8816700dc05948758d8e21d24cfc6471e71267626a956292cb085caff49638fe653ba4b0c21f29f120fe1e7883e8eab14e43aa45a18cd21682253c139094d034632780d0801b1714006467f8c9219fa4afc033046d0d0601b8340928700d4b1a493b8c8e52ba1c9c329072510a63328428924f00d48c845c78b8a171a48ec58f2bb10b3617782cc922f0374aa3490383225422404c64f101123c62a48d2a91131fec20f459582ea16522fac02d0be9220e13c8f2c889b196c22648738e925882429c3d12c0d213e1f2955690970854a974849842e549a210c42112c120d63fa890290231544b1c480d81ca5012404c03b08711f760f981ff02351f563ea87dd142a0f244e047dd87960f5c4d847d5940e28a41e889b28f9f191c4a747c795a236e42698db68edb09ecafa475f994a134c65547558c9610ea3a0c5a709051c163a895988e0719a433587de8dab089cb0046258bd61892341c745069519861f182ad10e1197e04f809b277918d6309959f09551896280860a8c4300740098111039e0332305c1990b71181e035845e8be707f40fa81dc8b5f00640b996248b431a9432886408b3f0a54047459d8ce211822ccc067041d165612b83608aff136426e8e0e88130b8c204942712bd15ae2b5832506724c222b5d243064e482228bc517261e0ce49064517864e0c9492444fd808a09c4136907a89eb09bcb2f807689e70114137826b1d9d129e10182010947550c18a44a18c1603941074475845a10ac33c877288db26744cf864088d7085410f821b14c51156529858514b1114e10c821d161d109e68f80d3161d0fce1e383c918150aae17d833a841b1ac405585ed090507ee920833926ed06ae1f5944282ff1b54320414b8f9a21a206dc7f512c9036605485af0905034601d954c80f3181cac1400d831e003202ac2170371003610b81ba80070154b3d800d0006036c8844003801a034406c8055000619f42b4865b0c1207ec10180db11de11b40ee814b00f2590477f8183164d052e23686092c823bfc0c18bac80f33d4401880b500f2590477f407980a6060c22a8e8700f1003606880d900aa18240fd82030c0e16fc006856911de07740a5817f1cb6172c748417f8c12181c2eb85c51cb1) (ReplayFast.packedGroup 6 0x2a2a379cd9d01921f1436a8e43010620e4368859d22ae3ef486690890f8a1b543798f709f7b020c368859d0d9a1b3c35d8fbca113412c3764fcb8f9a1f4c7e54d9d9c8620e46ce87c5201e020c368859d0d9a1b3c35d91571f7b1f4c85b90889b3b425441c8d9d174e1b443e286c3215650f40d583dd20621fb47de8b1f16ca2ea441f8b80a0632cac5bc8bb9175e45ec5ef8b830e8a18143f19030a15720e46ce8ba70da22e8c58f8b8717361fb47de8f5916c938be17d90229b3b390c41c86bb21561aec3e986d10d9e38ba609cc131a5e36848578d9c9eaf1f8c6fe4a03944e0dc45014e2f947228dc71c8e2f291520e641c87c51eae1b548ee8ba49eaf20e47ab8ba4a12b1f141b28cc116e53d5e41c9457212a1f148fc943d03560f748c08f56a12b42545d14f5797ba570c7ab545790722e9407288390f8a47e4a1e822903560f74160811b09923d5c8c0d45716c90c5e02c8316a2070f346d34ea583561b0241ccf790f8a20e466091030f8a20e46608ea490731f141b288390daa440c1b288390f8a1b5475248399c8601c43e28839220650f480781ab07ba0f142c78c3519fe38ec8648d571b1e36bc155c1430ed60aaa41ccd5b1d4a50f480783dd0356460461a8d9f1b963aa4108814302d20bec41c8852a30308746c98e411b6630e417d85d9230151a63d09006a8b3195c360545797462ea47cb8b1e9eaf356c5ee8b2d17c63d5c5c24cb5981633646c08d691a5e32d469d50af842242ba41cc839031147e688191f8a8a70acc0564eb9833e3ae2a20ce8122065102a28c35f051e0d8aa20d1f91d4a3de265ac21107f606343b587450c0a32d2881d1270b1e4772752d1f91d4a440c7a5543b8af2455aa1bca37132a50d62c78a30a3271f4c1af90cd05314646147919294bb08c409c873c93bf297451382e513bd44f60bc9156a1e71fbc2064ec7ab4a3aa274ac3212611391e97e832726a5390e35287db0f8a390ca1e8229058204646188d6b0de212848794e438fb61f343ec87d31c8e1b4436793d90de241448ab8e430af5391e87c87d322ae4004893891d1c8e0464a839051018215ec2bc829b00da141411680249c8f43e43e98e951ad615ec33884b31c8d3a563e980c70182139c14d84b3045a3a325e7cec71d2a2f3c5ed50318bc240c274ac58f0b0e3a5286cc58518ae0eac74e4e9ba27a3a6c86c8bcf23213a6e89e8ea51d3647e289ed13d21b246442c18b8f05ca2d4a86cc58f0b0e436289ecea523f2161489e542b8ce21192a13c2e51a41504ea0985bca8471c3c1894dab81ca130260fcc1f1a9236ac1e68c26a82716ec28485faa80b038403753fb80a64fce01693fca7e300b49fd8232a7df01a486653d58446085c10e8b1ca79f128427350c99c7238ec3908d569bd7141448e8ea5232243246f550efa1de30929e0c225019204529dac70522ad4ece338845c9ad707d46b553a981c205d403751f9a3f22f829bfc01b002e003c12b93af00dd4d76866829aa41b4c64908832925d947e65cb82e516b547765c382e5169546465ed8b9305ca2d5a8c7ce8d22ad462e2ca830a9d1b40047464c21878e0f4c1ea8c20a0a307d482851818286408a8bfcb93042230928acc57b22af579caf75153970e376c8a2c58f1bad450e48e95eea22b0e241be8b64a17b1c3c85e50f38dbe43cc88a513d9a320b946f95127a192375a86cd0d91a2d43268648e36a2471fbc3f98e3c99f7160c67d512187a641ec88dd5670379445e1df82b8a22b19cc14d510f9bb2375c26884d71bbd0c6618c8d5aa213340c1728e3ca2070b9468150f98ca24072877d0ef18bd43ce3ed87cd0fb21f14381901d0c521b7a877c2e517ed37260c7818d1b9143ae2f085cd1cc1439692d82c7251530ce1ea8c32836b08541e9907b2ace06d260fcc1f181a0f2469e4c1f87a60f1c60f50e187a60f545fe50cd8fb61f343ec87c52199437e3568480a1b703942734ea59d4a37ec1728d1ea1930b9467f5039a19240e286cce9505ca37c286bc7db0fb22a6604e809b041d1d7e3af8a9909962a5a86ac06708c1434617d9588a19b51dc13350c98cd219cc14e446d8b0611b2861c1f32add42fe2ae85650e1a1cd285ecff50ac142de1ca828f1a7205e47fa8362a16707fc1e14deb8b1e37aa857c143108d412e0fa904a9b17362cb0e50ab8b1e1b3c36887d30b1a57bc0bb8a331c4228c4281948aa15311242be50a582ca0d8a851d5fd0751211e3b485cd031e211a84dc58d1ca9333e1bb8cce99d713446754deb8b1a37aa84ac4d1173938be5e0891d2bca3f847174bcf8b062f3a847d41b0b79402e2f5900aa11b0d9414b508b845e08b411895b0a1131f4c2ca93e302f216747fa857ca1071e8c39d507f84fa454a83dc21507a6103283bc22d052d0d1e286871a855705a415582fb068e221a837c6330c721b7a835c5bd10160f0a423c1b9108e5182832c3d70ed61e2a82ec7352725415e1af835d02ea098a828c2050239412e102811aa08f0f3407a50418a0615e281ec1f3083940e6133829c987f1fac3908c3f0ec540d6116823106b940ce9e493d0a06358bc3b583d112a21e32816c6690d29408e42983d1031a569a80ec6690d25405e01693fb0be9403e1c78cc082ff1b640bf500582f2401469c500b8a0e182a802c71906c505de2bc857502ee1182800c42f0856)) (q (ReplayFast.packedGroup 6 0x2c1442294fd12b2068c3c6876b15a5109e3798cf30d7a06dc6ad8c6108a6050c3798cf30da206dc73495d318c2109c6ad8b0f21f202bc7548ec707b206f44218829020601c467e8d25871e0a7a67ec6f3036e109c0578cf30da239a4ae98b0f1d8e31846ad8ea907b206f44218829020601c472190f926b9062e67986bd03152fd60a1912083172fd40c58b8697eb062c67986d11a4a1bcc6fb90f91c863e1c2ce8ddf0b0e1c146ea418b99e634946fb82e30fde3f5c0c594ab16362d145ae8b4d115643842f087212731062e36686d1283602bc3e68bf50fde087c66a81431ace06d42df818b031e16ec67e4d67a1c2359c83d4df7815e2c1c6148b971a4e356c10981430bc20f640de8775115657546ed45cb8bc2172c2ee8e889a4b349435e8cf29bdb0a7c1a9829a9a4b1bcc0db80af1a49377e1ca90389a4b2b6ca438a7b15122afc5888af508d657540a185e12235345619a924299e706dc3798ced95d6337ea528f7905ce33fa5f0c39517c12b666768ad91bd92c0667a82e31a492b661718d149227244c56c4aa9a6621d64999491396020b94554422b8d4a1b020dbc1b719e61b4466f822b09b2134c2c78baa845743e43798b5319e61af4115838f19be08843e286d519e61b4436781b70fda43e405786f30b1e390caed82670c260a6c4898071105237da5a9cdcf053d08ae67986d119be34140db822b0196030c3688b52845706dc2c1858f0de608ac87c8cf30da2337c6828e0304421fb4057829f17c201c401e80cd1bee435c414817912265b4c7f28b269a0b13642698d0505c6377a701ccdf19e61b440db8e030196030c5a9c58f0b061af411086c30fa62d4c17180d313222e645c48b8b171e17547434b5384421b0c3e9898916ba2d345a78b530baa0354743ce8d089252ba701c1b70b06163c1b28cdf044233cc36887ed0d860e547018b1d17122d245c58b8f0bae034c7b686349c070b8c58d8b4d1eb22d126fbc2210206163c06a80d3169d37be908832525d9373e14c80611589348e2658a7095c31bcca6b4ab195622b82679ce870b1e06da66fc6f329ae06da66ec6bf0c812f8614f829900c243325ebccdd05de337a5c2cadf162e2be47d382230fea3f62589cadf162e20e411187f52c6222bc48a8fa70c2506de05786f3036e29fc5f08b5b172e1b446f28bbd001a1af45f1400d8f8a1b545968d5b0f9a1f9c1ec883f10922e14486890f07ba23643ba8419083a1b2c006838f03e6119ca8e8bd6836f356c37987cd0f8a06dc58986d51852348c26c86cd0da2506c5ac86bd1a4d1f663ed87d927de52a41334b59843a1f9c7d485d519e637a4309890d11b2245c6fb81990b7617ac6f74b13836e08746ad90f9015e1f145898b590da2379435e8dcf06ca106420f83dd03ea0a7c14c80611c0643326e7d0f9036e2d643688de5162608746ad80af0f8a1f4c6e7838f0b2a106420f83dd03ea380e8c993c927a243626f2c4d909a639326e7c6d12b22087487c80af0de6390c8668bb718ce1f9cad28f911c052ede10e8d5b0bfe1f343e287d302860eac6d28169208e373c86c83dd083a07cc0fa8bb7077d2d6658a81b69627356c0db86f31a461b440578b591625342e3fa8f58985337941718d0a96b31bcc35e8d2296272c1c10e8d271e260eaa583cc2905c62fea0dbcd5b0de61f140db86d515f2348c56f86d11f4e3ea458341b7815e1bcc0db86d11ab62a2c10e8fa707562c1e35e8b16836f1bcc58987f115162c1c6ad8143015e1f143e9858b16063e841f5841d03ea56f457c85d716b206dc41e818f16153e86545821d1ab62c5cade83aa960f356c0a180af0de61f346918ab715be1b3436887f5036a062c0c7858b16162c0c5838501211d3c4eae682e31f41380e78986129a4f349c1718e02a9bb2bbc57594d78b1e29baa5acf7327ed425684a8b869faf0e241718fd69e6f04f428d4ab7956e3cdc56f838314d93cde1bd837d14fd2ade6ad8ab70712299a66eccdd1b112acea5a837d06e62aca700cae515c533d670082e719e92b2e02c8f36958b00f40444aa3958a2a8c56554b594fe0dc45664cdd85ce3372a57c7e70c692a3654683d507ae2a0a546ca8d07a62b0aa55c2e3043e43cc58d83d716b9264e4bd897d2915262e4c982e3131551ce4bf82e512e9337e1718cde95470b945514d039a062a82669d67505de0b9c6694d0395820b9455b4b159c7a0b9c6814ab195620b9458a51f985c62e1a155c721055543e637790f896b30a9c58394a50b0629da586cb5916193a1e379949c96b33a1c1778b58961b47e458653859bae0b8c67f51dd972639461718b569bff347c1718dfa972f2e5c1718b5a9b3b348c6ff8e511b393a1e6fc82e31a39394617782e71ca137fe6ff8e87161937fe56a82e5154d348e8ee93851bfe0b8c6915385a70a51ca8eed1dd16252f865f08b5b05ce29fa76fd65f00f929f653e8edf14da0b945324b5985ce33ba53ecb9514fa0b8c5ac54a596ae2f6c1738a7aa93b29bc5d282e71695521ea4382e321c23362a43cabf07a62a22a2bc56b1ab547e655582e515b547769c28adea30315842b285010bed346685b8d1f0b0a346285bc58f0b0e345a857c1330ab542ae00a801f019942561c18d40a1130f3c60c4fbd83ea0d827b8ccff05c62baa721c00f2d35367668082e31bb120e65878b170bb2) (q (ReplayFast.packedGroup 6 0x161c73987c50fa616340d48e6f1b7a20f41ee8842831308643688c611cf2183c0c484cf1cd1183e6ad81430f9a1f143e9836506d6106420f8d9f07ba07cc0fa8dcb06be0be49e490230b7e17342dc8ea083131b4473c86050f8a356c1ec814304321f4c0c4838f0832107c1ee81f51b960d7c0c6876b208e0be49e483ad02d6408c4508e970b9a237c5428ea083131b4473c86051ab6050c10c87cd0f8a367c0b490471b960f7420e81f303ea0efc17c940b0c1e20dc0c480f90de24702307c6c30fa6223c46c9589095642a474b45cb8da23aa46318d811cf60e0c30285cb1b02050c1c187cd0f8a1f4c6d08169208e37341ee841d03e607d41df940b0b0e15e474c45cb9cf6181463187c51b02050c3e9838f0832107c1ee81f51b9a0d7c82393c902d64f4474c42ab801a11ac4ed86d10de61f345878b11157e2a241c1814307b20844423858716122c142e58ac905560f740d18871101653f22e5c21102861f143e6838f0832107c9f183dd03e60be49e4889101bb408c2df85b8801b11ac4ed86d10b960374307800d0c6a13642698baa8c6b1f9c11086d10fda2c8c58d80d50da22c8c36187d30b0616245938b252bb62c843098635121a112446c95dd122e2ca23f6cf971092244444985d90fce08843e287cd0d861f4c5b4946501aa18d45b0844907ba106420e8365071e07cc0fa8b5f077e0be4a0595890afa2db2006c9db0da21bcc6f28b2d16b62ef4a3f800c8c1f037411089db0da22f8c5ae860f01a61fb43688bbf0d861f4c2c1858917a62f24aed8bb50c6a184c224890d2bba236448b8bd881bb276c36886f314c629945338a7f150229cc39087ed01ba348c3e28a670f9a1b0c424883f2b2e24345358a7911b20f740d184a908320efc233838f2a51172e2c785ca8c1f13642698e4e8b97172c23589db0da2356cac8860f1bca20ec5fd86d118961f9c10e86c30fa616146278c572b4a31143098635121a112446c95dd122e316a41dc14307b217643f3821d0f8a1f4c41f88491dd2243c1b287750832107c2c2858b03720f740fa8dc51b8220f46e4460f8da256443e28d5b00421bcc3e995cb0c1e0d941b58419083e36941ee81f506be4f242c293d11d39183e633883b0b0a162c3078e9d1d1e39b405a8bb7071e55d42fb91b89077356c63386d11cfe08743618e6d016a175c5db86351eda43622e5c58f0b9520e69e48d388b97276c3798a8b155e2c5c41c86d115fa03743f3821d0d861f4c2c58b03054e2be47d388490c6a243422488d92bba245c585446b93b61b4437987cd08d6222c8ee86f313b61b443e6846b111637fc0de84271446375c1c1821903160b8ca4385cb2baa2fdc68688ad115e16340a1883b11be344c4238d1b0a022a1407e80ff2b5a06d2542c6c3095612a422484671f95222e3e686f313b61b4423586c311161fb454281b7151a2e2c58e8b6301aa134c390883f1092565c5bf890d172223640d184a908ce2aaa569c059049d2aae2c194fd171d2a367eb82e329562c6c5a788af09a624544244a858d861bcc4ed86d10f9a11ac2c7888ba7aa356c5cb8b071a4e56440a183d90fce17644458de92b9a18d4774844916e616143828df2911717643f383d902860dec5fa80fd1dd111ae55b8a8515b62c3c53d81bd16222afc544846b151a43cc39085870286163445688ab160a211c57f888b125a2c2419d850105f2419456981a320d52a1655b93d5150a29b45318a67150229ccb1888af122a348c4244aa38b1e2b7a542c58f1626356a511cdfd05c63482448c58f15a506a60a1816906ee0bec0c690471ec61edc0d4889085572c445698a8915560aac55f49dd9b16547a4edc6f313ba337c4ed86f30b1e52724eec6f315d62b844edc6f312fb2c54577482997ae2a8a413c3cd079e30aa2e3c3d3078e2a120dbcb5d05c62e62010c7c500421b540db86f30b8e2e4c7288a7a8b8f171c01081b70f8a1b549c245c7836e1f1401086d50de6040c2e38cf30b1a2bfc35d89931fba5ad2232c46512f5172e17190b68b8f1f1401086d521f22f82232ca2105c6276a229c97d13ba0b8c51144279a8e0b8c66c41bd8fde3d5a0c5c0d501a63432081cdff161d00860c587c500420e3c1608418804300840db8bdd0f8a062c67986d121f21bcc3e686c31c861af4866903107ba10740f983c1013e0a6c04ec03d0199008667986cd0da2506c3798e43031606dc87c80af0f9a1af4213802115122fdc6248c430432034c267845300e200f408180cd104e027446c891718b253f42c38c548043062c21386f321f233cc35e87c51ee64fdc36686d12836390c0db88290706050c6b38021071e106420f921f07ba07d48c994a10eb24882010c7c5007a033404e809f00421b44366941b0d7a20a40a187cd015e06f41088f7327ee390c85586cf0fa6433437882c10d7610741e0948b03ea161c23294fd0bee172c82085c68b9749048f191eb058e3b8a232c4650b9633f26b3c18b21f20a7c1c790f90de6390c9ae4d2587b2211a2e5c7cd0fa616fc2dd8d251fc2171e2e385cb1cc1349674885cd1d3133f66cd8dc31c5e3a62421c1f5083920a63e680af037a08447218cd91ad2358406984cf08a601c401e8103019a209c04e88d9122e35eca7e90f488a734949ae41bd84222afc5888af502861f8c39083d90bc2211c2c381bd1612) (ReplayFast.packedGroup 6 0x9b48aa498b931645ca4c9c281050a09bc931498f8ce6098a4c5c271229d26264c485450a5e4cda4c4d3250a624c7a4b4c7010e5924de967853d23e9247e021854b2961245e48f891722cd247e142826f24a924761419166922f0a14138914c92231bfc396490d921a45e41389150921b09bc142926a8cd319a4a0c48db9bf20b8467748d9998a0b9463844f580a213d2451cc6d19120b9464f489d992a327c2668c96907f20fc7064897945628c426b8a34912b328464e8583193522466e883851735221e443956a911b132c70d46838d063842445cca1193a163c5994887850a09bc93b48478e323cda2e5c5cb108d21266ec8dd109ae375a1b9ce3d06e63642421c8431cd1211e9ea917e9087426c5d74841ab8238f241fd38b1c6d20ee10d89a0906f24747e38ba288231fcc20847ed8c9e3c5a3a2c4d11c090d263a283488f8f1fcc37446e7926e1b9a379ca0313491b361c48373131d045e0fa8205022d1b2e29c87568d07163c5cd46358b1e2c7a307c60f0926122499d460fa692121c99f45cba7aa086c10a8b2a88d704f42b04465855a065c1f183c088a702bc16143f790924f4ca8f433b907a17da18bc19d28250aae3338316848f17dc2b241eb87aa0aac83d41bd8cae45d20dbc48f265105ae35684af08f9040e1fb874506da0bec3df88971146037634181eb0759008658082ef19e900363e2800d0daa276c36886cf0d9a1f3435e86bb067600840db8b97048e262c3f180dd13222d245c98b890c82088468285d50c26243446c89170d962e442338f770a0e14349d38b8c81bb1f1436a824701aa2e5c3f1898b0f9a1b0c171821f13122d5c7718b4d0c821754309890d11b212a4233846916aa3ddc283850d274e2d42010c33b13b61aec35e87c5001a1b5436886cf0d9a1bcc3e6816b01ba040c2298465144606f46f08cef1bce1904267842700421c842c38da91be20f3c3b5878b12b2237c48b86cb1bea119c2868f7682d70cec4ed86bd0f8a003436a86f301ba040c2298a23037a109c010816a81bb0cec4ed86bd01b90cee4ed86bb0d7a1f1400686d50da21b3c36686f30f9a0cec5388a8114da29ec4b48a6514fe29cc4b385d50fc6088c26586410c26243446c86cb122e119c53c8f77201614349d38a7486771f1400686d50de60cec5518ada8677276c35d86bd0f8a003436a86d10de61f3455b846b06762c4455f8af513263ec42c685c915fe402c584433b8de6276c36887c5001a1b5435e8ab70b1e11aa010c9db0d761bbc3e2800d0daa1b3c36680210f9a065c1f183bf031219041848be082d71c8417195d507aa3394455876b125a1e2a06ec58f04321f1400686d513b61b4437987cd0d86040c6f280dd02d65644614833b0fce175423395a10c2511ae0818b851ab50cee0818de501ba356c5ac8c28801b003435e89da8557178479e4247969e0b8c5c5418ba36e03e48b84189845e0b0a0b5cafd1a220b8c6f440dd9a4e2c5a006c9db0da2008437987cd0f8a11ac00680dd17ba2dbc53d8b2b17722f7c8bd8b570316084c1ec860507f606241ee8419083a07cc1df824706ca05aa123c0fd0d7645d48e2418996de2f7c59583d90f9a1f1436187d3170606343b5818916f20e3c20f957b03e607d44a8835f28c24f242df85b90d0906263b587e30e8a0bec48f889d10a505ae1fd860516de0f643f187cd0f8a1b0c20c841d071e07cc0fa8b790e8a05ac5e6818928160efc5c1818d0ed60bec12341898fa615e20b5cb7916de1f34361816b077e398c5c1416b96f21f3436182f9281656244208895031e237c5ea8fb909510376006846b13b61b4401082ab0316172c0c4816b06760e0c06e8c49099e310a19dcd69099e358206ec9db02d61aec15580fd08d600342e580210da2062c0c486f301ba133c6b081430e420f642c3833b07ba396c307838f237a45d49f1460f8f8e06a46ca433b8f8a1f4c20e8837238a07d439a90412da905ae0068c350042276c235800d05561b440c585cb031208643e286c30fa60cec1b2838306ee106420f8d6919b234bc1e283dd03ea18141fd816a8677276c235800d0556172c01086d10316062410c87c50d861f4c06e860f02861c841ec85870c6a0e3c20c841f07ba07d41af82f927920cec446888711be226c2558853089234e46e1463593b611ac00682ab0b960084368818b0312086406e860f0286161c1ec86050fa618d41ee87ed1826366c6c2904702ca15e4280858d1b311fb610c814307b2211c2c387cd0fa616340d487ed1b7e370c6e381fd0a0216e454285bf11b636e43ba94c88c6b276c235800d0556172c01086d10316062410c80dd0c1e050c390858707b21f143e687d3083a07cc0fa8635077e1fb46098d9b107a20de048873724611fb610c814307b2211c2c3858d035236fc6e1883d1b8d18d636187d305f2502c19d888d110e237c44784ab1ec611242be8d9a8c1f18143f187c50d861f4c66c83fb0c1e0e3c20c841f078a0f740fa816b9a760d7c0c6876b05f24f241d688a111be07c4255816b089234e46bb460f99b20fec30287cd0f8a1b0c6978169196a0f7420e81f3077e0be4a058f63112a237c0f884a9031e119c2de8d7a81bb08643e287cd1ad2050c1ec8587108e39cc73b860f1b2e0e3c20c841f27c60f740f982f9279203746de460f8432050c1ec88471cee)))) (q (q (ReplayFast.packedGroup 6 0x121c45c8caf196b10eca3a8c96995f18a43288f55223243c4b46910c992f180430186ff09ed22e63288c96886b18142ff84e1117210d264bc039006a18bc31685fd1d7a3d547cf810d020e4f0ca7f4c6181fa400a532d037285a3ed2471c0a100490a1e1438a651f4a180430188e3218e00e424a8493090e3d6c88f90f70d525a3488981250a5e13e440388bb2bed238e5328fa5156e3c2c47391130cb24f2c4718f5a91cf180c2ff81830a4e164c64188e911e9238e143848b092e43dc88f88b38d52151c3a08011088d0a1e45990c7050e2adc78542878c0a17fc63088e3210229947d2818111ce207481580ff050e01fa5d5c09b014221a2471cbab11c532060c1859291c7238c64091249757238c8928c971e16310c47348e394ca3e9464b8f0b005618142ff88e304d20a448158fc501fe0144270807b103a239a471cc971e1618142ff8bab118a238c630cc6109c12eae45990c70caa180c5d586991f8a19b4a0090e2992f22cc55b90c698e71814301968e98df23e42c948e185060d02459ca651f4a181430185ff0a7622cc45a88bf117622dc400885f11f223842c984e1030a060c07990811e1631bc2cf8ac5224a31cc7ad4c93812e11c2647c1af0bc9320e3008603024a13e2640c6050bfe137c371902a98e72f1c8154c5b82660092625c05308a1299653290c7177b19642214a658c0a180c3278bbd1e162994871805308a2200445a894f092a124c2438f5b223e43dc815804303aa028413e8c4a94cb2ef47858a6518c231aa532cbbd1e16316c7e2806d085608b401d864f092a124c2438f5b223e43dc02180a12d4600942d382c1057e04c488990a11fda299482d4c6b8c0a17fc6354c6f8c0a180c025806308a2438a5dec6050bfe40ac5de8f5b092a03f4635c809117213825ded02b0c9e18142ff8c6b10122ef445b88e109c20bb478b4c6b807e3afc2fe8493090e447c87b81d50d520284a0d80cd01ca04349e193f698cf138c631c8e310b12ef630285ff1779318607f902a98b740ac32780ff086d3166383830298af1fe420c45298a520342152c64f0549313e014807a989700b406680f327f931164658c4390be17d2614c7f10c25304e1118f5c97f7195c772944c95cb38045728e0d09a638125f7c6b52a012fa60558f9c97bb01b45ee4be5a712099a5f1c339064e481a5f0cb6500ea2ae25eec67908c12f663a6857a8e4b550c18847238e461c946a887211c492f5e32696468e4b1c7c3924bc990162f242404bd38e2a1c443ef4bcd8e921f7c38a857c97973f444058bc981ce4ef25dfc54729c10bce5e3827f10b221e41794bbd901222e426f487790ee0bca5dbc66f04c922e647188b8976b1c2c38487de97570a44a464b99a82e2e5e3c086b107812e460aa815724692e3e3288692962f1adc66e40818ae201ac231407f8102000403f4a8f951e31cc54e82e3191d2b669748533259d244e56c891296232c441418b16971b19d43ef4b8b8e061a4a5c4cb690d35251eb1689469527334c6814a8f95260bbc1728a8e952731ac1738a92970b1a7416c86dd27652e0eb118025246a018416c4b7f84d609ec93142db845a0b6a5bcc0150036022a5b6c21f1271251e6ee83c71b6920c64a3878a829300dc11c883102912da614b866f0d252d8631990d48a87150c96592e90a8a47f2588cb112569019e231806710d12d7e357847c82fb40cc9f14003800605f2205c7f329da102a40bc0f9102e01da0a9c0411cb905360a9800502992d76336869696b32f945f782e517d12d5632c86c0945710ac5154b51990a2fac1e48c88969f2fa464983d119052d361708cea91b73a7c75385cd18bd236646d88d8969315141514b2d9c76375c1eb8c3496534b348d5848f25b1104e3238412923f075448f4b278e9241021bbc3771ec51dde3a890048b5f1d242d74755805e1d5233fc02d0cfd17b63bb85ec964b1d447934b238cf23ab2590c6ad179521ce0b9887287cf0f9cadf44a58c021292120c12504812c7632890249637018c75b4b1784da495258ac6731d952c4e259859c8cd31bbc3344b1184e24932587c2eb05ca31ba515c6710c8122464488a2a961720bcb6a40b9817210e2583c499092646da4d2c75d0ec24baa236c0130032023222ac46d08aa2692236c46d1342161c527446d8b1e11b2581c49309124b1a49bc9370a7214ec9004b0197da321c1e48c8a95ff1ab423e4afd993e327426b8c94950b3eb45424af9802a006c0464ae180c6167256fc2a325912a965528c810a76148c9224393a5ce4ba4951839323f9228e4518adf1a020b746ec4adf85c20bac6734ac985ba342255bc6592c812aae33884b91781263e030898e954707f42dc4a8d891a473a0d2c0a90b660692545c64f007634d2544c49709324b222a1c543240214fc8fa45438a8615049674a85a5c209c49284a8185ba343a53cc6f1023129d61c38bdc93af038c08a48db91b60b741758d1c8dd31fc4a6286e8922f275c48b4a73823230c46b593ce91b323646464a718f8e1042535c67109661b7a49cc7c729b11d163a28e0e8f8f24e43e34a6781325b1a532c39f10c9298ea4c8fd093af09f47d949cf85c20bac4eb4987930e273c2c289d294572cd465783891915288e90992210a5a486a501c2812299276e092852f2895264e782950b1011262e4c9898b0506) (q (ReplayFast.packedGroup 6 0xfa40ef40dd911e226c06e477f964603bc5ee46db88061b6c3ef45fd844a03240f044e1a9161bea25cc66d08b9116e386854d0e6510be2a98cd28343068422d414b807a238a049c5ff0c0a024c70c411787d254fa049c0930cae045c3e188e1200213245e1814b0f8a17fc270842f1462190423c886901ca337a217c4c9022e1f0c4709001178613840a587c50f82024c2ff84b90a02324c21744b98fee1cca0f7d3e3108e4f420dcc229082d052e2ff814b0c0238c20a5c0930e1a045c3e087c30c0617fc0a5960b0b72182c0fe81b903de15e47418c550bba441c29385231f3223bc85d41ef822e1f04049870d029616e40fe87c30c0617fc2bc8e5a8373024c397870f0f86180c2ff8b271d32396c62a8d771b8617841ec904f21320bec1f88d9b082a0d7a0a5c11701261c3c31c85ff0b7e1e6c0a585530bd606e4aba8e0d01261e6c2ff8e3b01261c743d885ff28b21fec5b98dd7186a07ac6ab41b98f6e07bc0f486030bfe3a6472d8c551aee3a5c1ec946112b221140dd81b9092a0c9481b442f897e3204434414b822e024c3cd8736822f024c26488e102961c34384842f1786045c2bc442f8126052c38688e10bfa132465784b918cd052e0498657029510b661a8d5702862e8a0a5c4c911c22f0c21685fd0bfe32d40a5442d885e10b4215877e829705fc270814b0ef6190423c8869041633743ef4cf38ef6190423c85ba99df1c2c386860a99d7068c3c183be97eb0dec5fa4ce58cda5a2a66fce0d15d6136c71b4cdd8f9615bc6404cd99536136c6624cd38cb610fa26fc42d0cae137a657cbb50e1a1c24103857891a314342bc44e18c6618dc22c814a88b70674012428780222342049c6050bfe024c70c414b82fe12fc2628479040a2f643204093a2ae024c5e181298a0220da049c09322ad045e0fe8205029616f2049cbc30992319c04987d30f9a12e4b08857881271324633845908562f0c04985ff022e28c43bd411797861324657820510d211ec0b98c6708b610ac0948093050e334c88684e1192e201c45d811702520a1c2ff90c11462192c21d80270049334e2648c67195e15cc2fe82070fbe116404982870bfe1a4c3fb90c8822f17fc7068ba3087e110c9e596410c4a045c61a8aeb016a3c440c18ec2996b2684a1a8a58995f1324633845908562f0c04985ff0af21f2c3a48c8110d2324e23c8a310c8132060ff84bb0b79319e2bb8575040a1f4c2624c63aa2e1032630d56708192f0e30085ff1c612beeb20811889c3147c2704a65840a15f23bfcfcb097d1dee3bd877f0c81253e07284c4927b011c2234929ad7a114247ec64b1969238630185ff1c5522e680e86930cda1312401c0a90905190e0088afa8c5b19ac3a4864089c3443421f852d218111c629a90ba82530a1c3228093025211c427084472a1a110401380411e223b0c19c82850eb214f40c1880300fa0024b2b44e1850e024c28f862d0a8e138447a88e9192e4f2c7a4462d8c86024c31686a38886157a316c2870a3e138447e885f0126153c9e58f110c5a3b0a238c12908e2190e049964088e304a4049844302520a1c23886430a3e1a8c270851f11ea23f4474885f192e22e42a3862d1f3122e63168f948d47147c77e84e10a8e23d44a78ef68c87538409444718b7e125ca7084710abd137e354864088e3180430184de825304a4238828689c700d421a88cd087111c632284708133181430080990d4611da094c2870c863b8445c867f02520cdc19c9037210e3df409893f509c522e642b8925050a0a1c322875911721a32321c2870c863df4470885d11f6138429a8525217642d448f84e291c30a1c32288e120c60a0c198823491c3190c7be87590c8a39d47da866504e21a2449488fb09c214d429290bb216a247c63046438c8a14f401b833909c223d447e88f71002217c49e8c7311c208e47ed90a720c609a41388a648127196404944e18c0617fc83044df9c1214047054093850e024c26f865121821384271cf35200618142ff86e3178e03f463344e189c20b0484344e18ca24304321833709c2400c30285ff0dc609fc63184e289c30cdc32890c10c86136c801827f046a2f0c42b44df81260a1c2709087066e194432190c10c0a17fc80186e304fe137c631cc630469138632890c109c20b0479a44e18c0a17fc27088e498c33cd4472cbc72005138642e88e518c2138245cc6e32005024e14388b90125253e4748c969173190c238c03b0c0617fc29c875908e210ea316c3390cfd11c68a38590886b18143008c9281270a1c04986510c863c0c2389119092614fc21a80ff204d11c6321802f196a443431586030bfe11c43168f9f0a8a10ec45d88f9190111c630286010b4e43c4243894f116a2304238809701323d5415f8fe88127024c143462d8a9651f2125c54b0495024e45c8643007632d46578651101222d440088bf10be181430189451f3e024c025806308a24372049c643007632d4886803f101222d446080932232202445d890711f2180430185ff0a7216442f18721010e09a454540938c5e18b431586050c0200fc2a5813328fa00942d3809308e243c2657c493195d32d62968cb498d751d421d48b98c0a180c07988b90096018c6358493195e14b464b88eb10fe114432890dc917314e445c4caf892a121c65748b981e6190c21a84950926) (ReplayFast.packedGroup 6 0x2c045a88e9e9603321c6588bed19562c044ee4cf199e23de477c4fb389d23d627d3c69d2b16229a3bfc69b0efe222a7d0c48f26953e6eac5859d05b11dfe3bf8e80934f1f7c2d88f6c8eff10ac2398f9b045a1dfc33c869d275605e47ae85791f422f74a5f86ab011e018c046803f10da2c5420195b31f4e1d042618113134e3eb63ce87950fbd269e0bc85790806083c2d5833b2ba24f244d38fa99192356a19dc33b0bf53e9e21584731f3608b43bf86790d3a4eac0bc8f5d0af23e84031808d008200fc7d2c565106d3e8638686571d51269e28b8681174e38e47088db31c6a390410e83cf134d3e7690f93230a5e4cd27cdc473080656cc031958b0b3a0b640ff81f701c6531c01e80411df233c42758f7888e711cc0474f9185c22a9a7c2c4ad1fa13de654280fd092a2b8a7b6cbd30a353d8e64482e318d93d6678b86fa9eaf0f8ca534ecb9d96331273fcf5d06c12b7664f82e718d911ce591806301e63c5c0468fef004e01047ab82291eb21274072811b095a11cc445481f832e3e32239cef919e22b7404b848f0176207c4128e7f118222fc4a1861708e53d667ab81ab00c611b459195b3114e11842ce86270c623d643604f5d8cea1d44b454f579eae222a7acc7fb19820ff43fd955b07ba0e5c2518de89eaf3c5c591839b16fd3cf60cf94529e6f2fac7698c849e5b0f2cb0e4f2781ca139408d4f178cda5242789c0632bbd3c1e2d487849df309ac13f919c997317542e78cb89dd316c42b14ee58da22b82771c5d91e0e0f5c7c288aa9d972a6c1738c70999b1a9435387de93871744658496d939225b417189c296873334664858f16853b1e313903e9d7f193c8654ebd8ea23ffa75bc6572d053ab61f882c29d531b5c32086ab27793a869e88ff518b53a7e307934f267a12648e04e9d8f261e542b24e978d4a1aaca6a49dd8fce17644ee4b7bab16437c5bd4e918c52414a747cde9027a4f426a4c1f70f8a4ef25bdc80b05a92dc65bd8b7106e20dac6a44a7d865e14ec712458b94fa162c5864e898a3e17ec6c4c3e928b92e566bf84d915812dc65b88367172933861b58ce09a6334c49118539246134c629d853d26852fc6ac5880a96332fc42c78b18966b32ac7dd8b3496f734c45bd837b1b113a1e91c8535246d3a0e24a8035087130a60998c288e5b528c3964e7f99e2148c299853904d609fc93c927b11e249f273dc5fb0bee169c2b04e77abc217ea18bc3170bed39b601a8e6c9ceb155c6db4e6d81fa5b9a6f2c097017533c613f826b24e12b7613f826b24e92ab631c8de492ab255455682df05ba2b72556caad05d233c2659c4cf1965398e07280df0901398699884872655395e998849523752dfe13f8b7e9cab1c3426f4e518186190a727c6d3001938be3e187d30df5090629382409c4b193c83c4e0996464eaca5f93e328d538163d094589c071b44a154e01a5c614e49644dff81c60b626fbc0e50da213944344df389ae175c3744de98ea23e6a6f3d2a5064a48026f2c2b126f909de33282769bc7014413a96989b3315246cc4de18906372c7e74ddf8cc65b5a6eac6af0b5a120a6e6c4ad17b9372e5f494bf08fd31be63788c69b930294258847e9b8f18cc31586929b8b16b45af4dc1807e0184149808c9b7f34b425688d3001e0044b6584609b7b196c4694da5895a1182494c0530ad224a427c4da1a0be21726cfc49d1ea536663868d978b4e146a6cac327066e0ce49024d8b9b160c9419a93009b1748c4190920e86ef05a482683769b0b084c05a863c9ad31784a754d678792536a69ac37105ca29c260bc5cd1df120e641c93e298030a147964827980230844138c16817b025c0d98491017934be32886f70d81249e29f89269a4f169c4084d2387d6107268ec2fb25d9000e0018bb49a271824aa449038baa5392480d15711bb2c9c41b4771815e25922d2c62b0d81079e17784d51271064623487710322240c2d2890103ce237425443a9831a0ea208bc227022d34462b287410ac1316e0bc875127c60d8c5ddc251073528b637f81252ced21360928a2d066a18644264bb1807e316a4d3c4d7134d2ebe5d88bdb175e13345dc4bb197622eea687c39b06c1169630995690b490eb63d983ac9a1b1fec20c4bb387d6315a16bc06105ad288e3fd8cc08dcf1374373943e81bb0f3c06e4a0384da09bc8ae499b940649324c4c989144526664cd899900492d9e5b38fd517652d9e1be838916cd31660958c589a13192411a4ce98fa6263c1b04c8b8d52120a1b7c2dd06dd2c3e3e5857c836f06dc8d991b7090e46d20dbc1b7263a122c98d41b7892a06da564cac9191633a41708de295932c3c5648cac9a0b18dc317869297c72f8c98183252471340e3278649264533f63368b8e99eb19443608cdf8c6218a434a4cdd8c6e18bc34a4cb58c7618bc3604c938c6218a434942db845e0b6a640c6552909319e2568ca4987b199434347298c9a0cc43948236985300fc0af44a78436087c53d43b98772129a1b7c36f047e4932488cc3d1cae176472a47ff812a1ffa126c2c7049914ae326852b1221254626b8c2891c7238c907852d2415238e2a2852f2615223e32c967c849b025444786170c2a0934154488f846e092442a861d10d60aa2423c649050a17d4a9d8f228493092411b40dd86da0bec3b587e30e4203744a8878a8f37))) (q (ReplayFast.packedGroup 6 0x20ac49682cf06ee062405783f90192103c4bd80d3043e0404137924e881f033c011801b003e005411185d512ee034c080807513310fe64dd85d5136d0dde1bb89d287eb033c16282dd12da062406489aa8723103ca69883a859f1fa402a83690f1e033c117876b138e283c4d882dd299e0b0c0f6c0c9141613644b9405586d20d1406781a70faa28ec02a81ed031a281c4e38a0f07220b742ec88a9284a0fd43da82cf047e06444f943f58892033a02ac34506d2069c3ea8a3b00aa228445789590722281c510876b10a61f9c2ec878d064e27921c8c0cf0fd2085442582dd0312271c4e980af2bf10156422834506d2069c3ea8a3b045e0154510845312c90156422823107ea212c455892d0722283c2ec805502821e446ca89e2872321141c883f5819e0b740c4877113a50e461c885d90bc228fa1c8c84b115624b43f48f2c86d30da44ea83f5140a08c411783bb032e2704067823f068a28a416e822d249e0f4c4f84369846208bc1dd8197068a0da41c889b307aa26b21c8c0cf068a08c411783bb032e0da41c883f507f208fc0d183d7143e173416181a3143e033c11696a30bee49cc92982df05c225d45128df7143211a450d43f993ea0f5c4d7439193920f5c4d54369868a033c1c88369047e11521c8c231045e0eec0cb83bd0eca0fd40d180cf13ea27f44e289af05ba08542e6951886d308b41fa834508aa0fe41b4839124b51156118822f0776065c0d189c913a226ac3f48215182d0fe6118822f0776065c4d6822d045e08c41dd819703460fe42fb926888930b7410a951887f3068c2f085cd14790d161d6834487eb08c4116822f077a0eec3e58f64868b0d1465a435d846208b41c7835d06b61f0c0fa841a874f089caa943778baa27321a2c7fb0daa2a3a067c9d9045a08bc62680ce85b726142c789be83cf26a42c78a60832308c41168de9020718fc317863b0c6e115206ac22d122d033e06789d9208e287427640cf93b2040c0678fe312f20ddc2698a1d12fd033e08189d9019e3f8c4b3858f1301033e4ec8103019e285cb11822f045a0b4c0fb87c5083a035472c898c81ab1f1431f8231004618bc00a86d507d6056439a856a819f040c11085ff13b2411c116822f05b603540c881e72c460b4c3e986c3019e422c1a289fa8323276408182db01aa0bbc0b7c231045e4a841cf928281ab1fd48238377143a03541e283cb0792297c4de81892c463b7452086c30bda064452a40d581aa0884116822f2c460b4c3e986c30f9a07fc102908b140205bc1b889a282df1fd41fa8835182622bc2df88df095612a422484670af616ec5288a550e8e05bc25242db93b2040c16d8231045a08bcb1193e705a61f348598a1086ef411c116822f27ce292216dc221208e08c417782db299e079c50681a3148a17142e189b907ce292a16dd047078a0b6c5068189015e2672081c9d9208e291c50e8a570d8a1814118822d045e3f8cb1182d312f625e43e987c50f9a033c0ff81f721160f0c4ff8a0f07f20d14510841d078a268452c89ed04321fac08182fb250e0e9c1bb434587f208c4116822f05de1fcc10f92a1250649441d18343874a0d0c1a2940e943b08b411793e6932326442c28a1c92f32764823905312f225ea829c9d9208e137426a8a4692f313444bc42db846208bc1dd83bd03fe1f3416d504f93ca27c41e589e2a09b087c0f3504781de1b7416d5041830602ca60bc22f058602bc60b503f89ae304a81ed355064e4bfa81cc63f0c5e1cd27bcc5cd1ef140c6118822f07c63be2812c4d70bae533a811c0c90311407611783ad21560b0a643c22d249d0eb60d5955b19690d2e1d6834a98a30eec0f98c870779068e0d18c509cd739ac2918527242539ae90d853b263d39a636e90de9c9b39a472684d11cd5402e337829328f140160ea80a129ed400637886f917693ffe71d90eb186915b633286490ad93fa6020808a96073fa458192d7090e4b2a7f4d2d525be12349644fe5a7364b0a5ebc32717ad3f7629c852526cd3f6e29a85330a424da27ecc217042a084c56d4c51846208bc3c183c2951f42ac0c4495592aa2a3a604cc0907aa0f4c6284c099ae60f5c604484d835a21327ebc6510d813f56110863d89ba18f27e7c5cf01b5266e501899a9f771bfc2968bd698a700bc6294fb9a8ba06e40664fb78ff233024ebc2250192275a7d9d1e7064e47b2691c37f0716356a1e8c3d12925227e7db889e94671fe469141e78d8a079a4cbca33132d28e607284c6946728cc2c78a389f37123c9a64d8589b63612374c6c705ca1ba27bcc7690fd21e327aec2811c49080e10187de9e43193c7904ef9832e0eea27fc6030c0213fa610c64f2c51209e4138c209d3f15843d2855c9bc34fb421d4c5398a601f2569c66715a52c465bf8b109b17075c2b0477f87be1dfa69fcd951b1533c611383ed28dd321e3e0841c93bb0f444ee4b018ff20f8481e9470832317040c848d181de4eea3bfd39d293d1ba626b86e888e74eacac5442b88e63e9c3bf8ee52c46018c2158b0117ba19e49d58f5d02f221b45f7808f11a237da413c3d7104d30864138c211a7d23464688de097db4ccc195935296031dfc2398ee51f4e562ca4b8ca500c611847cd81f7040a3ecc0458041007e00f433a80e703fe1fdc3fd93e7055a0a84a4b86f9057a2dec0ed833b19e2) (q (ReplayFast.packedGroup 6 0x6a2165c63321790b2610d8bf483771d2c8c5416f850a405a082c211075504063a5830a81a719cc3ec4055820a06ec0698055288a0404067816f05c60b9c512416fa8e6033a080c22f058605bc067822d2502493c165810112fe25d44bb82c91272135c4bd42c9844625ea080c1010442087c5104101845a05bc927822f25020b3c7fe80af02020b243f887f314410b2651287f514ad040606782c9068a0e9416583a302de0fec1a1835d144a28040808a5686bb033c31e882d09b628fa1a2c231045e0154a4780d3141606ec4b9816f019e1af450894450d8e0b9c26d8b6d140d05be0b781bba046034a0d1c0e510d1062626c8fce82df04140698055288a05bc06782c503120f1c4f6896f13de2a4c11184dd0d8e1f1c208819113c20dc44c6418982de08c41178055291e033c4b98a1113c6283c171821f0d8e13743e3841106fa284a0b7c0cf12ea28940c480af144203563f88fd481a740740698231045e0154a4780d51366068c50340d581a608c41178055291e03544d883c713590356118822f00aa523c06983c907a6278a069c05501aa05bc06989af203a1af44fa80cf14020b9481289f881a705bc118822f00aa523c06989b10376407450341bb846208bc02a948f019e041450882e5204a282a069c231045a0d7492b80d3074605bc1b4836700aa1af4547818901e60eb4057837713660d1451281bb284225421bbca19075a25da1b4c231045a0d7492b82fb190e033c172810513dd0d76069816f06ce0b3c06782c9059617fc02a83fb07460bec1a186bd06b90d9e1118221042e26cc1d6896a86bb1fc44f7416f81aa034c118822f00aa523c06783fb045a283c4dd89ff031a0b3c54783ad020a288452b8963042a1fcc36382e50126493c164834281ab034c118822f00aa523c06780d502de288450789bb020a295c36382e50fe6359c4588231045a37a45278603045e0154a478a0f019e0fec52c87430f7e0e94167416f81aa08c41168de900aa1af44c880d5046208b46f4816f06ce0d74b6a4367819e0b144ef82e50b0629421aec231045a37a48128bce82df088c06789bd136e1b1c172816e868b26cc2eb8a1882df135c49c41058d7a015206ac231045a37a402a801b002a0d741d686bd010e337406a8986820317fc06783fb046208b43fa94d3115e22a40f881011235034e02a80d328862a3a069c16f00aa033c16286bd01a626cc4e48a21144a286410b89cf0d8e37ca069c055045e1af40c480af02de034c067822d068a041411183c9137a26dc1fa89ab0d8e135c925826d14e10d160b780d3019e0b1411789bb11b20f24940416f81a60154067822f02de28844dd83c925021af41728a5682df034c5478055031202bc35e816f1366289450c818d042e175c4a8890f0eea06ec0d1c3cd13c905be05780cf045a088c08283c9137a26dc36382e509ae05bc538810f2119041602a80cf0c5e08bc00a928105ca26f4520957f0bae295494b87a10bd24a6452684470a724a3a069c231045e0154a4789b1141e08c41178055291e281c10b8231045e0154a4780cf0d7a282c50885d70dd102061e383671a39015608280550102034c116829703460d141de89f0868b18fc118862f20b9068e0c4801b002a0324044408180aa04140698767031208b4a5d8269068a08c400d8637059e068c18d8081249e4ae419f8f0510aa218456992bb08c637a41b44081859e015408280d303460c6c3b38189045a52ec13483450c7e08c4011808124ca3c1442a811f06d20cf46f48c5924ce51b428f8e2486d31b343794081863609a40678231045a18dc117833f058e4a3c782885510c2047c5698c5925224a54040835b13c1068e067822d045e439495340d38046005406989f1034627041e981591352050c1e541a393e206240679031019228544c183c705c60da41bb40d3868a068c81880d307aa413a069c1890346032481881a70fd20d9405780d306d20fe43b5878b12b622c41c8895287f306240649031019e25cc1718377a0724b0a1b4c327059d034e06789e312de27a406982e3167213644f641a38fd20d940c480af077a0da410a8c1706ee27ac0d189e31ad227a21bbc2cf064e3c34455892d0fd207ac1bb878a8797033c116822f23e647a416391e086d30ef44d680cf0c7e18bc116822f0e6a0da44df43bd87aa0f5c4d64391843e086c4b380c913090dde118822f0eca1dac1de8a0a820b04141a289e51452033c31f862f045a08bc513873506d31c84961926d058e4a62167c0cf046208b41179285253e0b1c92b41ed81264242082c189068a28a40828975019226cc1ec89e4820b0d1451481ed020a281a0f6c0f3031240c48554105879e2792080c73f2149015602a8369068a040416783f5020a296c1e58a0e820b0b3c08281ed0baa28541e389f083db290c1e58a0a820b0b3c1a287d5045e408c16187f50446033c0578105079607b4a958972820b033c4c18a4301a60412167c3450faa08bc4e48a2914421f9c1c882c3019e032416782df12e9040602a8345019e04044e48a29136628841c8837705be062406489748723175450c4377868a28a43f3822f05860b3e06780af019228644ba80d30442041626c81050c25040602a81011382296c0c480af0fea033c0648a43130613644b04101868a01541fa80cf045a1fa41c888af1156) (ReplayFast.packedGroup 6 0x7141074a41880e322251fcbbb072905ee0bd820e947b215c49287590d1515162a283391c4928ee98c8339242128b63078a2c93eb04c44fe48b78eaa1d644fa88b6861b0c3425549ff93fe4d4a516d34f091a4d1a514c799136d289e14794e6944b535c5774a2193fa2c0250fc229023528761a696aa943742546ed4a19935a099a50bc1310049116e32d845a942b356c6678b4487430e84b0d4031835e00c442e4a13834216e2508c1f90416046a0a8ca230d3500c60188833104605423a1c0a70e85283e19c8de69417283430b8a0a941b03f40198efb1409282e07e80971f022812504c5bb0aed281e09a820e940b00cc6f24a03a55e09ac9304a01954e2b5416e8a9493ff0ce491449fd93660c4a4fdc335066e48024fcc9f9065e0c6c90449f9a4320c9497949f79ab2353c2688d5693eb249434549f38ae655b24f8c6512cf927be2a68cd293db468c964848b258d27ae749865915f505c60b8813e856f18b4746419f856e067ca9149e98ca22d724f3c5330b25279637c904a80d301a4032820e827b04f438c8eae80af193c02b49e3837e083a4f0c5572cc9277e2bc817302bd276601f89a287c31de41f087a893ab029c10749d186722d224e7c48108fe1abc2dc49cd841e1e444d149cb8aa23ada304c7d30cea068c23045998c121662416c6091059246e304891a82cf18240b349c98c124002392c6090e49271e3048ccc934f18244d349c58c123db24e0c6091f591b6e30486da937f18245e644a38c12128a4dec609171526ee3048a98937318245e949b78c122ed24dac60917c91c0e304870293671824aa141378c1204da379c6090de526c63049544935f1824a1849ad8c1251da320c6090c8126ae30493d893531824a0649a38c124f124d0c60927851f7e30487de841f1824107491d86ca0a043b6891c933b08541e48c612929266630481bf2789265e304859908c1171662e85c48e2318cc388836328a2539a4cac03d1cb92646030829329c51a56319869487bf1bfc1ef45818b1216046bb45839ade160c6b646958c561a524c6c02d04de394a194c64b0651261e1378236930b00b4afb94331301154e2a9963e8c1318248ab49838a463afa4c0c02d00a209bc03e41618262075c0b0497f94f629dc2c18a7e8aab003cac241618aaa0582194c3291fcd09ce1398e1c86ff25fc1bf837986f22e1a4bfcb3306f632224bdc03f02b125e61a6839692d31934193896892ef32c42e18ca88b8b171462385c3188117162e285d91cc925ce6648721198d129602984a492df175406d496b8b5a3ba2270c6bb09c21a3c3ba496580224ffa4adc37d03d71c840f5472d8baa304a31fcb230e0918be70b8585173912962b48183024a164c47a880111d25b021f6c333030228b21efc64f007614b43964235846a05cc2bb41918ca645d200dc9e7045a006c3178b79122e272a00dc19113ee006c1ca8a37132a18fc0118015094a0f7c0ac895b13690f7e02a83df07da282406e8a3a92b701544b281a907ba2822252c01b0c7e033c1188023045e00544ad896f02b225ac0a18fb3058e12924b7c05507be0fb44bb401b803600544b749718672480a4adc055071e25c44ad83eb1305256e31f82310046005406e872112e61dfc4ad4977930603744b94975a56e0c9c94e496f811241da4b6c5cd0b4518fe02a863f2899259e280857692cb08c40a18961a4020c9c8f7495b82b2379a49cc3311ab5249e32b90828b3301ac2cc49238e5e141c2ad491b8de60772487c0ed004923fe26b8d0a91bf032c06185ba8b47063c2d188ff1e1922c659184c317b9059e35486590cda234c007801108c6120c316877b02cd08d62ba87050e920c4a0a7c64d06620a0c5299643046900060008009029d18be31b862f0d3101be31b866f0cda01bc01243b5876a0fc2433c12f037e0562429c32b0469212e1f781e29077011c099854f02bd20764338ad28d2f19bc14986968d1b00bcb2c80531196200440e892300fa1634b29468b8d1a1854345483580563b02416c671171920ae4cb8ea8904f265cac647f1932e2ab23f3c9971761052e4cb814a8fb3265c58b47d5932e33ca3bdc9970ef518b64cb862c8343265c0d044e1932e13823e3c99717051efe4cb8b908f23265caaa478d932e54123bac99717dd0c1e4cb83068ee7265c75c4771932e55623a3c99726fd1d0e4cb8a5c82ff265c0bf45a1932e168239fc99716751cf64cb96088e03265c59b46d7932e1b5a379c9972ae11ba64cb94fe8d9b265ca4d46c5932e522a361c997270d19ce4cb937c8c83265c59e463d932e50a231dc9970ee517b64cb93ae8b77265c9d844e3932e1cf2012c997004912ae4cb8640869722b4454889311360d2a254cd751ab5129e3808bd6894b08c41168f0e88131b1c20444698f9a1bea101c20104050b2e31582ca88cf0f5c7bc44558a6a3f72229c405104d11261f29530882312547364003808a000a207c26b14050fee24784e287f3182465742a580760a920ddc63f0375040631f810087eb00cc49f43cb8c96249a111c223094d0ef60498f8e875b024c80a43ab812642c21d2c0931de50e8e04991008723024c87f4377812641121b8c09320e50da60498fde86cf024c7a2435d812643a21a2c09321f50d0e04991048617024c86742cf932e0b14067923483d71fa40f541a9879a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32220cbc197298658cc60e42ab98ee2fac64e8d0b1911065e0f38a2301e6065c06482ab07e20dd448e8911262e45b43248c0126264eac21b925a8557065c06481e714461b8407982c1057e5344b198b1112220dd4945925b254e0aac2159312832f065c736c1e71c832474445419783ce288c0cb83f10586079c51183f10d761ad4436846d05720c3ca4b94790c661cd49c98fa8832f079c4458b112c663874a3c8e5d29a253a43198677007e0af437c819717a10dbe1b78dd09b5b0e1c8ab4d95811a018c6ca4da9a55e34ee9548495233d30965839320983b079c588888a87e730741f98d47079a36a21f9c3f307a634ea60ecc2507e630726c6cd4d1c2236b470980dd1b1930466088c049a43066c3744bd5a1860f02596cdd7165a2f52608cc111871318e10d8bdf87aa26725eace3b1a3a26763f48c6283cf39040f347ef986a38e46eb8daf0fde26724a9c1170729079e0f38d20814f1dcc05346858fd24f844a941e783ce0e541ee8a7a8b472f7c5958bd50d0a168a3f1c7e30e421d8a53dca7b1c75079e0f38e4183560e52186c2b5061a0efa536ca6d181235125d8c08507fe3cf45d84a37a2ae16ec8ab8837164e1dd43478eab146e2f626f3d6ab053535be2dd857883cf079c6904a3797ba0a6a0f3c2c1072e079c14a874f8dee04620f3c1e7023235ac4f983970d6a1aec53c82bd0df2534414d822d2d560e1caf342db9e962e1a0f3c39701060a3c35a8ab70e9e0e541f48d6f146e079c7d48f9705b51d3e1cb839504520fa43fd83fd057a2adc042808322ae20dc3a7810b0de2268c5c68d1e8e9f08a479387fb07fa38bc234904b0e9e15ea6b7c2291e4e1fec1fe9497099238bc234904b2a36287c3a7800d1cc615ec6f34d1f9cda02142b285611cf639dc5284c11983230ec06e8c10988f30e47208ed31b65029e05382b88ba7575c2e94b4f876e0b0a5a3cc051a820f5c6ae491188a62d3a2e9c9110ba2174c6234a999df644b45a346cd84a2525a35cc6b90fee1b3431d8d1285570b1c1554a0f8226042c1074a038fee08f4022822d1a3d266e54c87de88ff0504507440f9336103c13e827b229d09b6135925c815302a423f40c5940609ec13640bf817e03140124b9d8766128a0cbc1990402080c0cb8b9c935b2c8c73f49a7808a26b24b5c7df134e26e44b58d6e8c7f18fc6f44f0d8fd21e2ca8a95d49df74d8489691ca9de7328c64e85d917d53ba602a81e103c600fc3c84ec1880217b4012820f02720d8a75cc1a110053ac624391d29d5711644064ea9892e122424991c69cdb15942b081c70b5617da0bdc9af02f5247648e95f49ccb245c59193b48e6726dc3994e538932125487e4387937e2f6425543799a460de41c38d5a9b171d3433d4c1782e6305a5b1c5f71b1617c21c3c38b070e2d8a583cb07265e12548dc4e1d8da6263a1ccc39916210dbe67b8c9506de3632136d25104da4aba6f9c3ff041d379e67096d49aab00b46aa4de5934204dc2b04d9590da463a6b9ce5d1ae50fb601583ec9b27193c1378eaa9ae721b42f68d0e9adf1abc3c24d6d880212ac3a589b320ad29d653a8b929acf455c6a9d3b517ba37a268fc2591a3d34968f9833925853486aad83949a3f1acc35c863b167534762e28ffe8c6b18d461c4d07980a175c6ab4cf39d8a2942670c9ed092a121c8d24bad8e7a2eb2667c58f1b2533361af8caf0f861f4c9d64c07821a301a658c177040a21a2657c74b06bd321e9ef829698c308149e382d8976b2ed46bf4c5d8e960d8a620d3b507292856113888886db28541b6838319c10db61b68b5a97df2fbc14b410382061d2a60bc5050aed2d5e5ab90b71a3d1a0e3418e0c980f041c4d084e294e708a41fe8a7295f72bec1e14bf792fe491a5fac0a1098d2fbe33789b497cb26dc4dc856097b71f9c1218136955b19b45ec49a987fe1f7c4d48aac97af1f5c103857a97a71df41e14bcda63a1d6c9b24bbb8fae081c8ac4b47890e47421b6c36d168d2ed65ed814318bd2ec63b985bb041d1e0e3c18eb0973b271c3c24b918cae272439d4b8d936e56d25c5c1431a492e0e6a387211bf52de66ee8d410e42376a53dcdaf1b1e29ec6ab49f383f2082c08a44698f8211a225dc9f30976083a46dc5c511b52dde2e28bf71a0e17846904b6d9c7e36c46c880dd1c792dae11281dc969326b44da4b45822204241074b3d8c92052259dc74b0fbd291e00b8a46819f0b1406784030fbe0b643a5867704c92ce66888836966f26b41324b178fbe26b43a58264846b502c11a4afb8d4e2ab63be84aa954f156c8a14a47801e291a53fce3b14fe390254ccd130e9a12aa547c5d9180d29fe2c78ba88ac7158c8a14a7b81ba38e253bcb8101ba2dda536cd451ae635bc3968d5e94c308745364a5f880620b4a1743478ef60d1a4bfc53b0a7a14dc9b5474f905a11823a5c74f0e9612aa153c2a712fd281e35787de8e871d0c5034a5d9ab62dac2c78d6e94b71aac2554a598006513252bc7970f3e1f7a52ac18116c927ce03589f294a707e4105811c94a3138c39e80ac9497292c3b0875d26ad293e01786471aa5293620b841903ee54e2525d3190eb24c5a516c7c1077d18f60e7863c86b308f402289b306b2271c255460f8c1e28b499e4a49847a011410785ed1369291e00c87c6932b0a4c4ca4a4583fe07dc0ef4a43839e) (ReplayFast.packedGroup 6 0x205e13e88168207132408147118e321c42413c5e912451fc6b1188268e0318a43f8467397061c020cfcb830ce5039e073819e87c31fe41f04b839fc6006a5afc5a70a8e18a4241801d0c56146a4d3c23d134d2d36a1b918e967f1aa46884aa78d8e34d240bc02d102d2a661758b4c94eb033c7804217842e3b8a426c03710990c1e118830694471d7c655467b8d76033c00d87750d8a19ea500c4cf09b2574c5dc85871ce50dfe1bf92ae93db33844f692d5091e469a4f2ce57264526fe9f1825d1fe926b619a8337244126ae95392a91e3a47c2179c40705e525fe012830d83360c32348c5330d2120364bf8e868d2314e45fb463f819e023a272d2cf067247d2229ca0105be0ba4673426d9a9a384c7088c2d1736382c0cbc2111715040622984e4819f065c067810104da0afca68863f22ad0e2e1c5838889cb58b46ee40cf832e033c0808b8302310d6e657822d06b50ee695f827f26a1033e0808197170609b40678101032e412c717835f06c638741dbd51b0735096e081936d23aa123c9b041039d522a62067c0cf023213940cb81011acd033e06784e5194a4ed40cb40cf819e1bd413681970daa53a41cd8b5e819f1aec35a904b0202065c06789911bd2040c1b140cf8dea09b43778f590d761ad435e904b10de065c200825b2c46525c071825d019e12ac38587150ef626fc2fb8aa6869f09f48b842cb802e098a080c1010582556c15f94d1032e030411880c70bda1aec35a874b04da10041cd8361069e0b2c37c86f1168a0ee43ef434f8dde1bd43378d6c8597065c2008101018208c406385ed0d761ad43a5826d0582556c1cd836105960afca688b2317aa247441c8894859708c4086810700c21a44107410184da0b2c793880d09ca046478980630452412c6fb86bb032e08c435a874b0d7a0e6c0de8361164619e4a5f82af0eea040401f8b388597065c1a782cb0d7608c435a874b08021bbc37a86f71366412c3ba866f06c10b2e165834f0d76065c11886b50e9609b420089ad0df21bc43ef83b71ad626aa1dbc46d05860edc25149ad8d76065c11886b50e960d3c82589ab984a0d82165c34f05962474136888a871729d41c2838b1bf50e266468cc707122cfa366cebf2639144e13f933086ff4ab4245919e859709b44368fd1069e288c35d819704621ad43a58d73007e2adc15e94d10d7a100416583f106120ecc36287df13ca26b49da437986f20dfc63b42cb88da0f8c9e483150c661c5c16594e71eee17c42f98360869f065c1a6834f0d7608c435a874b04da100428986ef0dea1bdc4d5811908da2e74aad8d0e8a2709b4289955b0735144e0cb86bb04621ad43a5826d069a0d3c68783dd0ff6144c2dcc9171115144e1368197080211b42518ae1276909b60cb86cd04da2ec402a8d1f09ca37dc67986bb018e03042f686b52d461d2c1b1945104b2095c86187750ef61ba428985b902e244dc38d4cf380aa33ca68fc19704da2ec402a86cd1ace33ce35d86b50e960304063838f08024e7c679829b0d1e1bbc37a89b30ee933ce086810701063b025d8c2c104db065c3668bb1051e09b46f4915684db09b402a8bb1032e0b0c0428083060e4f24666d3d122ad09b65d88ab7010a1b3414a86bd032e0af413684e52a1e333470f8231037a347c41b426d832e09b46b34ccda09638bca28426d8d7a0af45d880850d9a0a3c0cb838f046209b48ab88371d1e55d46794bb1832e1b341c781190dee29e408c8197170713946b34b079f1a037c9e04a79a73e0a6a3c6cb831bf91b360cb86b50d761b3406380c1058206ec02a87750e9609643c646cd832e29e404286cd16be1d9c5d882590eea06ec06f86b501061af45118dad20963334a2f9397160e37dc6124dad832e2ec42728c2597ba4ed25d8c6cd14f20a645afc6bb0d6a264437b904b06b60d84118874a94f31aec35a9077023235ac53c874b0df232bc1b0825906b128de81a878c8d2304e4374436f87ca4f2474f41e786f62e9a0cbc6bd032e0dbc06380c10582015451b836f0582015435a819703ce52ec06380c1015e1a44041810d020e138c5ed91570c5a35ba1b7c19703ce1bdc825836e960f5b74756436f8dea1bdc1b7915692032c1c6128497236516be4dc857886df20dc593943709c109b63b8877307e1079e0cb81e70ece1aec13694d10da6038c1578701053e02143e3836f09ca16bc8ab436f84da534415f819701c6079c3b386bb0e02412c480426d832e079c3b3826d0182031c14c829f2d56043c717918e84db065c0f3876704da0a7408c89f31ad629e4b5586f90d761ad46d6426d84da042c08986f909ca20dc0cb808303ce1d9c14c823d2d56099c02286771432455caee944916be2ec2136c197209638bc0f391592d560a620cbc6bd06de065c15f94d0832f09b43778196861b015418683c09a173ae410742b78272083a136c19706de09b416080550dea1bdc35d86b5018e03047ac82b7112909b60f38a2306ea079c0cb86f706de24bc16080550dea1aec35a80c701823d644068edd081e21bc13680c5056e5b54243925f04d64ab23a7cef3193a304c644436f832e0dbc3a74c1d881e222a2e2c5c518250dbe0f38a2306ea065c37b886f0dea402ca4b81e71446537c60e81b706dd30764368fd084db09b49544bd588d22f520cbc1971cd924465f58ca307ae)) (q (ReplayFast.packedGroup 6 0x3ac2505c53b0a4648aa503d33b267a122c8df49f18f321e4c59d49e5a8b21ff44e3439989322a320e8c1fd1415071e0e881c7041d0dd61ba8ff680830e640478041021a3fbc031803d10da26ac20f87c3169926ae0208fef00c624024c7c83712ce455a1ccc08f00823fbc031803d1cba033c34d93b50732222a334c669134a356a4b2c6272959258601282b7826a0ada48dc9a102bd0d4e1168353139924663e991589027000c6684041808220da1c1c1990bd62daa020c04122ad0b5e63b83831665010616b842b10da204c020863f011e042c48c8cc10f861f14aee84e71916131a48cc04105ae18fc436842b0e0a139c451958b11a251e46e5874d2bb924069da839690270e5c16b842b27691f765e3827f2de11356324891888db09fc75f42d790da0b5c236808f0fba2be4409897b0372075c26a48138fba0b5c236897b0082023c089803f011a18fc34d83791fee467c95a89af03864acc5fb8499156e4aa23eec2d708da25ec020808f022600fc0468af907360ff44d781c1083a1f0c6ca437f8e8218e46cb42d7906e0b5c8c2863f011e0b5c1bf86570a3e42fc3d1944307360de44d54745a8461c3c356c139026a37cc18842d7956e0b5a334cbf323e20ce495b44cb9ab631dc3408d5885af18fc34d8b3f05ae35345fb896087632a9c3ac8b28870b1ab4241437f9c0a1e8474842d790262a9c85c8b2882a73afc95c4041811e337402040b98c7e1a6a020c0410c7e228c047840320960dfa020c37900820e6c957404182a618fc3a280b910de01041d883850fba19a431f874501723c4c437804107620e143ee82d72b92253c46c898f09ae2dfc6658b4085af18fc0a9874501723c4c437804107620e143ee8a111016227488784cb16fe0bac07182d70e0a2f3a3eec08700c22dfc54e43b1817221bc3a2863f070a1f741d8837919b222746918bae876301048cf8497256652f41d891f1134a3cc495b47dd870a02e4020886f0e8a18fc043806116222a72334cfb7111d0e161c2866901723c4c43787452b92253c4c78b348cd30e1405c8f1302a6412c02086591d8a111c4b396d4870b02e4020886f0e8a18fc043806116222fe205cc63f02a61d1405c87dd12021aa47eb8bb3070a19a4047490193d224046d489f10ca21e9c5d982c31016281c816894e8fbb246c3ee842b011e412c05c87450c7e259466c95c9129e236467484d716e1259648d863f12ca0e1248dc7dd01721d1431f89e50dc609fc64f47dd811e02e43a281530d52398c50f83791a7513561fe897b044e246ca2e40b98172135466c808e89ab02e40a98cdb09a902e631f8d11017210acae488a28173023c508904b0fba3444250822508da25ec07987450c7e02e2334c6510cd22d744a740b986f21a6c05c8d35057a26aa1bfc42b0d360dfc0308a849a2321b46884d35a55214ec8f84d1fa3e20c9494e4d119fa2054a4b2c15319b6054c4b28fd08e8b1d1431f808f14221f74825839b04521284446d38b111a20fa503c42b2b9225523a2c08f07360ff482587dd0452128431f87448d5b1ab45034cdd82a60ff482587dd0452128466dca1f01be3f4248dc1c1123533660728a1e89ab18fc269c4d309a931fe2a185a725c931a6748945895ef4dc424791d895e74724248935a89a72bcc57b84d31c952a7666c84d909ae2a725f9c32f066248025ecc7a328b12ec64df8d38966f19247c94a99a6c62a649b74aa1865e47ea458c8a72d161b640d14891a5924b8c4e891fa899b04cc4bd4153811e054c215863f11620dfc66f869519ba412ca0c85a11fae2f646ff81ab1d350dfe44593b5072e2dfa0a9c89102a62ec40a9808f11223c4c6d5886f209618fc26687050af60e5c3e1837f19820dd20a9c153112111ae098846a9163023c8258a1100c222c4542d159276a1f0c3e58b36912318fc34d89ed011e412c3ee8a110c7e22445508bf3045212845424bf387362cd65888b34950b18fc59a874515092a8659193b52c652246a2384c30736224495792b5113a2fcc72642e185c231fc54882e718d10b8617082df05da336a170cac105c22a825d8c86f17622cd41cb8b1099e747ec19c92e284bb09745914961a3fe0ce497544d19ac62aec26e8d6088ff11fc4b043878dda0e1a266c895179e2a1467984d1099a1a0473c4cf3a356122c96c4bd58bae30ea5acc1f7098d2cee2008b3a95eb2dec6134a99891e475a358c6b1057233ac5f44a8199d62c043bf85f688e711ccae442dd85ba2f541758b588997236444e910f1532132c54047eb8fd6361212ec2b104b90e165d7910f070a227226acaf51c9213547334ce78f8a338627384c7184f2fa467596dc85bb0b746134cc78af615d40b98d98995f1cf450f47458e8a383256cd2a923e214bc958462f8c5e2b624cecdf9133a3a9a656c6ab1fad18be29c853525951346268862e934b269495a8759256d32960bf84c4984b1b5c16c4bf9995a2a5c26e8caa97ef32547088bf38d02383a16ecb5905ba2fe25eacb5905c22fca05cd2a9233e4ad493f8647006a02e212ec25d095528de3a58a368b4b18e42d24bb19e264ed25c5c34d136619ea553d2cf25b6123c8d6488190fa2204b4448778c9209fc43b4a0da55a467c24792a8941707d40ed49238916282a298c48b141909ce028827287db14c41f6482b970620aa10dc21b154d) (q (ReplayFast.packedGroup 6 0xaac64a47158e2a20da4a4c69d27a25aaa451cb231146243a38ac6b70d7e0b0402a839507361d2c14d8257273e096437487d917e6142c38a48db848e0b041dc94b511b5243e960915f257617d4029894891b70b046ce92c122be4ae48f982850a763afa1dcc2c5297e13b49c78edd07724a4c8bb9351268e00b43248d789097509c75348278fda4b3a38dc2ed05d237620cfd4bf17ba067c5b082d28e2b1f6431d871a8dbf094414d44d187e6307c26b84d08b8b17bc42545a3912211fc4ff457f8afe533496f457f9512468c24991a689e33a4462e839483b707fc0fb81da897b08f402242db85b624dc23f8abc87870a6c1cd4247848e20da16dc58b1225091e161882707360b6c12383e305360e546f683550ffa08f402289c704a227942b28561038e34543ef890f097a4ed2123c2db07360a6c1618827072a08f4022834d06aa0fc43c189e5048d0b6e161839b053608f40228827196a0d943fe8395273e37b41aa825704b209444e382db07c6072c0aa81570382075c10780250e7a03a4052890f0dbe29642ad87150f0a13bcaba81032da90b6e16183c50b960fc43c1857f186204645e983c3099251343b285f70ab613c468e80db165a0b6c2e585c5153a168c87788db18c6509c4ce48db96ee258c46d457f8b96537468e8d9d01b6455c8a993d109e215fc4b64e67896a13b25d6c15502ae2eb272ec1bd2816158272bcf6125c20a148b14db5a5ce0a148b24b0b814a3f42413c395104e0b0c1f7879f0f2e1e8c35b86bf07360a6c128822d273e024459d800d126e11fc52e4827872a0b0c3d387a30aca156c09983ef0f3e1e5c35b86bf07360a6c128822d04b2056459d87d900220034413850319162c2a61dd62b1b6a422461d4db587b20f346da4e1d87fa0ffc08043d79bb238fc1eb8c369bef353c55c8d41209a35626ddc75919412436151934086670ccc406890c99ff4e94a05855c94e346bc6fb848f1abe0c9c97d40dba2a6036c71b8a7119fd243e70e87de81d303a44874a6b938e29ac3ef4db980ca1312671c0550bfa055c3c840d58d8e0fcc06a85d7184630661e38c1881ab03546e84ad782fe362a2e3d3911c1d134626883f3183e13742e38ad69837455c9da84591d792b461cc8d291a8d2a3675f8a8d1bed035606a83c7183503561e681b31b7636e467180d515a12a3675f8a8c9c9b383c6e88c2d12c633da531ca631d89362e22c8d8a9b5b269c3ec46c799aa356455c8dad1a81102e363840a9c8f329c2bc4e1398ee27fc4434dcb9abe27446b94d71a60e123c8d84d5f9f3647126a3cd471c8d07369c78398838707340e1820e8fd71fac64a4cd79b96384a55ecabd1ae2335c26d8d5e9c970044b354e1d934e1b7a68ac7950e2a3c1a3f5ca95193e2fac65087eb18d933e633589c0985f30bc6e98e231c0e33e468a8ae69c1714e429191109bf74d7c24591cc9a8b19941244cd7957a351466b8d711b5b087c5384d959b5a36526fcc0550d7e18ec3d44df7a5f20c9c9a14717ab362df438b95ce9be73afc99e4dcb95e2136c71f47258fda4d0a25bc30f0e4a0c4415b84b720dd11567ed84548c174f5c3054dad8a6614d49a14d998f8636126cbd3d12285115622a936b0a464dea6cad3550a724cfa538c6c714e136163e587d31335342e685903c9ae7465c24792269adb0c4483787249ac71cbc3c9882d0fb1351e19b8e949a170cdc190930c994f1f2c3e987d71335200e35488028d5b1ab41894bf99c4638847038dd311fe30ba5cac6a90962342a579c82d095527fe57984d087330e644ff4af395e62e524e1cd31267a27fc15149b19fa2040a2dec77b0b791d3e65589c3194d0cce488874e863f26c4199831f240926c6918831d26010ad64d882b517f1265e2cc820f132e03a401249d5814627525fcc9b117f134d625c8463002e03b4645886897eb2b8c6e882e319ed286e64683d51991079e50d911503ce356a5a3c09b17e92bd60558af4901b20345a34d33814a083a691c155037e16640124a238ebe288a60ec2971839324658f8a7f1da62e025f9c72f0e6212aa316c5610ae22fca229c453192116be55684ab0c5a16ba15ac2b5095532467b18a9498eb32441718c7499671e0c2fb4b6f8caa24f2033c067097116066ad85810b051d7e3af8cb3153516266ad85890b1a2dba68ac7f31b0911765ee845c9a230adc1894ce99d7e4c4222dc45b25e51e963d285fa99bb1fb496444e9819e13a2588d39516220cc49614bb7976e103a2c1c5831ab5336e4db95ba99a3458c14092ae831734cc0c592ae8ceb1c0c25546078caa52221b0c74b06c11176592845d0c0e19d41b04ccb992a2a5426c8c9c981303ec54a4bf9aa6a12aa5f9c5610aca15bc19d425b84b65b525bfc02f007244fa5b8c5390a7648825aecba50d022e9a5a6d3e327552d064d09380966b4cc4142917096530cdc98a445b864e4cca1c0c7a508b50b5e16b8d23174e0e045b242d785ae3282588d395254d2bce26d84d7157d20365798ddd07b2308a348c69110192bce1ea83d3187525b661a8e3112da38ea4a3d62d128e357240ecc091ba515a62b4881c94034bf4192922887330cdc68a425b94020a9a081c10304b60e6457940a9834202a257cd1970916489a54ecc0b1af6351c4b68d80951b0cdc190930292a30874a5989508d870adc3614a85892a) (ReplayFast.packedGroup 6 0x506481686950cd627040f193a31a1e2df240ec7eb0ef20b341f795cf057e213c13484ef0b8e367496487ed0afe08344f647eb859a01d434d85c709de1944134829121f22e3c319866b0fd60afc40e82d51b3a4b2496f8ebf0a7e147c39c92e28fd70a441f782c30fd62e3c336866b09de21d49d181030af65b5243ac6330b8e13bc1b287a10f2a1e7436d8ad105d5207605789c103aa090a06ad58b05863e343f580d4859b01d4166869a8e2b207495f42cd80ea09a438a877907ca0ffc32884ef0b8e26f43ce87992a4a367496492bf25be207415182cd0fd9207619b92e28feb5bcc2798ebe8e2b006c35b80750ca20d9427785c7072a10043a5871521f22e3c52b89f10c662b4238ac0db0e291fae5f896dc84bb280419a83212411035605184c680eb035412e82c114e601d2373cca31e6e3272265c3fd071e26d414d407581aa09741f483dd07d6171c3f594dd056a01d42658c470b1e1b9c58f47eb871e176653d8fa91922163c62344cb9aba356426585d9180901d603a8aea8dcf2e945ae8ba90bb30bb42ec86e680eb327471b8ba31c7201d434082ed22cd172e2c78c388b730b3c16942b59946328463b8c9d1f2e2faa12ec0d504ba50f43e281ab0b4a3b1c53982bf0192535415a8c690b960a6c2dc45cb8b960e3c1a68c511a7e30ec2658d311219172e11483fd136a07fc6888c511a7e20fc53d42b5a87a1f1415f94d50192031c3e1822907fa4fdc26882b51c3e04b47d58cbc856b50f43e2838f05362df415a82bf019253542e542b5a81250f43e082c3280e30c435580a3222d097612e8c690fd6097406a8837056a0e3c72e88748fd709742d28ec701aa1fd4aaf881d0fd61dfc4bc85b88fd715543f58263122d20761c7829b16fa099c3bf85548feb13bc2e3825d0b4a34a41f0cd471f510ad62e384ef07321fd212ec0d50ff210740fa86b70d7e01541fe825d16021de415a870f0fb2269c416891705360e1c44a42b581aa1fe420e81f304ba1de4aaf86bf0b8e13bc02a83e111223d84445829b001a269c15a43e18d6e1afc02a80d50ff209741f0841d03ea207441b45c78b8e4e3426d84d715d5228e0cf8b228feb13bc4ff8c771ec2224212ec0d50ff210740fa86b70d7e01541fe825d106e358c396c38722ad097606a87f9083a07d435b86bf00aa20dc396838f0e96097474e856116764f241b18b152769097606a872d071e511435f80550ff220dc20e81f5296a0b0c4459157276a245c593825c8e5b035435b86bf00aa1fe441b841d03ea0ff41cb82690fea3a7439648759a7e3ea241fce5916c91fd6acd87f4903b152c72391568feb147c5468fa88e5b455c59383871456266a38dd199091e48f2363c38f1bcd1ac640582c28bbb4b7c8ea80f9230d142ea388f8c8813142c3ac91c31f424d021dccd9d06ca08f41a6847f157235646a0840919a90ec61d883b90eb247fc4e892cc8b9f1aac1614543a3424ae424792bc8a17357c9a142eb9b3a27fc36342db901a4ae4961815313a2147c04891f2838b562c6ff84ea8313062438d8aed05d62b5206ac39b01aa071416d822f057a0afc2a1850a8b971554133454398622eb45e8450b8a161ff406a81c505b63ce428f829b04d20afc08c89f3057a0d949cf880d02a600345c684c909ce1c5472680e514e2373467042db86ca035415e81c5057e0464264850b0d56516427380e527820b6c2fd880d1b29142e06a829b057e07146b58837045e0e5412c87d9164e455a166c5dd0b9e30d20e2c0d5057e0af4150836508d6142c16681c5122d0b366448c9f152a0b34636450b88d6035415f82bd053607162a1823d1b3a1aac27785a528b2142c2bf89ed01563f443588741093a28741a68b7d121e2244972884919ae0f542b081c48a8708f46ce82bf057a13bc285857f13da1e843ca879d01562fa4358820d134e17a41a68c2f04ce4ee463f450b95c638347078dd10b8e33dc3fa887488d73ce41cd4455a59a0a148b043b993264b3a199c247107d0b6e7038e271c42374c40e872c848f57142c78bae839f1694763865709be08ac26341cd85de36420e2ce071c422b9c26c8dd31c462b9c1778ade83132a5464482ef193d04be6ac8d4105de2ae206ac24701aa03241b28189025e0a6c48b8afd152a32546518c89193e3274177896e825f091c06a81890b4a3b1c06482c118d204bc0e28947273e3be20e2c4ef047a01141dc89c3039a36744ff81cf038a3f941a689b4825f0324277823d008a19040ea812f026604c40aa8455077635447108ad10c1a342a0c4c24701aa032416083652aa213bc16d829b122e384c57e8c85152a32546448c9f193a0f1c17781891be50b6e06480cb01860b0402a8365073628fc1ca939f04b2095c3ec8791004a0ccc0b8870d0a160b6a199c155106d07360e6849d297e228c6ce82690a86054a0e6c1cd1bed03561b2824705820354235829b122e2bf4199446b848e0b0406a8c690b4a20342e583650e2a34c469f8bf908d63aba38acd4d1ab235046ab8d07207d172e76393f701221554a5a81330b96099c4a493b48b9752fc74b94d51dba51643e683170ab513469fb83c9a96a04b40978b4481ab236c123836512da0b041b28a3f273e523c38a80d481b734dc6a083c9180903562e58d9d09a2035406d48db848e1c5446d496d8536245c4b1cafd0557)))) (q (q (ReplayFast.packedGroup 6 0x3e9460885ab1b1a17e428f872d08fe145c2368be28e5b35646ae87af1a9d0ace0858113021e0b0c20e82b319cd1c8e1ca816527690ace16180550566007476a82b68567138c159830e8dab2ae46ac82e719a913b60e581c1135d0b66037828f05b20af4169820505aa1f4c0b291588813169418942d980de0a3c16c803d057e16e4626867085b301bc147816501160b0c15782ad0e8613b4a7482d90f8a1b5420442d9948e568c16c4409851e562c13489471bee1c8c2d28b7b15a2102473e44ed851e13b46ff904b123113b6392828f2b1609a42768725071e19c49c7830f0ad63ea2276c1010e46202c27647258aaa568a391c7251bee1c8c5bc851f02a61cb43908aef05de38f23a1c06f051e562c273472d95e237741778e3e8ce3004c78c462d883a28b47c642d985aa0b6415f81da87670d441d987de8b1703a426244ed9b96281a272c0e909d9133657a82c28977030460343b187fe0c3a0b2c1650ce201bc1d88ae10dba289c04582cd15c2543c55587cd00c632d44e18683160627b418b86e887630594338806f15c21b74513806301160104562808904d200fc55582cd0d4a51644e189ed19ba335c4138e110e420ec20d0c1a10b790cee15785b8859b018c589416582ca09b60458c68833f1f0c7234165833e01bc0208165010a018c0458ec7196a1184231950f03461aa475c88370c5a13344bd855b27a204b419d83950fae08a425d416580de018c0458ec708c212b42318cb5021e0104042883702ca18b42b0877117a2141415e8a5082cb01bc031808b1d8e118c23084ad196a16940858113021e0104042807106ca0504136839516fa0ff44e689d902ca0fa4671877f0b7e1a0c7d48a711f5229fc53d8e81079e25445c0426d880205e44e6419f811631a403784ef00c6022c9ef8ac5011200fc0cf8837167e3b1c230846310d218b41f481da833f01bc0318089007e2b149ef8041051e09a4277808b06ca0e54166819f167e36744f685611d8e118423188691bd255d40fb93c91eae09b2166cfa701de0ab48198c5a854f0b3415382e7179d067e0cf858b12263afc272419f952624dc55e40d587e20ffc0cf408b81aa022c037872d008200343a181ab18811d0e27785c712dd1cb635f8b830dae1f4c41b8fe122ad0356045872d0e8601bc0208683177603544a7888d11624b2206ad43701a91d0e0d5806f00820a3c4bc40d580de139c08781130216131c0208083010a0a3c0d586b70d7e3ae44e880d505861de415983bf0e86138a396c06f09de171c396896fa592023c458c8370a3e2792396c08b133a13bc00d86b70d7e01bc04793df051e1a0c4588d9d0ff228cc0fa872c91631adc35f82d505b22dec15f8205020645648ab879d1b09182600d8f7302950f7e29c96f2811701bc020808b035601bc03186b70d7e0a3c1ef8aab0ce22c4c4588ebd07290f7e045806f010a25fc03186b70d7e1e1c4ff8a01015e0b04060810d020e01542718bdb0c121e844b790292de63fec80c833707bd280635b86bf142228042bf868294031e9c02a896e93ff022c037828f03561adc35f84e718360e52045c97f00de018c27785c725c227fc5558a0101162fdc01e89ec940309a466e8ac513d927fe27785c720264b2400d806f00c61adc35f896f25be14cc4f2808b17ee00f42bf49e584d23afa4e8c7970f3e0f9a4c9c28f008125fe037842b051e270c4bf89928c13018c4e886091ade22c24e8d6a31d7205724c9c06f08560a3c4e18993057a0fac0778d9c938710ac570958b0019264e4e1899d1325270e03789b580c62b124cec3fd080636724c9c01b132601bc215828f00c61adc35f93df0112004c341899d1b3a3e343fc838f1441267616c8b7b02061e543ce899b14bd264e037842b051e018c2778b1312ff06ac4bccdff288125be3ca879d133620b4b45496d8f2e1e7c4de490d9d8e132a46dd4bf14e901de016807690eb03bcb55484f87360e5414d835504a2003452b43b5852252220cfc20f076a1f7a010c021156103bea5f819e81d72e1407580ef08bd067e0cf8bdd0c4e3b322c5c58b126d1fbe29c853b247e123c8cd47eb8392348a38dc3e90bf901d65568b8e80df01bc0f28074859b2d5c68c8cfb16b507966498fd683371c6c919406f80de01d40cd83eb0ff210740fa865104860fac3fc841d03ea015435b87d91bf22fcc0f2870d0af2450a0cec0552dba02ac4bf419b87fa1fe43ca8651137901be037869b00e901be1668075033a1fac1f28651057e0304063946303fa07fc0cd806f0d251fae03a82cd1ad62e3c121c66d0cd645620cec2cd033a0fbc4eb80c9160d067603a8291059a090c3f582c10182031c02a8b8f033a19b4335905114a65014374884f00aa3a343f79142909f194440ec7930f3226f23f7d0af0ac9067627382cd02120b0402a80c7018201d487c8b8f0cda131cb51819d02ba19ac33680c701820a4474691430a121ba49d48394833b07f40ce806e8fd701d414882cd13e6046427390f9171e19b43358a5701a9090e03a82cd0ca21e543ce824314a626f2121c075059a19443ca879d0fd6031c06080af0b7e09a41b281090ca22e3c4de866d0cd6081cb79824300de05040998ebf0fde15f49d347eb93e626f234acebf2de50f9e59d8394859b01d416683ef0fd61de4ae782bf103a0f9c1ff865127d6) (q (ReplayFast.packedGroup 6 0x132e2b286a70ac112a689582852355091e07080cf048d0d563ef83551431090e504915681c3038425481191ad6090c81744bb87323ea2254c0e1019e52ec03744a189420384067865112d9128607082c1163a04621c9c5ed07290bae41b918122ad04fe0678ba509ae2e8a070c0e10232032414d813f03564e7c09f81ab01c20a6c11690c32a0e0e5412b825106aa1ba40b882eb019e11fc6f58e9a85d7162428284a8827f0384861813f0452507c486413f94f20b0469f805501c2033c14d90c3027e0e5419e86df04ae0d5437481710ffa274473b82eb072600343ef81a30d5e16c4a0b413f81c2414486195071a7e01540678229083a507ca0884cb094227443e0873d0c6204fc175cd5b13ee0baa1f8c0cf13d601ba0bdc65900dd038607080cf00de0a6c0bd81ab072a4e7c36f8e93277e30c4008850a82f7033c25d806e81c30af414d822d058230c46b580cf00de2a1407082590cb20d3457d8355071e045411283f10f3e1e5c52b8a6b001a1bb451f84a881c3033c160817b01c2501c1ca417ba19a099c33b817a950b1b7ca048394921b033c0d5890c9097212c6fe45cb963e172c61a4a7384d641fa52dc62919492926416846281b7036c52d83d318311156524845494e32fbc14f4a69845a01b40124a618cb624f252fc7250af904e6387813894bb30dc61a84d71859296e8818c2294a3135c6ab49d194b627445284a5b9aca2a3c6b044b98d3a12e414d4223993a088c71c4a598dce31da08ac0cf022a0462393c6450e4d28ae13f8a2a85bb0b7456485d711b1294660785d71b011a060678a72822b436c08a42238d0238da110c223044108661118a5104322b6a529c1d3296908fe566823f155d29461118221172508fe11f8a9e949309fc7b54a478c9e19249664505803a14146b742358e0a08d2522c2512b1528fe9cf847e93fb394c7a684931e8508861108a6087630ec44fe4a3b97961aa4b528480939f273c2db49c7938e2bca0bac7d31bd20d8c0ba8e0281e3026c07847338cae1cca51ad2c90a7647ea4d6c9ad153128ce7008ade945b32cc1f845138bfe180c3028e72869f334413d834e85070a0c13d851285074b8414192ae909f1c844274a278d7a289a09fc5fb027e0c5a515c27d2319289e1f587a300e9288642f890a9437010c0af4a17a57e0cd48fd430d803a0c3415c4a11aa1a0b0a503cce9262e09fc9534a01943631f2358d41b0d6127fe392857893a317542f08c0a9387096433d47438e46197c6ad45dd82aa190228bc5dd0e86145a4dfc25906b126060c18980935b2a146fd499d966a0a0414191889333576c59546438c8652c40ae8c8a931b192474248b19ae6488a397c72f0f261e646d64201840222c2252c527094925feae385f88c13390c3044979819e3a924b7cb83184922363e0888c8db31b646c546a78d4e3452380cb830e0125461188a16926f08bc52d49198036033c51a4913845a29221acc23106b122c60f98998912326fc592488d8f9a2e72427c3d51e19209e2fc8b7d2725207e20c8d49082d1e4620c84170f8a58520f0c79103c1200e3e1949e8f5f055c0aa80248e8703fc07e913286db0db46d182e714d104e618983110272518a396c8031a66322a2c4c58914b90b3e16786d72779190611e80450c8117e62fc89ad14751c963e18ca68cbf197c1988bec8e4718b455446d5923a5224207465f96522fb2316c75d0ec24de228ecd290a39067e6b785bb033d17e6197832b066248c22e7cbcd26c516ae2df81028b47292c18fcd5b063e483228ed3930202292c6ad448ba47e122c8cd45098cb2110c2e2419584161f6c43440ad832a02b225dce930b9e2d52066c65f277a2914066448380c23fa209fc01d027e142424142eba6ee1d649ba4075873601bc175886f048e1964469843f0022004c27786930cd619b43198c931fae43e4148801b0b8e2eec4e08a570abe0e6403a8a93077101d66128b7b18c207fca6580750a390ee68fd92e3067247ec971916324a219340c1898c85d70e6c17585a300dd0bae2d5824700de19641478e93072a0bac36086ab05860f141dc42eb872a0d3411e8045048e0d9425d847f05d516ae037839504a2168e55b829a8aef53840374517a2ca03ec8d444bb9526213c69f44b7999a0e5216ccbdd09862522159c74913bd09b639f8266848f2ef4037c06f0116069614a804082f7295c763408b8116010403741659d5e18cc799408b84da1c8c1c783fd056605ec16c81650116069425b82c1082a0f7466c8d6d19b229ec7d482470ad512dea1e87c5129e3ea41998398834b1c8c03782b3010a05ec16c8165034a0fa40ac8091182e455a0d2c22907fa021402a84bb034a32bc00e81310c590ace0bd82d900de022c391838f0ce20acc1ee83e9061e1c941c785a30daa15ac28b86e316d90ace39183fd02f60b6403784b7044e0acc9ef8671003600fcad186f300ba266440f44b78e4a0ace2e383990daa22420d2c05505861aac053417b80de13bc0858113010a1c8c1fe816505b20e3c15983e913463e940d2806f011613bc089810b0e460e3c0b282d905660fa404283fd134607f40bd8173057a043c65a8e7b14a105ee1fe817b1bca450a0d2c06f09de042c08980850e460ff4045816505b20e3c15983e907ba10541e28a0f134612dc8ab857b0aee1f4c09b81a5098e) (ReplayFast.packedGroup 6 0x199c02c92a504d63afc981886f22d603fc9f886c700f513d607f93f280ef01dc9524429821e26d203bc41324b201dc21482c7057e4a22214c41324b218f427a86f708524c0c152885510c209ac11d930513d201bc14b463d89ea104c92c842926060a9442a886110d601dc13582bf25120b1c11d887d260a319c98344f5882649642149303054a2154430807704d64c3c21c916b01160afc14c928908560b1c11d9304887319941528857124a2154430864f04d61a845d0843688533a4c03bd1b108524c0c55b916b01f201da214c4392362104c92c826b0c9e0a946b8849910ae4c3449284f5261e1994214945b08da4bdc2c6808b145e45aa27ac6a91a5e1e9c2664439a36210e431e930300ef2ef42099259156e45ac028826b241e060c27a881700ee1854363cd3f102a218489c82bd251118f6209925904d61fb221cc41324b209ac07c916b156e1fb49814413a54a21ec98784130dc64c2436386e101e613ba209c6c701e64a9443d930f04fe19243fb930300760bfc42e88bd08264c2407e91b108da10e42498487261a4c1c80286a92d1a238a209c87b261e1924952827f0fee4c0c17f8857124a3ebc982885d117a18f4045869d27c6373443a9307057e104c8d8463d90f64c3c32492a504fe1fdc98182ff10ae24947d7930500da19e442e88bd0d8e08b482c916b01f210843e791b10a3e2f742318dcd096a4c1c246930d12a21abc2fd80cb018618f2502cb2314070afc0774951853e2d323fbc6c7254a2adc8b580f90fed1b1e363916b01162adc98192a510f64c3c97b876108da147c7e38ba68d8f4164038895110f60a7c123930f254a300498285f510b221e442e881b04fe01fc343c29f00da19e4231822d0d0e0b1413386c7001a1d4455c8d9d15aa2bbc3ba8a030d760d1c5788bf515d217247d8468785ea0bc4370868692a321ec98792a518024c142fa885910f201c413f8b23162a0b1407782f1080a2a54952887b261e09fc4eb94f5057a2d44980487b949245ac4a891b1254a00cc13e8a3f10ba08cc43d8a052606195407c93b70886003c907832f25ee0a441da94e30dc20b1417a4a3fa54a25448d88a4922d603e413e881b147e29549824a3f940a4c0c9528951236229248b5827d045a41645ee849d147e4c244918167260d28169528951236229248b580f904fa193c17f885d1036208c45e8a051d064c2452a930500da1cb252ac053189d28168d893071ae228124a8c2c112a1265615d93bc92a3254469f920f14aa26548b54a55a54a09f463b829114aa4bda4a8c95122d62926149804092a33a4c9818951261228fe37b89fb8cde2e3a4a8d2a504fa0bfc42e88bd10123afc249851f2cda4c32495c649050a377c2fa48df819e2a5a414c69d27c621d2343c40500e9167e437930281171a1c047859f051e4c3c04592a524b224ac42f82a5178e4c0c3fbce9323611a1e06786b081174a9413f86490cfa1fdc92c828f08564c143318ab70d0e1b8404547f7a54a199413f86490d0e1b8435842018aaa01740078201039226ba3b8c99b14911b6e4fd8d248bdf2c94591883883df07bc8a143ef80aa237c0e8431987de1af436d8829063213bc11280c9010617bc7744319863220a436d86bd0a12077c0458dcf06321af4414899d0db614240ef808b0d6e0fbc3b8803f03c638143a1477181161fda18cc6bd1052267436d850903be022c35b83ef00aa03243b895070106517c2fe8bd101be38144a887230631267626483332a1e171a414c0410db7077c35e850901160a7c35e86db0b8e14240ef808b09de267444546db844a032408a42039b2e0e520efc6bd07de015435f86b7147e1e843cc879314d613bc2e385090d5e33c45c790f9137a19ac36d89f1040607e41ff804520e2077c722901320860cfc4144a6b819209349d093c0947f28fc11280c9049a045251fc6bd07de13bc2e385090d5e197c7d44509a9c23a4c2844a3780a209bc37645ef8bde20da50cc29900812826019969512bd27de134804112392746618896d8ee201023fbc46f05311ace3d087328ceb1fdc32987930d661bbc5148674926b40cc6f444e994e65072273c4e909cd243602081188fd3010408e4023802a008c0af46b1956e01ba356c0cf0665183e61096f2849b033c6828dc7192601041498085052a09a4437860f021e042c08984e70d6219445c790f90d8219ac3368a390d5a0af452b80452de63fdc7e68f2920ce016401d824c8d63010414980cf0c1e139c089810b021e021414a80cf1a0a371c649865112f22e3c87c86c10cd619b451c86ad0d62295a356c4cd058602ac51b86ac8c1f21bc0678c9300820a4c14a826901e619444bc8b8f21f21b0432e866b0cda253c19987e9121a24d43078b031dba15fa49ac9c10d6310045b9460f921a033c3608979129e2eec52b86b10c1e101c8a9490d92f23aea3f4d2af20e2498498e932714ae270402c82a50076193c358932f0492217499482c710461234502928d057e46da052c7e90f1d007e328801f0d5219bc25580a50156007400b80110dee1bbc37a94c104da26e459d89490b1624d2396c66d1b4912fe25f84c5040a1cb23fec0891636450a376c02d1dbd1b66b558db904cd1abe35e806e8b13018cad1456588b215ea2b0cb4b23f229ba285c8d1098e07fc0fb8205161e2d22282c6d90ef5))) (q (ReplayFast.packedGroup 6 0x299211fc23f0bc2175461a423f97aa38ea10dc5051335082e32890f90d2633e476342079c9e546a0fccac51f0e017402f8a4281ef4f8c1ac8b2481ab030c1434021815e0dd407b96f3097e081c3ed820b0f9207e43eb83fd0042075410d803b047e247c70580d50f0e40a47f8844120320c9c295423f804208fc10387d708060ff474d891f0af1086e010891f06ea5bcc057864f0076110407b84bf04360f7c03b909f10ca0e7c9fc8fea87bf14b475f421b808a086c1ba96f3015e0a9442e88bd088200840ea80f7097e4444824832707be1d5429c87571dea069488543dfa12641240229075067e2ffa10dc4bf2052086c1ba83de843712fc81480af06ea03dc7f8802103aa0dd4b79803b07fe0ff42208ffb2d6e216c49089690f0e0402010c0af06ea03dcb7984bf088200ec01090291fe2407c29f96b710b624844b482c10f123fea010c2c1097e00841ba823f015e03dc685840307fa2a4c06490970f921f443d48e1c80431f2425f87d10f520dd422096f3047e100c1fe802109c2086c42580c90bc243ba10dc3752de6138424983fd080608fc22087c9097e1f443d48021080213342eb80c9133230545fe8c2b04363192270c3752de61104299860e80432c3401084cd8ba21754610444184d2010427943758882081c3eb854f287508fe1fe801f047e596c022823d053108fe00f84bf2c6e13f406780450802100c1fe96a9047e31d41ba44bf899a12fc02044cd897e58dc022823d183912fe25f8551040e1f5ca1d44bf88020ff41ca8045047a13340ea829702b7010c0ad84bf0ce1133602184cd2aca043c04493b90632011411e87d70532194c27044cd8fb61f243eb80432aca133406793ad0d7a1386b4187fc899b23bc26695652de6138487e85c7133a12fe12684be89c3011411e820b0926123487386571dba22e414c44cd91de5bcc13487ec897b093425e8a0e897f04340838b41097b12f450c44639afe033c55f4453958a018450c44478cae19d440e441b883633242e48caa883717044bb40eb81d65722209cd031d7e45bc21b925c870b091c1cd42098ff208221a3c247053d0826114841a832b00ccb73414b84625b7c0558960829355744ae40d98dfe0822033cae71c0e1364710401fa2ae0654347814b0dea1bbc067801b068e033c00d81950d1e1dd406c86ef019e006c0ca868f02961ae400f82910dee1bd43288639136626dc689874907f21dec0a480672d462d8c26640d98dde033c00d81950d1e052c37a80d9068f26e43ba40d98dde033c00d81950d1e052c35c86f50ca220dc5c68362803f0654347814b0dee1bd43778651019e006c35a84e1137226cc4db80d906c6450c6cc834707f2019c1c2801f190d0d8e351855a81b30364209819506c61a3c0a586f70dea1bbc06784471fa228ec6434447819e006c270868f08660a5c4378ce50ce2162c01f8be5228510ce34e95c90db1036635a841301b21bbc37a814b0dee0654067801b09c226dc4d989b906c61a3c3288d990b5e0d1c1c2817703ea007c9ef958b14e1104e0a586ef0dea1bdc0ca80cf003613844dc86b50ca2455c6cc80670ae90d8e1b181950d1e052c37b86f50dde1944067801b0d6a13843a58b3b137226cc1af85950ef64f440fa965108250d8e067801b0dde0654347814b0dee1bd432882910d6a13843a58b3b1d7a26cc1b1877b03ea34d4209c4bf1acd0fe66cc8574832b3c5c0ca438d8afe5b520cac63f0ca224040a3414b819e052c37b820b08060ff43778195098a2b942299012832b3c5c0a5c68f04d21bdc02286ef019e006c3ba814b032a3bc402883f92de6193c1c68ebe87f3081c3eb814922b1065614a964d20e1052e35e80cf00361a3c3ba82690dee1bd410383ff041610043eb86ef15ca13140ca81492de60fe467280630af22c9c288850d029617c44fe8d8c87f35bcc022840307fa104c5fa86950a3e14e421991431f8e0fe451b8f0888275bcc0228ecf0fea0144327838d8a3e3f1c37640678cda019c65885ae829319b432888d329c2003c8628463164e0814103816710d101ce004807302910dfe13e93f28503061c79f427381e61ba402593f2829b14dc0d8814c84730cf41c64147a91a3072045c64d005a0cc4140823880ef104c92c80772612051c98782710cca022c8b5802d04e5022e0a3841301162862139d2a504d72cdc7454147828e09ac0798273276e4c0a139c41324b209cc8b5864f086d051e139916b028e01dc984841324b2010c02391b12606125407d8d9284d7104c92c827322d60144137814700ee4c2422393030c9e09ac1bf8c7a888f5a840a3437f81fe4a92139c59f028e0934209925904d6202445f885f054a4a92135c0772612124c2438495261a4c1c80291b0828f483c135851f028e45acb1d853b2605051e135851f241e09cc9838147260619542238011002614dc293930d06fe4c2a0a3c41324b20144137920f00ee4c244718541028e4c3424a85a72d4646c2139c41324b20144137826b241e01dc98482732606121c0a3c64f18a6051c5454273acce09ae952863d00ee4c24209925904d61a84981864f184209cc24a916b236209344da46a18c7a21bc35093070caa104c92c826b00ee4c249e588d32362003c491849d21891a8603b865520b24f2c08c801b02cd18f6907803700ee4c242099259260a) (q (ReplayFast.packedGroup 6 0x1d0c31d830d033a3fd4356873d05b21302070c0412a0e018412687430d5a039407090cd2d56253a070c22f01c219cc168873f086614444ff40a7808a0afc08c404580061aac15f813b0d823f5c0bd89f7008a27cc0a54045855e0af4355813b0d8205ec0dc80031fae2d542d2822f00820214041811302160bf4273823d008a04b451c869d014e15cc3e58751097a5aac361896d0ee6040428e85a2855f1aac09d8fd716aa32ec157804101060b3417e84e711a24ed486642af8fb61aac09d86c102f6000c7eb89f702970d1c445413b857e000c09d8cbb029635ac3e983ff22b1052e3ed8319049a0104089810b0d620b344ec84e711a20034334413b83561afc15e80030d5608bc21b848b049a020cb2086b109ce0bf411e8045027604b451c84750ee104b6273810b0226020c042822f0156052c5ca84e3272616ec2f68de5026e04b45b98e6b0b0504ee11e80450216044c04180850d5608bc3e1879d014e131c0558be91d72138c09b815c814f08f40228113010a08bc34e82af097a27542bc80a702761f1a157c22f0b7605e415796aa8917000c15f843713e60d1c123844593f60a5a21bc04103561afc445839b0da90fae593893683df05ec36040038d56195c36083eb0082020c042824d0cae1aac11787a10f261e6421b84ab17e61c345098445047a0a3c00182d103de4332222c3eb0cae08bc355843717e6111412682fc886f1e643c983eb049a269c55b82fc87d70fac1178437057e27cc2234437995a0faa1ffc4b309cd0fae1f583ef93ee0a7c44543eb8cae1aac117806f12f2516421f872f07850bf60378a18853b007c34d4281819e08a40dc806f02f61ac49e5811484ef3a4c037426f974629bc26e8ba483b30a143248688832b1924327936282df4f9414e40fd95da340416f8c9e81c3562c33c95c881735a342d386391b92146c310813680f701ec91c803b0c9e05bc11b885d117a091428f87ed01c2490c05c924901fa01bc9108fa3154a1d843488ca102d60a7c3f7810f03f1038605c924901fa01ec0379221247200ec327920102de08dc42b89250dc61d8434540b981fa01ec03792212472193c900816f0172452c070924301fe0a02070c0b901c2452a0b7d20104fa09fc27940fb94ce4f340ca40b7a82a1f5203dc16f0172452c05b865501fa01ec02984be816f05bc05c914b0caa03f4134826f2912479203dc16f0172452ca5d919b01f619544698013225203f403d8815103221ac430882103b2185c30d861527e209dc8f680952dce1ffc1549455016e0bf4162839d079a01dc18a92310b4a0fac3d39201224e175c923427782de1954469801301fa0af42fc8d3f076a4794127833d1b8e0c4a0ecc16f0172452c1bf920081f703f407980fb09de490a0b7c16f156e452a0ddc27728ce378a0b7d20102de3a4c8cd416fa49200a407c816f037648fc04b80bb104621742fa416fa492196407c80af037648fc24584912486491c0ec923b29c22efc28f9245178e05bc1ff8855001219e45ee869d129223a425a856710561bf427d41d981f230020ddd24901f202bc0dd8dbf180248ea0ddc07101fa490c08c86e315d903f690080fd03b2452c14584e081fb0fbc8cd81d92296007c749923901fa06ec3f643ef83b20fbc21b84fd803e0a6a1f7c3ef086f10dc270c01f249110de0ec914b240203e446f80cf0cfa30240ddc1bb24850fbe0ec914b240203e406786e1003e492414f892b0bea192491d885910f20bd41628a1d01f21a1c51741d983b20fbc55b923887df1fb405c84e12491076655b923908620fbc91d8ee500c6033c00d84372336125492186f903b110de03180cf15890fbe91c80b924921b84900826b8076192413f8ddf0b2d07667d18499091e491c91f8d2d0d5212b46e2877083774804924827f0dc224ac2fa83ff2476217442c88bd10f206ec6df8e93247e466c24880f9248e0bd45df82c5129106ee33c86f12492033c00d8fa32472108428f8dcd17ba1a7491f84b50d72123c246919b248e17ec0ec83ef148503f606781bb2336125407e8ae283771ad435d86e11232033c15f92010c9e00ec0dd914b01fe0dfc13e8437152a3cfc029823723ca007c14f923b10b203bc43c8a1d0d0d06ee01d9201017200f4924827f04d61fb432e86630cca121c255923b23ca48fc502887501420a3c0dd44f3a29602e492444e184fe4802208c269008103f607e920081730104437923924020a4c8f282a510aa2184134801f0172466c15f91ed058e08ec67e923a81730a4c437923924024794152885d10460a5405c9243049a104407e849523da0af42fc8aba817302e4437923881731bdc12680b904d20a4c14a920123ca4884152885510c20e7c91d823b15a60b1419e836c84f300b413c859710ae249432486651d7e166c2c68a3687ff4794270864907fd1386016924323ca09e4332826b2401133618d807684eb12b476e40e18ca21bdc26480711f4609d41b2806f076a2c748f285090d6e09bc1ef80e112f20aaa13ac6f72442061c13a44bfa4761106336869284eb4884328844129122ccc13a91e4888319440388b6887ff00b4137823710ae2494028843701e60f7c9248c3d1a8a0b9c90043df8dee13ba1cfc6f719f90dd628f94e082d71aa42d3874102d6007428d89c50c561e7437c967c86b33f2c7bb84c70f96) (ReplayFast.packedGroup 6 0x3fb404c902b14422352347cf5b07f643dc55b90c70807123c34143fb854a0d0c55b90c71b9a319c13a8fc5224a3d6c138840310ba22f43478244854b438c1a18ab7218e181430183fb224a194437b86971f8a016433384571196217c152902a87f7438c55b90c718e6231440088cf116a091434a90f707f602647ad82bf1fd91a5655b90c70d1f147c1a185330a46444c0b5911e8d13438c343c665205519de04c8fec87f7193c1fd46758c0a180c625467384fa08da093c6630c0a180c1388059046e049c22b466580761814301827d00a608dc09384508a1734e428544f580a613d2222c24d019e3a4c03784448c7f16dc25889ce8b07393c11742538b064312071c0e304a237fc6be87d30c7d036e1e2825301b518fe04180851d8118f63d18055088d18ee3ad87288c432cec1d8461b8c3601ec19280768c370c9c4b843fd8cfe00b46d043eda2c64b8c8fd92dd0c9a0fb21e4c3fd079102e61fe80b882d70ff40b5421b87fa086a307c3fd12350d1e1fe8346870b0ff41c2444787fa111a105c3fd041513b61fe84ec8be30ff43b845e987fa1aca2e8c3fd0ce90fe61fe83f8848f0ff4123450b87fa142a1aac3fd06a90ece1fe83b28b9b0ff44e345c987fa1cca219c3fd0865070e1fe81c28b830ff44cb43ff87fa0ffa15bc3fd056d071e1fe81c686a30ff41a845bb87fa295a2d7c3fd1721168e1fe899a8b3f0ff44b5459b87fa2f922ccc3fd171916561fe8a2880d30ff4034458d87fa27322c1c3fd0b3115d61fe882c82cf0ff40b3457387fa27222b6c3fd1381128e1fe84a28acf0ff44dd456587fa26e22b0c3fd136d01e61fe80788ab70ff4381452b87fa26ca09bc3fd026d14761fe86f28a370ff44d7450d87fa268a284c3fd134114161fe87de841f0ff410744fb87fa2c5a267ce1515ce133c7034463907a140455144278dae5352199c42708c5029e053833289670ff4259401d80220072279c3e3029113c6a5f84e684ab1ad435d86d317060ab4a7993e703fe095425589a90e262bea129c0e31706094a270cac505850cee00f829e803b007419d44db803e52da132c0c907d20b6a022c45509b6123c0224261845a269c59d8265165e098226dc27d23050596098834d16fa05941878633002e01941308e6929e503f613480fd05da3e42268c2690082245a24bc01f0f42079223fc32127d10c7e09889e085a309f43f642cd849a0462066c0cd0d0507e616d84ee819b0b448a08ab7244607e4066922d0932124c8cb9229021e13ba066c3fd03f203343ca879d0d7e26f41689141156e033435792110f4201ec0fc91f3245e1d6c16692290dc638f2166c2d122822adc06686af24221e8403d922f0eb647cc144831f059a489433185f913190c7e1fe805505a2450455b80cd0d5e1e84908807b245e1d6c18f8bb30d6e1afc3ce879503f247cc4e08b3b133626cc3a98677038a06720fcc6bd019b0b448a08ab7244647cc0fc922d093212342499197244e48a401e82bf01422c8408780cd013a13bcaa0819c83f30b448a08ab7244611fc0fc9197116212543548d2f245107e61fe82d1228209340fc447fa45e0b448a08ab723e611fc8f9922308da34c475b8a0a88ff48bc911851f08d90b468f9807105a21964749912904fa0b0c23f96130dc2125c916842f00f6007c326922f147a08da24bc2d11d260b0c32c847f2c261b843559197092e124491492271a5e36fc917892b244911fe23f84d1245911fe35e82d11d260b0c16d8659087e17a45f484ef08fd134635e82d11d260b6c8cb849709de48a2168d22323e609f475f851f1a62282c29982d11d6d0f060238e1e84a70ab49de82d304a61f34aa58d21078102962e68769115624b405243bb8f4e315a0a4c2ad077607fc0a4414b829613ba201c64912bd0ff620183fd033a5934b2e8ff6898314cc61044bf822e0e6a250c1ad234d11fe57c922886eb007c03741d983b247fc00f8f67041507660ec842f00f507663ac8ab706ea44ec14285f510ae249434586e10ada476c0ec861f108e47dc38e885b124219247b3847f1186053c395878723e21b6c2d28a1d285a128403a955f110911fe38e91ef08fe58f2146c70f051912f65af88b2879307541e489e089670f249c0439d873a4f2206cc0d912890e8610095a28483355400483a081b3216c490885d006e0ce437f824101b100860108c0689535ac44fa420180420802245c22d0e5d0abe20282ae84431d342b242198442086223ac7d1111905ee35d817a8007033c0014437839200844f14401a2ea13c21a8c35117150d4e20083528867010c3f541cf996a073a1ffc65b19b50e1e5eb8386859f2e0c16741e180aa0782186c02109a10c1e5d88b2485fb195c4f842df89b6133c70d419d855e06745c380cf1e96449a16dc0cf05b50abe0ce80cf055e44242c7912685b7000c16142d18f461e8491642af96960b945d2422f803e1bea0ced1531ee2352c2c7856082971b44273413b89b2135c55c812d819e3562080cc7719aa0b7c55c40e18da2029e0678ae4808b44d413e84a88007000c02280a7049a2adc15e83f105fa038476385a50202209c7d44101849a1d0c12680412a0e06e44fb899d0d5a03947c5806102025a2c4a493e3060e4f22080c4c5001a0b6a070c0412a0e018412682bf20960af4355822f0d7e038412c8f8b06b6))))) (q (q (q (ReplayFast.packedGroup 6 0xe7485a41d9805203ec8319087065a07146a190c0838b00c437b865101f6076487c86930cde1b040e28bb30339076601881b101f600a435486ab03b2418c8568fd30132235442f80d083b31bdc05b8cdf04d21a0c35481b101f600a4247909d20d906c60d886f719fa02540d886f71e6a3cec32886050c061a6c34982690cba19bc78a805908ae076446541e98e4a57720ecc85f05fd06c60148095016e3cd407d8f2b1eaa00c4144909c81f702dc0188095005205ec03786830d6a03ec0b286f10dee1be40d88f3508da3d520d8c0cf00361b840d890c10c8a00cc13f859710aa215c4748925192e42d42b284ab0cba1b220d8c683093211b488c416586ce0e4424c83aa81f71a0c04a802901f60d9c1d5848f006a0d745e185a711fa0d1207dc5bf00de1ad4357817b06ca00a43db860103d217fc0b280fb1af5059637b86f90de2033c00d86030bfe139c71580d98b46086c2d6877b0b52036207dc5f71d46045c5ef878c81b319e428540b780620254014853907563cd40b281b100de033c37b801b218202dc15e8fd30066242c42a88c1013242b407d8339064e3df406c9036816f00a404a80310a7206c40b290870a720eac03786f72182191406786e11e6a181430080b704fe0cdc42a885701f6230449290ad012e11dc30e86c8836300c401480950a720eac0b286831e6a147c83181b1210e101c0ec80b505b609ec068885910f20bdc37084ee83b300a404a80310a72418c28f8f3502ca06c4843832d01a2216c4528eeb0e3e356a0d8c3ab0d0616fc04987b70f620f1415e87a71fa600cc13d80d110aa230404c90ad09361aa40b588d71a5e42d44ab90c10dfe1e3c31d4165805214e423840d18c9a09ec4af40b1a7da31ca018c0b1012a00c401440b7866e0fd47828f348063006c30286010bfe3c7c1d68031016e40842488499201a400c3548ab71b7e1964a7084431da2402428f8f69128a06bc42a885d100224247a985e7204e1e1c69740b7816e400c00d8f1f0062123c80680d110ba22f429c824481f71aa400d86030bfe05ec03786f10df203ec2d18d7681f718042ff85ad1af5036637c86f102f61aa409884a906a218842568dc481a31aa405b90030c9a0eb41fa895f1e0a25147fe826906620c9c7b487a71ff23fcc697816509a100c63268033075a00c481080b720063b647b480d107ea3c147fe8331064e3fe47f9817b00de04c423a86b50de21be431040d1875a215442e88c1117a10d421e900d0a3e14b40b5901a816f193432c8443177e076406c901a806302dc801865929c2110c28f8f69128a0ce401840b7875a18042ff83cb0a7e22d445d8c2101a223a44838331064e325c2f18ff91fe6406c3c38b1d027a1342058c0950052000c06780f31e3e0eb47e482db0162403435480b700de400c7fc83311e0a217445e83cb20421e9cb3e8fd713ee409c3ad899f1a5a402205bc3ad019e03cc55b86591b7e223c7688c3120121e7c3d387971802409c9db855b28f6004400a8a75016e322a058c60501f60264247849111aa400c810885f297a25140ec409580520afc16080b1075a3f247fe8095021e3b44016893f10aa20044608099201a09d433a9008812b02c41d6809509dd02c61608095057e024c2ff80b11d2601bc277836907560dc432f8f0504f62154460809906ba3b74a5f8b0d1d962ecc0f28b528163025415f85ff0162043c0d8834705823a4c273806f297e06e446c41b18bfe0afc04a80b109ce0b04a5d806f037252fc22288d88163032416082bf005217fc1b481ed066e02c41d1824d0ca20e9413e802d04662154460809906ba1aa4b51897910e20fca058c029058207b419b82bf06d2032404a85ff04fe342442a885d10b623044748909124202641ae86a92d4621c40588a1100de06e41f940b18c0217fc28f8c97068a5a3428383910f12179c4b481b106ee34a41de4095857e00a404a86f701623f248138e930582400c7fe803b127e215440088c10132403413a8c73201102c615f809509ce52fc74986830df21bdc37880cf015e07a43d886030bfe0b0435d86b50d7a02c443882a5160a370c74c8d171ad20b8c62a81171be10a96067801b0b461c9410d877b0cf206745a380cf2a7e045c0fa81f71ee653dc2be859f098d02c606786010bfe2c2468d82e31bea045c18682ea812b0eb474983ab057e0da437080290bfe0b040f6803b066e24fc42a88c101320d7476e86d1297e007ca8d8332805300a47ad82bf1fda0d0c0148f5b20563a4c86382a51e16193c13e866505fe438c42a82751182026487b40298d060e7c87b82a51e160d0c04a8fed00065a4c87183fb218e196401480b118020f7c89243fb873e43dc1a180951fda5a4c87182a51e16193c3434095873e43dc1528f0b068602543288d2d224a438c6228c72812b02541cf90f7054a3c2c01490c70c9e1a241528f0b068637347c284ad1f8a005c8628279224900a61cf90f7054a3c2c01483430c0a180c2ff93bf177a53846df8011002a01ec28f90e319163f44211805307f6100c88985b3016e19740c18c6f1e8d100e641812510090fee1a18dbf21c62ef403d82a51e1617fc25e84a522250e7e3008403218e2ef4a70807b0a3e1a0c248911f177e444c641884d11da428446782bd0ced0a963478343054a0e7c89283fb21ee2adc863803b057e) (q (ReplayFast.packedGroup 6 0x155c2a8821a83871814300860327a239c20d7c70f274a14643a8817909ce12b42bd414d895a34e201ac029006a0ef489b814c82ff09342c441658aa21c34493414d806210c40b28682806b00a401a83450e1a05342a48c02829b008c01884310c0217fc0b283910a8206bc0a685e4806b008c0188035005214bc64188071176195c0bf87a10d06123c1ae967d003e0b8c1d1417f806214bc64188ed120a10c401186010bfe0594647839082ef4f4439a839512ca1c2c3fd81770da21412095d3b7003e0054223888e8177324c5aa4097895a139a018c6030bfe38ac04b80311efa008c2ff812b02fe02ec85d417f8256025c0188f7d0c02180c2ff8c351c6205fc28f8501216a320c47588f70b2616440a188c882ff17fc0148031012e3df40118c35035a1e94843412b812e00c47be86010bfe04ac71885eb1c4200a42938d2b216904ae04b85f30052181430085ff1c6238645188cef0332195c11087d4806300c404b80290c0a180430185ff0cb604ac0e185bf054a38c470c8e2b146233bc0cc87d502fe077422c8b58854b36fc09585bf0be600a432d86010c0617fc21f8e3112ce38aa0e1c097005210bc7cc80290cb6590477e89ef038504ae0958022841b14dc0e2412b8052196cb2086010c0610bc21f88d313de147c00980bd041a3b247cc8f9502563dbc38794a10626086eb0593d11c5104ae30286010256214449488ed1f06233c6df8f89092210d2106c1af1dfa070e4739106817b17fc61a4031812e00c41d540bb835e30d2018c3bd005200c41c880bb074a239c47883448177154c0144031877a008c29b80bb074a21bc1d180bd10aa00c205ec02911d2320c226834481770ef429b80290bfe060c47383450a9a2f1204bc0290436008c04b80bb0c0a17fc70c40bb8052155c10686010c0617fc25684b50cae1e847188a311c5617ec7bd8459038615c42de4097804600a432b88ef0066025c37086f70ae61ad448c90c10956400c324865d210a2f1a04bc029041a23bc85d86050bfe025c85684ad1c31025e30085ff012e124421a88d5104a02f405d9087057a3f4c801888105ce38da106c029041a092e47790a6841b00a4106821b91de0eaa106c02903da0834329824104361bdc85686a92cfa38143c987a30f3201542ad8e5509be298c25785948483034433a8fb514923b82106c1ed218231cc465885f0419086e01488c5119e232c42f86050c02025c21a809908ee12447e9861721760af40b6908708fe40da106c8e5218107b6477802883b331cc33a8f02804700a40f68f11004623bc79a40238436092c79d820d00463d240ec843103da3c441b380290c0a18043018245116a2304474885109ee13e479286230016391467f84772c164f447a084ad1ce1086e1258f3b041a3d3c0ec821a841b07b478880291cea155c0118f4903b2181430086030c9e00ec21d88b5118223a442884f709f23c94311800b1c8a11dc39b80910ef2573c1068f40804700a40f68f110aa207641258f3b0c0217fc011964b0122009c0d3864f087622d445d88c1120e09047a785e70f0e1cda0ecc1d90051092e014824b03b3147c299852303b23d3a125c24b100222d4122424b83da3c44068867518e63c547618dc11ea909060f68f1106ce00a481d870d102215bc12585a91e82026478d86570f42173437c961284671c1c09584fe83db07b41528f5483db09047a086a903da147c19688b511d2320c7a482331e6a0d9c0588f3b095a3e1423e80170a02117a152c32d117623e41528f4f04663cd41b386030bfe1bdc4f3806f030a3caa196c2331e6a07b417fc51f04890a961198f35007207b428f82a500510b8e323843a848308cc79a803903da147c01482411e9e0a9624b85491eaa3d243238c6b190509061198f35091a1a0a119c1ed0052153432d8f492c82239c761421b86ce18147038e15091a12b47a041ed84363d3c29b81ec843700a410d842f1e69086e29d81ec816302c449d41ed8bfe38820eccd2b1e91071630185ff030631bc33a409f80be017421b40958142027c04a41b1805e00e4764405b8c0a180c2ff859311ea23e440088bb00b5053648388bb289d03ee30285ff0a26140473740d18c0a180c56540b78a9e24f204acfd3013242b202dc44b08a100c65e383ac805300a404a8031016e06c402d86a91b7e4efc0088c8b002a538432c81e911c1016e05b865900520254b208bbd29c2147c02d8f111d863d044a2833910aa217446088e91066026464b8f1b1e920af42a38f2f1e9e060c0a6405b816e00a401894e10a3e2ef432c964100b63bb407d8f8880b702dc014803129c24efc34186592c821244068805b1dee151c77e40d181f21a0c2488bbd29c2147c0e281d90a8e03447cc41d99f2a0346326827d067203420e2c0970c0a180464b88f311da217c46784770c2e09f44af41b186ce1964a708443156e147c1de83a501f70ce407c864d04fa03460c18240816f025406880b707461a0c0b2801f041502de06880b7012a0d9c1d580290c9607141ae80fb06e218043ad868302ca07640d8834483b31bfc0a741c5891e10d446689428363169c71a40d181a2071407d80b7006206c4236907c8363034401880b704f63afa068c1c5036203ec05b803100524304831875b03b20af47e9803301a2053c25388550c461bfc81b886b28aa) (ReplayFast.packedGroup 6 0x108445a886111d213e411981211ede508c19e834d02b9002e0048f950a4600147c18029019e3da404e846d1f3d002600280290e3a1eec3d886030bfe00bc3278087012a061c04f86530062091445a88bb118223a447c85910ec6252c035893301e6033c05880090882434a004c00501261ef430286010f62180c27c84f700160024311837f08ee402480686eb095a386a058c0cf0052194c0028441061501ae0188245116a23a44608029013e194c0118043000a18143008603003601ac1a2830b09f213dc119866d0016048431186fd06ee219c9fa8477095639145cb835c80d7006c014809f0ca6008c02180050c0217fc12288b511d202c4869866d00d61cb40d08e308163180430184f909ee048437e802300524fdc0ef94b8813f00bc0118043005218143008603221a148cb37824510ce22d446088e909f213dc119800b0242188c82a93f527ee11dc722860b173243c204ac02f012a027c011824d021e0e8a04fc0cf000a00a47818ee7013b194c2204095800a02547818ee7013319b400f8b8e80d7005c0354095800a568c0318095061501ae00d94f700d6006402181bf0392170204ac02327ba027404f95a2810f00ec011805b068a020428f8533220e075425940818c0617fc8a4824480b7180c2ff85230b26180430188f511f223a445d84f70c3210ea017c02f0046010c100805b068a148c030c46d0759016e9ed8022809711b4804402f804600a43008603005e3bdc2918245116a23a427c82330242012c76b402f806200ba025ca1b1c8a0774a11402f8c8e00bc21d8c43117d00c601180290a460252002c603000a06bc030804b03b2200445a80311dee443421082850d1900c602d808700521c34601804b00c206c40d781d9100222d40408647006210ea040c04b035e0202043c04b00c206c40d781d9100222d4014851f0a9210ec32380819f3e3c0c106911880b700a40408022809706bc002802300521814301803d00b6021c88683a31f3e043c2a8813300360264228804b1ca2009204cc1af0046021c02d8f9f000a44340308801116a091448f85332231021e0308c73100222d402d8005004600a40438f95048a0256299966f220d021e0308c73100222d417f80290e1a01846398801116a016c12285331852300c7cc405b80c214ec05881af0c9e091402d88b5030a200483e80d113263f0a030c1af02ca00140118029216a0eac8608c73118a233c0308549017242b404c82bf1fa501860b28029000a42d401190bb00c23b841068f7d0103010cb25406182ca0eac0d790c118e623144678023012a001485a810f003602740308f7d013e1f9a030c165000a42d40d790c118e6231c47c8023118a233c04a80611f6a192401b812680c30eac011810f007a180c2ff808100c23df429b8593030a021c1479062835f00a407dc01f017b18f40f2408182661904a7b4035805a261a002c005004600a405e851f0a42149c01a80fb0466020447783c9217502f60028023017a23ac43f80d101f605941d58f7d1f6a0714770803d021e11ba0b2c0290cb64f2c01140fb91d621fc002802911de31cc12090c0817b001430286010c06320c11984f909ee0024090861f0dfa115c46588c7101e23e401180290c0617fc2c880bd01f63df47b7865b29763e7cb2087611d923dd4a118eaf067a05764418f5e81f700a42ac9037274a077472240bd8046286c01ac023005210947be40058c0a18043018523017a13e427b8005006902f6302860311d6201c43f88bb089e114430a844a8103008c0148377063e0e4201ac0090c32378422840318a7614cc7cc40238c0217fc71885ff1c1a02f401185ff016a00c40678aea806300d427380bd0bfe2e8c07d80230062123c0408f89028a050c15140fb81f600a423c8e04817b057405e40fb82ba17fc07d81af02ca30d20d7c0cf0bfe2baa0b2c023029b02d434140fb82ba17fc61a80fb02ca1a0c0188023005212640a6909908f22f6207dc15d010200c401186050bfe31247248bb901f612640a28f9882cb020401181ad03663e6207dc081006210c430285ff01f61574737415d806a02040ae802903c61e8c0b285732b69059665a84ef13a22daa0aec6010bfe38c401480350bd651a43d085ae810300d4273815d010205940a680290f423dec2fd8bc311c2075c02a865711e216f422c835882cb17fc421815d9786020401486030bfe155c2a8814d0b6a16dc3e581fd107a396a0a6c0310046123c24c90ec810306bc0a680350052195c35481650aa20204067801b11c2025c1fc4081805200d4354821b0cae00c421886010c06516403787a30f26298c02a84af05fa168c71480290f46180c2ff960b02ba07cc20f8d771b36370c0408df082cb00a401a86a90436195c0d781c30e1a146440881650b6216cc02a85a3095e1b1486f822b00220c6432141c3805200d435481c30437195c3cc86f90d81070e01a8029035e086c25788e10d52195c0e187a30f2601542d141c3806a00a435486570385086e354865714c6070e2d786c0835f180c2ff8e2b006a06bc25684af0052155c66387c30bd106be2738034829b00d401493a5029a00a469386050c0606bc9e88e16835f00a469386030bfe12b469c8e2a829b00d401493a51c8a180430181af2c16070c0a68e28835f00a49d28e45035e077601486010c06))) (q (ReplayFast.packedGroup 6 0x194400f8191016e01ba0c8c1910a9e2dba0c8c651003e07840c892df259214cc95780fb213a4b8a0f0c269291203120c8c54b03224b8ca5e81e1255e0cc451941e1803e52f43288e01259206941da84e91c4a36dc38a41918e1a152c60141418282064467941df874215fa0c0c283030247ea0c8c141142e0c949508185807206420c0d2af14fa4b22000d2a1063a048c0a0826922c6060400092c90c9e28d4b2b400186ca0a7c000925101ef19bc07b400186ca08f414b92a1067e08f418e8365024609a414c803710c64b8c000963b0a9a4b7462c94390609000619f831d024605049648f2110aa2174430811f10660c0c30f824f146a061400041dd80763eea0ecc0d728ea09120e2caf1150e2bac55c8ad515de1c8410b400d819e04ac3d3820900aa1e8435b86bf041607142b6837916e63e2c00689a51622356a0e2c74b16e504ae0e283190f4e0824341812b0d7a1e848a985cb1f520f4c5258e3d11fe38e20e2c1c502561af43d083bb0b8e1c8c0e192ae838b1af427741c395de38f41778dda82571e743ca8651025506ce2d19156827f04fc5cd41b1850e00820d7c4e3020e0ada0d0c1b9149a0db20c5c01f13f503de32a80f682df4aa456c8e2482d7107c20b87c51329059e32980f682cb07040e5820e82bb01048b141578c6218a407b412b8ab603da094c66d01ed02ee37b80bb0caa234c00a81290b421bdca5d87d90cd616ec0fc41298dee371a03ec0371db601f204ec41b1952027466141278e9e32e466485db196d0446319831482130cc426640ff8ca20a7a07bc01f0d2503d61bc818a805f063401788a1075d025e2488a0880c3018407a9219012e1bdc1054097a3e2025c89f80f700f609f490f829f1b7503de07b9213085e018207bd1f101fe025c07b913e81ff487c8f8810901fe46540308683091e485c3548e0508da03d490c80610862147c0b58988821303fc8ca8097227e03d490c86e1183a47c434180f90516123c52792171b9a485207fc09701fe487c08486e1183a47c414f826b057e1aec45192148213025c89f80ff243e0a1432782c100aa03d490c91f1053e10e48ef82bf09de03cc088810904e64fec15b8e09242903fe04b913f23e203de13e80f524321bdc0308ebf0a3e51a45b8406180c2465490e91f101ee487c13f80ff2426126426040ff80c246548f880f7243e2f1c42a8801243a4efc3418011092203fc90b40f7a3e201848ca921d01ea486404b86510dee03dc9df94e10d06004424892171fa2223c25885c517662e3c319866f12de0a5c16e40f7812e44fc8f88061232a03dc90e40ff812e44fc07a92191b7e3f446cf921481ef03dc24c921280c33a4c909921d01ea48648f88683091a485c13a8edd0d52485424e80ff243e34bc15f8bb300c103fe04b913f23e22dfc3238f531196217c33940f581ea484c32c80ff232a03d49e5921281ff03fc04b913e81ff03fc90f91f100e203d4909827d024e193403d812b242e248c24e849f242a2f7414b8c80824f47c413e80ff243e132405782cd003603d490984f50a6248540b3921681ff03d490984c90cfa03fc8f840f581ea465421891f1012e44fc13e87ed1d7e121c2499217243a1aa4b468e6a81eb125434140978252486455b9213024e487c07a80cf021e47c48ca86830932123c90e92170d52025c702921500f61d643ee4129956e484c3418495090e47c48ca9217058200f415f8edd01423ee403040f581ea2adc9098127243e1b8404791f116a61a0c8ca8495091e486490b809704d64852093c24d003e03d200ec01d16f5046e7fa835a81ff487c90c80ff051601c44f5829f152903de168921281eb13bc2e3921881e3003c9df40d5956a2a0c55f83f715850346592825901ed02fe1b28a1503cd02e6112954f00aa02fc0f1815703c102c600194d4813f1744a5c409d8baa32fa032c06501e1025602e84c68127007c067816e810f1314102857a81030b140ce404981960122035c3b10766128a030d4bf0339016e9cf83c2807300e41f296708073016c01c8731228500e601c870f0e720f94722836e80b74f441f293c88097262c20940398e1e0f9418a80131b7900c64d38262800b001407a402f800a07c2014cb69053d008e08d80e50d59002e99c832725e900262e98e3b186a177c7104005800a00c4011802f1e0619b401486530012002c29d89e50d3100c60118009001614ec018818308da3b42018c009001614ec01c86030bfe4524171402380620024005853b004601841d14023804610a40024031800a018c011803d049a0222002c005005e3b9c004800b0a7602040c29069034a012c86e402f8012002c29d81830101002e00280230052002cb0c90a68017008c0b283ab001610a4770400b82ca002c860866d205e0eaa005c5f50052059400488e7216a1c340c186030bfe217447d85930a3e14dc60190ba8013008c0148009001658647be400b8012002c01181c9005e00a2005c00900460354014800b005f23bc1d5830d0045002e0058023008600a430285ff03a6075402a84332c96183c0f690b5075642ec25a85211cdd002e002824b0051002600486010bfe23840948e308013001401180091f06002c4da80091f2a00147c18029005e3e7c329866d0d3209a44c1402f80123b240d88f950a46016c01781871ee900be01486010c06) (q (ReplayFast.packedGroup 6 0x11ac0ce411f84d2011c014806f020a00fc3fd801f296e399207ac38f111500a601f8043023e00a4092876d01ea04640948afd2ac2288a094c03f024a1db40148bb31b12047c15a40f5899200fc092876d00522ecc6c4811f14b20f74686809e805300fc02180290232047c092876d01ea2a52092c03f0247047c0914029823e00fc1bc81230eda049435d802912c5049601f811f02461db40828015001e04940148091025206240ce8e97060e455a094c45d22ae05e4592845907d6228a092cc1d0df21bc435e86b509f61d946448b3318ee328c4278ca0824719440a341058246049472786bd020a0e543fd8117045e01cc25484c90d0617647d4823f07ba2a046854125808e01bc082c03f020a048e0078397007e222c5db876c8053011c01480ff80de3622014c029007e06244eb819c805300fc023806f01fe00a208fc03f020b0a7c0c582968077042422d4033807600cc8e440d7929e1ab2066c6d30d9e1b4416590de80170424005406b80d615aa062c04f0735027e14084ee812b033c037800c80e71fec35e8598809f01cc027407d8992033c3f480e51139013e7d480c500fa099402781ab012a0e3c71c8c3514f6065c0a183d907ba38c416d80cd19d6031c70f40959f52027c0628265009e033c1b28e39186a088c1ec8094818b013c0d58e3a813f027c0d580cf1c7d027e0968265009e033c04f83d918bd027e0278229019e027c1ee841d05b62ed43e080c7019a219c70f83be813f01f4062809f019e383a062c0cf186d027e06785e11b62050c10880cf0ed60f44422895928c238f204ac7e50e42027c61f86e50f66025204fc7210f721ed441887e2812b24c43c5407d9746013e41f804f00fa0b6c1f4863480fb032431a404f8356013c039807f07ba0b6c057809500fa2ea204ac1051f8101fe0288b8080fb3e5c5d3407389920fc2028c58f1b65013e0d580cf009e3f042c788411da5013e5d4813f1da501360c6959c8073371ca5c402f8cc61352015c0cd065e37ba003c0630129000600092e300ae196c00380b7013e02dc8fd800125c6015c017854d25ba049428f802b25c2192402680392cad013605980b723f6060c0ae403980560312017c0b30082001c059802b00024b8c02b865b016e47ec72b802f25be14dc63c8039142d00be01592e122c602dc8fd81831cae001c324800125c6015c32d828d27064afc50b91a700fa3cfc0d68072800f02cc01592e100024b8c02b865b016e47ec80892a102460c940289251045a04f409491631cae035c0c1867f167a149c1fe885510ba4b74968886b023e206c9c1870d0cf22c8c9d5883500fe469c25582c5067a001c027804d042606b434f82a906020c0c3b7802e82534a84094813d8166147c02080d780564b8405b91fb22c6395c8204051a54202dc8fd832500564b8401b82712806217440d80511302458a059c0d704d200ac970800125c6015c32d80b723f600dc324813d22c602cc0c192bf142e500c42e881b106a01fc0399383094104f606b812980024b8cb1f80568167035c134802b25c2000497180570cb602dc8fd9163030600e495080b30a6e149c96f838125b900e638780390e75035e134802b25c2000497180570cb602dc8fd851f0a9a4b74092805122c6060c32480b32cae4a8404fca1700a700e48ba405180024b8c8c28056805702dc8fd805710de458c0158051255e00049718aa1069e586c42e8833060a27bc96e405180ae014406b805710de458c0288c8125a2014c05b91fb03060504274807c80a302dc8fd805710de458c0c1814104d20a44928805100f9015e02b80b7146a47ec0a08ade80af02dc0c092c9146a015c4c984d11d7d015e05b92c9146a015c72b8ebe80af02dc8fd9163030628d4964800125c6261402b92512542027c9578aa11eb9027e387822d0ca60a4404f9488800302dc8fd83390c9a0004964812902da05fc8b184e9030604f20bfc41102d904f619489db254204f496e416d80024b2405b854523f504a600092c9016e47ec29e92af213a02dc8fd92af0a7a000496483391eba10448b14001800221bc9708759016e3cc48fd40018c9a02dc8fd83390e3a458c0c18129255e0d3c1a0875d1662216c1f68001113208e4a054129816e458c38e83b9016e47ecb5992e10522035e00f8606816f2ef401a80c5016e3afc96440c584d2010472b40b7816e3804964852325ba14cc47892de816f02dc9718535297a4b7a05bc51f14c100d605b92dd006a148c29080d7259100d605b92dd006a4b7c06292af025205b497186ff0c9a1d740c8872b22c6250443788bd048a4b220b6c03525be03149578129016e4b740b692a1030a4b240ec92d11eba05fc8b14185806a4b7c2ab8653127905b601a816d25bd04a6198831b06564b8c95092bf0ca6155c14640d7ad2e4b7a062c03525be52f41ba4035ad424b2406281a50546077406296a12592193c05b92dd22c6091445f885f01ae4afc19092a10a2a00d492840d7916a23a432981852542035c09492d0818b5a8496480c5069e3afa062d2af03ba194c05b92dd007e077c18d832b25424afc098870f274a397c167833d27a226446729251018a15a496841df849a5a8496480b725ba16fc0ef852883bb5a8496480b725ba4b8c0f092af06621d740ee41e1ad420dd20c8c64d06621d74b22808a816f) (ReplayFast.packedGroup 6 0x3f5c1d080bd0e023624160811e803b0494086804100020a54149868310de0934328820b0206009c00e8d9c804f2ecc013410d849a171a083c3c5128e549412a4057820e0434374813700ad035e31c8309057102362958d3f0b0100fe01f808d09da155205cc6712b4613b44bd40b3976a34f46068ac12a5a360a04fc1b90082540a04ec1650aa9026e55b834680ef04ac3d440698c360cc403b405580860c6402a85db1945015664c804300d201542df809d0332089c3cd809b006a294ca2e409b87d20e9a034c043013a026c3b280688137328c2ea8a0118fa01546468a9b043e25cc1c4868480d3189444a40559686027409380430b7e1754034819900a901a60678afd198a274c0cc822501921c6c1c181930716323405980d713ae31c202ac3c50bf9010e64e85d7163100d60e481bf017201a40e98055006a010c3d7812c806b00d404d80b90522072414785671bda0e5201ac03503a655040e9809e817300d40e980b9022e027a05cc0c30192026c01a81d300aa072402180b9085210cc27e8e670c1d02e609e804301720e5209ec0c30192026c01a81d300aa07540e480432a9e1ebc1d083950e8e13f427240b9ac92365a04dc0c9097e13bc01ac13d03a6015405c8035188101961538000806b00d404d82910086074c0e481d5027a553c20e87c50fe20c641c7954100aa013c0ab8dc700722df43bf96e90282162c9c780648283074c02a81bf039210cc5d582528173030c219409b83a607240ea813d037e010c04d851b0172022204dc035027a177414d40658e2e0f8201ac1d30392075409e954f00aa010c0208141028a026c3df80e90e7a10cc0328035028e221c63b8d47046a225201ac035027a074c02a8145008607240ea954f0e7a03a4a9f938e828f0e5c382825a806b074c02a80430392075409e954f028a1cf43df809b086605040a38d47046a55041538034828f074c02a813d028a026c21983971ab61c146ba4145839206fc107913d072d05060e481bf03a6010c0a0820f00aa0e5c06185ec828304f42a881d300aa010c04d8433048504f6021812dac92080c8a181d30086200c4ef41298a6a14949b9404d879a0132092c24d09dd048e35e85768047132401141219706109a03dc63700f5038e027815081af0b9420540d3914e12e203dc62715ad01de03d8077063a186a05bcbe118ed02ce436851c8153013c66040a189de000203cc7a317f5015e020805706ca09343b380a1036201e2050c365049a1d9c0868083020e0adc37440798182015c1b28079057606e40f3805680f301e4020805706ca09343b3803d053220a405085ed06be1f4c3e1900f021e02a40ce80b28153043c06b40a1821e010402b83650042093414c882900f2020c1338dab049a0d945b98fb712ca1ab4316945680f3010402b8365049a1d9c086810701c605ac5b94021807a0284304824d020e020c087810d016e1d9c14c8025004202a45f4880b024201e40b980ea815320a40548e69277902a606986310c72244c52d80a881a700942408eb9129e05c406940b7821a08c40d7405780ae182402080b7021e0fc2090c2bb184d02de086810f0106041c12680f3014209a401e8767004a06bc0108121026e048c092812913f202da094c0611a063bbc42c887902521b8c9918f9d1d7d04a617b82f5058a0aba05bc0611a063bbc42b892510ba20cc42a88e91cd602dc366861126464bbc98f86e32c9e161c3454125ac32186c7d4412384d2347c0b796190cd1047e2fc8a9282130b0427040579f0e043c126805700823a4c00181090d06047c7309322823f0a3c0278c4d0339042602b824d02464ad205bc0b71d7d015e7c38e93008209a40848057023e048c95484870fd9048e0678276823f0104749810900ae04340418107019e19f434186e3090e122448c86e90a1209dc0678c37174a4c8403082c1001a0514503828107ad015e087826900ae047c366931d0a3e056c05b411f851e013c0ce82bf1899042608780cf021209dc9944109821a01040418107019e3a4c084822d051e4ab498d86e308da2e9461b86e9028a142403041098082033c33e8277053103d60278394816f14ec0304027acfa040a00ac0150022003c01380298f5e20da013c02701ea011c037817b0d5e1ad405b8029007e007c2fd80090c5e36d475f92ca816f033c0148043002a007c05b94dd0b961a0c08280b5047e46a2082d1570da2152c2fb84b70ff6036205bc02909ce029c05b40f5804e00a4023804300de05ec35789cb2b6a1cdc38485730aae05dc1c64027807e048c00880270086011c01f802901ea247414f8c77005200fc0218c95020a02dc08c8cca820b00a40238043020a20bc198832b154e150c3d185570b5e401a082c047005200fc0138015002600447c286a91fa2322c24e84af148e0cc418d8237065621544878801020a45a48ad865704364f5c3104105820a4b147a992cc820b3afc28f810525d61e8c10d85c8820b3d4c13c92d30f46086c40940f5923a457495492b50b2e1fb442a8da9141a20047c28fd11b3e4aaa022c10912e900a60928029008e01bc0148105022e024428f838f01ea132401f80470086004435786f7276a3e1434182b508aa11b402240f58052041408f80f5024b011c014806f020a00fc00f819d0dbe0e6a08fc047005201bc01f811f003e)))) (q (q (ReplayFast.packedGroup 6 0xbbc6114029800e0a7a012c2ad0f05005e391803b1ab5004e3e18fbc802306341bd821507a605a417d834b081a1eac3d6889f009900263388f50800f001c273800700de002408b801f00222adc02d8d6707290046003806f00d6002402980bd014e004c34187c5003e11a400881170d6a0c643708365006606741628bc908ca041c4d685ab021a21dc15e8c1327ce094453d4013802201bc0048117063201ac00f86e11d260b040868107033900460038bdd00de002418c80cf00d6004415f82bd002e13f4ad1846112ca139c05384ba8023001c5ee806f0012045c067806b072a13f406980630ce213845e08d5307c60442003c06f019e001c0048035002e017c368801b058600440188028802301bc03580cf000e00540048035002e022427e805d0df21b4408b801b0cf21a743ba8565018a0aca003c05f00de0024067801b00d6017400884ad00263a4c15f80cb018610a4a5f8007004a13f44a486790d3a14443ba401380be0044009806f0012045c55b80c529c1004e0378009022e033c035805d0da2019c37c805f002205ec00d86b5002e17c4009811f0f9607448c8804880cf01bc06780170012017c0448011022e031441b405f8582017a008c06f019e002408b801b0022019c0fa94830725004603786b500121b44067805d0df2045c0bd801b0022032c0f181db098e37541f3406782f601bc46986b5019e006c02e86f9070e0024368806b003e045c18c859900ce1dd41ca874b1385019e2cd808c800f03b400c86d1000e0424263405f906e01ac0378009002e017437c817b0d6a0af402f83e30da20c64067801b00e62adc0338b3b0b32132a039c06f0da2005c15e94bf00ba1be403584fd06aa00241f18117063201cc0bd806f019e006c0358599072a09641b185650ee901ce0378009022e1a9c25b405fa97e0f8c3688319019e006c00a95a303ae07040e584fd06aa017c0aa87af01d202b41a9847b289209b202fc15f1c965924307863f096a1e14439915680bb01748ab806f019e006c02f877502f2237202fc06b00ba01bc00f807b22ad017603786d1003e546c1ca401780ce01bc035801704ae13f200bc01700120c6403780cf003601ac00f828f00ba017c031816301e2019c1c7817b0d6a10043a58c5d0cf6035c38c8777058602740e3856280cf00244a9806e8013019c004801502b204cc25b4067801201bc067817b0d6a1af400d806b003e1fec0488053020a002400a806f00d602440ac81330ff6014c368807302f60d8a029c4e7014e160c00040098012019c0298ab700ea000405a8395018a4ed203ac06b00de0d9435e8074818b01bc03584fd019e006c00f869d0cf21dd47a885031291014e033806f0d7a01ac1b2807500d6019c004851f00de1af40bd8269000202d44068153057a42fc516805305d502d6037801f01c2546a03ac01f0d06081c067880d033a136c3f081c5047e01d47ec80b51aae350409d8c12816b02d46ed8dd71bba13647cb40b5881a22bc48a80b509b2184a05ace3b03d638e203acc23186a1364609406780de1bc437c86b502f6033c00d81b300ce3a4c03786f1277e004c08f806b156e13f437c86bd0b32132400480cf003601d42af85650eea09641ca8fa91a7e0f742ec407580de1bc427386f90d7a1ad40bd80cf0036007c06c406780de1be435e86f10b320baa004c06f0d7a00242d794e105d50026037806b003e033c03380090ff6546c2c186d1016900260338075001102d6267800080cf01bca7086bd00ea17ec348400980de1af400485fb019e0d9403381fb14d901d6091873680df01d40378cd300ea01bc2a680b5096d01d60628075016b3ea4037865900d60e3c4698013088603142e380cd024a02d4204856a824b01ac1c7807928460972066c4ef018b01ac00183f109ce0394a5f80c501f601bc3588cd313de0a6c2458949039d031603586b1048d01ee319825900f502de16f84d2816b1abc32c804f08861af42e384ef144e12ea035c0c500d604940378483053a03342778e57111501ae09280c509de26ac03580cd024a0a7444380c50d0609dc0378055085e145c54a406b824a033414e8887018a01ac18c868302f609dc0378a2708860e645f380b7152202d4898406b824a0334062806f03de196474988d3088601d435286ab0026000438082c3082a01ac170412b8de20002093c6f9000104961cd80c5024a052c0bd86f90d6a0a7444584d104c2023c27386bd0036045c1cb80d9024e34743bd8679276903662fb80d922ad049e5158db4824b0a7400740cd818a171c00f80a7018a171c26486d1076d02ae66580cf15f9028e1f2895c8063028c05584c6801f003c0208e40801f003c35d83b70f8a1b4c09280cd097e00c2007c6bb0d6a003c59193ab162a1a7433c951b1d41003e0208c1d0d761ad423480cf00360e6c1cb87fb2a3605d42ba86d10b3a4ecc7fa800f002e067a066c04112023072018c6d108d2033c01880cd001e390c2aa88d3192a1d7c63b8eb30335049602086bb08d2033c268839b0ff6546c08b8031019a390c00788d308aa1a0c72b8495090e27b44d6828b225d047e3e08475169e128a086d351267a09ac9a2410989fa012453440bd814e0002013cb2327561a7444893d0803b093400e82bf004e390c0844027824a043434d8001052a0a4c00e824d0632) (q (ReplayFast.packedGroup 6 0x304c2c785bf0b8620dc2318e34805f35046c380dd1bb500b601687fb0036393c003888903ea00bc00386b50d760d6c4df8360805f00b40038d0d0ff6160c26483dd005d00b60168043007a011401a802d15d6363c71c8daf007e00ea022c02d129a33b2021d55f19d900f60168d56806b2e8c016c83f005a2534aaf8035174e29dc5d48007176500d6016894d199e00d49c7883f005a557c028821d02d20dac2c78aef000a30e418c8a7f0ed60f3c4818682800b050c1e68004806b00d40169573148a00fc6ab803d174500fe18c8a7a807b2bac6c78daf1c7200ee0d48c34806b00b4ab98a45006a09bc0174035806a163c5774035805a2914ab98b9f09ba00be0038bb31b121762016cced293a163c4be4029958e2bbc55c8acf01ba2bc2009cb87174a0bbc537400d802a00340388119001a0054017800d00e20054a81800d002a033c079801300521a6c9a88c01268a0004140800301de0672014c00d00e211140144013805a004c14080c901b60672009c015001a0324016807121860a040ce8b5106462442006c015001a004c55b8033002a00347498012801b00d40068682804304dc010400d801a00de020800700ad00360038411049a003401b80152096000400186a91cc6287c0ce94d5297e263c57f4037849a10440068aab002a00dc00080b10339003600a80010862033c0db8103135a000c00685a50076195c57b83310d9500ee090819d1d123afa01bc015143e3364731863121a900d600a864f01e6001ca819171069e06e48bb8001080e214c42c887901020bc2019c015023100b60008015800e00d400a8651019e2e2200ac007006a132400a80c905820a7c4fb8281055600d4003829f05ad005601b801506f200d43404015800600d401688db002900b641b851f000e00b401a80f30095005601b8007006600ec5998c9d1d6a01842c280150aaa387c64d93e304bd00ee00389f6806f00d40144033844a00d408a402d805a013c01a8385006627bc666403381ea00b601a80bb07dd005e009802d006e005c00388ef01ee1c8a00bc017000e5a8414f8ca0802f00cca5e8993007e0a4c47793792666005c9bb86490782069c0e98319017e4764447809726e100ce4c9871d10de00cc4c9886f008600ec38e883b002e00f409440438c3e1bfc4c6833110764cb201dc64513261c740a78043007620ec098804512be4fd48db40458c8a216c42b8921124a1c9c791868b0f0e4c9c370888f05b1010e32296451a1100de016801311de5a840038036807b011c0b040378e460a646504033a6f24cc43918938805f09f4000402d84d20104003834e8027004c04c802f005a003c003931d0d7a004c14c96ab0d3a4f8c0de85cf12724d92017c02d000e4c7437093630026000416280ef14060af48e482f3267900b69b18013000200b4162802f2392001c98e80ef05120af499e8195080e0cac429885b10b2229443c82f100661e1c0a683da80670ab41958407187603fc6a0402f805a280c009402d800e00b400982992d561a740178007005a0a640198007263a010c000933d06562a4a019c007263a004c021800115260cc4197936524661e8c4e58948805f00bc1ee817c805f001c00982992d561a749f18bdd04b20a7c031931d0086006c99e84e10f220cac9ef80d709be0132016d363002600042158b2322fa49bc003931d032a00b40dd40138066007c0198007002600bc021800112aa2ecc67a4033800e4c74009802f008600049b1800f05122b7454a4013805e0004009801f040e0672009c013005e067400040138026001c98e4013805e010c000801307ba0db41b2802f1072010c0324013a6b2004c9b1866306ca2ecc0198269005e010c000933d0832105c1b687c303ea5144195898d037a173a009c365006600bc9ac8001132249bc3338059006e106420b8013034100de022899124de0d946c48bb304d2010c00083dd006e02e49194037865e00dc059824905ce0b1c06a403380524d648be8269000e012498e402f806609a401782c526b2010c003931d00b6114c01e8671008a0a4c2dc926f057608ec99e886110aa214a02dd31d04d245f414f8049805a447402440338002001c98e827b005e4c7400082c1057e4cf440f8a40805f001c0178001263a09ec8e48043006645f407c8a9480670104017c001263a09ec01991c926b2016c9b18761005d016e000827b058a010c022823710aa21644308879047649bc149825122fa03e455982f0808b1934022402fa6b200bc9b140438002016c021805d049a001c98e829929f6067202ec007008645f414f82970cde059c98e9365030e1d745d3405781920934041876700ad010e000890d0d060324020917d04fa010c9b0805b05820254488933c80b7016c027809e80b706ac13280f304d2541c02781b919821f0402d824d032a1d9c16082bd2392287c66c8caf25363bfc06f89b116160c5a02dc04f00a7540c0dc404d8b9e356a024c08b008b03ec9b24035806a01040018007010a4efc089810b008a0124278819c808b013401a824d0082001c4d28085277e044c0858d5b009201145ba404d806a09340208007013609a495b92a90a723afa022c035049a010400389a51ab61d9c04180850216044c14c8669008a0d5c2c640499f6e362428682ea806b033c634810f0f460b6a018cc37150e) (ReplayFast.packedGroup 5 0x26264800880230cac19a806080132adc004400f8ac2001ca2683ff00550026003833b001d001600482808007001400182690022067402780e313ed00460028015000609a40209051121a031c060800d014e562ca5f84c32b9203ac23982b1282e29a43a8850f0af1000e0028003000a0044140819d297e004a008c0050022067400986dd0161004e053800c80230014004c0a90f8a013c1148015019e003403e83e90046030405388970346039408e802109c500160088005005e00240478117000e34345d983dd0202004c00c840f22ae17bc497401981561b9a009c00f13ee13243734011800e00140048d0d111207dc15e94c0801300245128005005e222c1749152801300140178aeb193a0ba46eb4005800a00240e1914500250026016888b000e3a0417680fd2abe2b3c5d98d8915d62bc4543800905422772004cd89150e2ecc5788aeb2abe2b3ca5f938f1da62ae2002c40503120abc002800904a20044156803b05a60b541e281ff2a4100462028005055e0624004825105de070c0098587126a38b2004c00505de087c202812f03860df40c48269055e0b146c88009006a0f1c17d80dd21e638fc45688a90632001c449889b0062587c86883a900223dfc15080ef25e1002600282ef080a04bc0e1837d055e00ec00e83d51c7d0016202812f03860df489182af0032001400e8af107aa0024279802500622ba4052907a8013001c20281c3003204bc157818906fa001400e8af1001230cc1f1803112b61a0a004c0390012508a00ec00706460f943bc81f303fe0524a92874500ed001620281c3003204bc1be80290632001200cc40503120abc1288007052e00747c5401185f20bbc1b98d91224610140e182af003604bca0583d320f600ec456803506220c3c449818d21a218cc31c862b003204d40088e2d08c2297a01dc405007a00ec018403d85de0abcab98e1b07c6119433080e70f021214719868309d602dc7df403b85de3564891840503860abc15680ef03120bbc1be907b115a22ac449892d000e55dc6c8803b1c7e11243bc83e50f8a028c09c807680770df439084671c66009417c82352b1238b2002c031000a004a008d58b297e08f415090a3069100160088035000a05a40e68d86806b369c1778db080232b1c56a8011159d00be016819d003e006c36986bd000e3e2c341803b0d761ad410c91570e4a00bc53f80350f820954b16403b814e55cc01484d914f500d6341801f033a001c7c586d3005e29fc3b287c104aa240c53d402f833a29fc8ab8035007600bc53d403b974e29dc5b24035a9e60ab40ff820501de53c2017cb7322ae29fc4a3807f005e))) (q (ReplayFast.packedGroup 4 0x79a004d2a91a761fb2000c0010992002c00f8e2f001e1b44004400f814e0002004c08722ad000635e800f0df2001c00886d10016000426381f7083e234437b80cf0dc216640098017001208d48ab4017833a079c95492b5256e45744d29481116d004e0078007002203b437b80cf2b46000c3344001801e1be435480cf00221b442cc8001156e004c05f93df0ce225ec59c40138d761aa4067801b001620dc8ab81e919164f7c00780030dee002c370800722ba4ad449592aa8003000c093812b00021bdc003833b123a000c35e8ca10b322692008c4e7001f000c000400b800e004c0498013000e033c00f8b53003619e43ba869d001e38bc0058d0d053e2adc00b868316e6004200bd51302f21c449e84011800636a2007c013000e033c00d86b500161aec37886f9012619e4036869d0eea17c406885610efa25fc7d4400b803e002c00780070d3a0a62007c041000e1aec15e88a31839002e009801f0022003c9e8800a8027010400386bb0d6a009c60e4011800e024a007c01f0ae219e400386bb00161ad408d400b800e0a6415e887480133ea40038bbd00d2002400880790055002600f8431000e0024009800b002e27e2005c013078a001c55b8683123a0a7c02a800f00d252f4005400f8df21bc40074013800e4e4c47780110055) (q (ReplayFast.packedGroup 2 0x2600680cf1d02002405780c9027e297442487f3001e0044706860d05923532008c0cf1d021fcc00680c914ba04fc05784d71aae10b40da82c900c2063c0c685bf27ee38c46d781332c15003e00680cf109204fc740837b14a22d9a005c5c7014100260198005800e2adc001800d006e01041348009000a) (ReplayFast.packedGroup 0 0x4001800b000e0024002801500a5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38029 : (runProg 6 (evenMask 217) (s38029,get4 s38029 0) p38029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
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
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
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
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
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
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h18 h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h112 h118 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s38029 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3318,(R Z6362 u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z749 79),Z4458,(R Z7094 u88 88),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5103 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5751,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R Z167 u36 36),Z3557,Z6491,(R Z167 u36 36)⟩,⟨(R u18 Z984 18),(R Z4750 u76 76),(R Z7400 u88 88),(R u18 Z984 18)⟩,⟨(R Z1920 u102 102),(R (R Z5237 u36 36) u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2665,Z5838,Z2665,Z2665⟩⟩,⟨⟨Z374,Z3738,Z6643,Z374⟩,⟨(R Z1256 u17 17),Z4886,Z7587,(R Z1256 u17 17)⟩,⟨Z2110,(R (R Z5470 u36 36) u100 100),Z2110,Z2110⟩,⟨(R u49 Z2921 49),Z6018,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z579,(R Z4042 u124 124),Z6855,Z579⟩,⟨Z1409,(R (R (R Z4992 u36 36) u76 76) u100 100),Z1409,Z1409⟩,⟨(R u44 Z2245 44),(R (R Z5583 u90 90) u112 112),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3165 127),Z6134,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3375,(R Z6387 u88 88),(R u65 Z30 65)⟩,⟨(R u15 Z767 15),(R Z4538 u112 112),Z7117,(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5137,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2516 49),(R (R (R Z5770 u36 36) u100 100) u112 112),(R u49 Z2516 49),(R u49 Z2516 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3595,Z6531,(R u65 Z227 65)⟩,⟨Z1023,(R Z4799 u90 90),(R Z7494 u88 88),Z1023⟩,⟨Z1980,(R (R (R Z5275 u36 36) u100 100) u124 124),Z1980,Z1980⟩,⟨(R u49 Z2717 49),(R (R Z5864 u112 112) u124 124),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z406,Z3774,Z6700,Z406⟩,⟨(R u18 Z1293 18),(R (R Z4912 u76 76) u102 102),Z7648,(R u18 Z1293 18)⟩,⟨(R u44 Z2137 44),(R Z5505 u112 112),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2978,(R Z6048 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4106 u76 76) u112 112),(R Z6948 u88 88),(R u79 Z659 79)⟩,⟨Z1456,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1456,Z1456⟩,⟨Z2313,(R Z5649 u112 112),Z2313,Z2313⟩,⟨(R u118 Z3220 118),Z6160,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3454,Z6420,(R u65 Z65 65)⟩,⟨Z927,(R Z4610 u102 102),Z7154,Z927⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5160 u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2540 113),(R (R (R Z5788 u36 36) u100 100) u124 124),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3642,Z6559,(R u86 Z276 86)⟩,⟨(R u118 (R u86 Z1122 86) 118),(R Z4823 u90 90),(R Z7519 u88 88),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2025,Z5304,Z2025,Z2025⟩,⟨(R u118 (R Z2800 u102 102) 118),Z5954,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨Z459,Z3848,Z6737,Z459⟩,⟨Z1344,(R Z4934 u76 76),Z7694,Z1344⟩,⟨Z2154,(R (R (R Z5532 u36 36) u90 90) u100 100),Z2154,Z2154⟩,⟨(R u63 Z3019 63),Z6071,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z703,Z4186,Z6985,Z703⟩,⟨Z1497,(R Z5036 u76 76),Z1497,Z1497⟩,⟨Z2350,(R Z5691 u124 124),Z2350,Z2350⟩,⟨(R u127 Z3248 127),Z6280,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3498,Z6454,(R u65 Z117 65)⟩,⟨Z965,(R Z4730 u124 124),Z7336,Z965⟩,⟨(R Z1814 u100 100),(R (R Z5188 u112 112) u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2596 49),(R (R Z5807 u102 102) u112 112),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3690,Z6598,(R u79 Z331 79)⟩,⟨Z1189,Z4858,(R Z7549 u88 88),Z1189⟩,⟨(R Z2052 u36 36),(R Z5441 u124 124),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2859,Z5991,Z2859,Z2859⟩⟩,⟨⟨(R Z510 u90 90),Z3882,(R Z6796 u88 88),(R Z510 u90 90)⟩,⟨Z1392,(R (R Z4967 u76 76) u90 90),Z7750,Z1392⟩,⟨(R Z2186 u108 108),(R (R (R Z5555 u90 90) u102 102) u112 112),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u44 Z3091 44),Z6108,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z721,(R Z4370 u90 90),Z7057,Z721⟩,⟨Z1530,(R (R Z5054 u76 76) u124 124),Z1530,Z1530⟩,⟨Z2368,(R (R Z5721 u102 102) u112 112),Z2368,Z2368⟩,⟨Z3264,Z6326,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3325,(R Z6367 u88 88),(R u1 Z9 1)⟩,⟨(R u79 Z753 79),(R (R Z4474 u36 36) u100 100),Z7100,(R u79 Z753 79)⟩,⟨Z1627,(R Z5108 u90 90),Z1627,Z1627⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z5755 u36 36) u100 100) u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3564,Z6496,(R (R Z189 u76 76) u100 100)⟩,⟨Z988,(R Z4764 u112 112),Z7422,Z988⟩,⟨Z1926,(R (R Z5258 u36 36) u100 100),Z1926,Z1926⟩,⟨(R Z2671 u36 36),Z5846,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z383,Z3747,Z6660,Z383⟩,⟨Z1274,(R Z4894 u112 112),Z7617,Z1274⟩,⟨Z2116,(R Z5478 u102 102),Z2116,Z2116⟩,⟨(R u113 Z2940 113),Z6026,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z586,(R Z4062 u76 76),Z6866,Z586⟩,⟨Z1413,(R (R Z5003 u76 76) u102 102),Z1413,Z1413⟩,⟨(R u44 Z2254 44),Z5605,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3196,Z6139,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3395,(R Z6398 u88 88),(R u1 Z36 1)⟩,⟨(R u79 Z792 79),Z4550,Z7121,(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5146 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2526 113),(R (R Z5774 u36 36) u100 100),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3614,Z6536,(R u65 Z238 65)⟩,⟨(R (R Z1046 u17 17) u22 22),Z4806,(R Z7502 u88 88),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2001,(R Z5280 u102 102),Z2001,Z2001⟩,⟨(R u118 (R u113 Z2732 113) 118),(R (R Z5871 u112 112) u124 124),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u1 Z424 1),Z3799,Z6713,(R u1 Z424 1)⟩,⟨Z1298,(R Z4916 u76 76),Z7660,Z1298⟩,⟨Z2141,(R Z5509 u90 90),Z2141,Z2141⟩,⟨Z2987,Z6054,Z2987,Z2987⟩⟩,⟨⟨Z676,(R Z4118 u76 76),(R Z6955 u88 88),Z676⟩,⟨Z1468,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1468,Z1468⟩,⟨Z2327,(R Z5659 u112 112),Z2327,Z2327⟩,⟨Z3226,Z6236,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3460,Z6426,(R Z87 u82 82)⟩,⟨(R Z938 u17 17),Z4638,Z7171,(R Z938 u17 17)⟩,⟨Z1765,(R Z5168 u112 112),Z1765,Z1765⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z5792 u102 102) u112 112),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3649,Z6568,(R u86 Z287 86)⟩,⟨Z1141,(R Z4834 u112 112),(R Z7524 u88 88),Z1141⟩,⟨Z2030,(R Z5309 u112 112),Z2030,Z2030⟩,⟨(R u63 Z2821 63),Z5959,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z480,Z3861,Z6745,Z480⟩,⟨Z1363,(R Z4955 u76 76),Z7708,Z1363⟩,⟨Z2168,(R Z5539 u90 90),Z2168,Z2168⟩,⟨(R u127 Z3056 127),Z6079,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z708,Z4210,Z6994,Z708⟩,⟨Z1503,(R Z5041 u76 76),Z1503,Z1503⟩,⟨Z2356,(R Z5700 u124 124),Z2356,Z2356⟩,⟨(R u127 Z3252 127),(R Z6295 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3506,Z6459,(R u65 Z128 65)⟩,⟨Z970,(R Z4738 u76 76),Z7349,Z970⟩,⟨Z1873,(R Z5208 u90 90),Z1873,Z1873⟩,⟨(R u113 Z2621 113),(R (R (R Z5812 u102 102) u112 112) u124 124),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3697,Z6603,(R u79 Z341 79)⟩,⟨Z1199,(R (R Z4863 u36 36) u100 100),(R Z7563 u88 88),Z1199⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z5455 u102 102),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R Z2883 u54 54),Z5996,(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R u15 Z518 15),(R Z3976 u76 76),(R Z6805 u88 88),(R u15 Z518 15)⟩,⟨Z1396,(R (R Z4971 u76 76) u90 90),Z7758,Z1396⟩,⟨(R u44 Z2191 44),(R (R Z5562 u90 90) u112 112),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3127 63),(R Z6115 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4386 u90 90) u102 102),Z7071,(R u15 Z730 15)⟩,⟨(R u86 Z1540 86),Z5062,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2380,(R Z5730 u124 124),Z2380,Z2380⟩,⟨(R u63 Z3268 63),Z6339,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3343,(R Z6373 u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z759 15),Z4502,Z7107,(R u15 Z759 15)⟩,⟨Z1631,(R (R Z5117 u36 36) u100 100),Z1631,Z1631⟩,⟨(R u44 Z2467 44),(R (R (R (R Z5759 u36 36) u100 100) u102 102) u124 124),(R u44 Z2467 44),(R u44 Z2467 44)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3574,Z6507,(R (R Z193 u76 76) u100 100)⟩,⟨Z1005,(R Z4770 u90 90),Z7435,Z1005⟩,⟨Z1933,(R Z5266 u124 124),Z1933,Z1933⟩,⟨Z2686,(R Z5853 u112 112),Z2686,Z2686⟩⟩,⟨⟨Z394,Z3760,Z6670,Z394⟩,⟨(R Z1283 u90 90),(R Z4900 u112 112),Z7633,(R Z1283 u90 90)⟩,⟨Z2125,(R Z5486 u124 124),Z2125,Z2125⟩,⟨(R u113 Z2952 113),Z6031,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4078 u76 76),Z6882,(R u15 Z634 15)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5007 u76 76),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u44 (R Z2263 u36 36) 44),(R (R Z5614 u36 36) u100 100),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R Z3203 u54 54),Z6144,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3417,Z6406,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4574 u36 36) u100 100) u112 112),Z7127,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1712,(R (R Z5151 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u113 Z2530 113),(R (R (R Z5779 u36 36) u100 100) u112 112),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z251,Z3619,Z6543,Z251⟩,⟨(R u86 Z1053 86),Z4812,(R Z7506 u88 88),(R u86 Z1053 86)⟩,⟨Z2007,(R Z5284 u102 102),Z2007,Z2007⟩,⟨(R u113 Z2745 113),Z5890,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3827,Z6724,(R u65 Z440 65)⟩,⟨(R u18 Z1303 18),(R (R Z4923 u76 76) u90 90),Z7670,(R u18 Z1303 18)⟩,⟨Z2146,(R Z5518 u90 90),Z2146,Z2146⟩,⟨Z3008,Z6060,Z3008,Z3008⟩⟩,⟨⟨Z690,Z4142,Z6970,Z690⟩,⟨Z1478,(R (R Z5026 u76 76) u102 102),Z1478,Z1478⟩,⟨Z2338,(R (R Z5669 u36 36) u100 100),Z2338,Z2338⟩,⟨(R u63 Z3235 63),Z6248,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3465,Z6436,(R u1 Z91 1)⟩,⟨Z948,Z4682,(R Z7313 u88 88),Z948⟩,⟨(R Z1787 u36 36),Z5177,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z5796 u102 102),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R u15 Z305 15),Z3666,Z6576,(R u15 Z305 15)⟩,⟨Z1168,(R Z4840 u102 102),(R Z7532 u88 88),Z1168⟩,⟨Z2038,(R Z5419 u90 90),Z2038,Z2038⟩,⟨(R u127 Z2840 127),(R Z5975 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z484,Z3873,Z6768,Z484⟩,⟨Z1371,(R Z4959 u76 76),Z7715,Z1371⟩,⟨Z2172,(R (R (R Z5544 u36 36) u90 90) u100 100),Z2172,Z2172⟩,⟨(R u127 Z3063 127),Z6088,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z713,Z4234,Z7012,Z713⟩,⟨Z1510,(R (R Z5045 u76 76) u124 124),Z1510,Z1510⟩,⟨Z2360,(R (R (R Z5708 u36 36) u100 100) u102 102),Z2360,Z2360⟩,⟨(R u127 Z3256 127),Z6310,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z141,Z3524,Z6466,Z141⟩,⟨(R u18 Z974 18),(R (R Z4742 u76 76) u102 102),Z7359,(R u18 Z974 18)⟩,⟨Z1893,(R Z5218 u112 112),Z1893,Z1893⟩,⟨(R u113 Z2632 113),Z5823,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z349,Z3704,Z6619,Z349⟩,⟨(R Z1203 u22 22),(R (R Z4867 u36 36) u100 100),Z7569,(R Z1203 u22 22)⟩,⟨Z2083,Z5461,Z2083,Z2083⟩,⟨(R u118 Z2888 118),Z6002,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u79 Z550 79),Z3998,Z6822,(R u79 Z550 79)⟩,⟨Z1400,(R (R Z4976 u76 76) u90 90),Z7802,Z1400⟩,⟨Z2230,(R Z5569 u90 90),Z2230,Z2230⟩,⟨(R u63 Z3140 63),Z6120,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4418 u90 90),(R Z7083 u88 88),(R u15 Z741 15)⟩,⟨(R Z1549 u90 90),(R Z5071 u124 124),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z5739 u112 112),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3272 63),(R Z6350 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3353,(R Z6378 u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z763 15),(R Z4518 u102 102),Z7111,(R u15 Z763 15)⟩,⟨(R Z1654 u88 88),(R (R Z5128 u36 36) u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2511 49),(R (R (R Z5764 u36 36) u100 100) u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3585,Z6519,(R u1 Z213 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4776,Z7443,(R (R Z1018 u82 82) u88 88)⟩,⟨Z1942,(R (R Z5270 u36 36) u100 100),Z1942,Z1942⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z5859 u112 112),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨(R Z402 u88 88),Z3764,Z6691,(R Z402 u88 88)⟩,⟨Z1289,(R Z4904 u76 76),Z7642,Z1289⟩,⟨Z2133,(R Z5497 u124 124),Z2133,Z2133⟩,⟨(R u113 Z2958 113),Z6042,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4086 u76 76) u102 102),Z6894,(R u79 Z648 79)⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z5011 u76 76),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨Z2300,(R Z5634 u112 112),Z2300,Z2300⟩,⟨(R u118 Z3214 118),Z6155,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3433,Z6412,(R u1 Z44 1)⟩,⟨(R u18 (R Z888 u17 17) 18),(R (R (R Z4584 u36 36) u100 100) u124 124),Z7136,(R u18 (R Z888 u17 17) 18)⟩,⟨(R Z1735 u36 36),(R (R (R Z5155 u36 36) u100 100) u124 124),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2534 113),(R (R (R (R Z5784 u36 36) u100 100) u112 112) u124 124),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z269,Z3635,Z6554,Z269⟩,⟨Z1075,(R (R (R Z4816 u36 36) u90 90) u100 100),(R Z7512 u88 88),Z1075⟩,⟨Z2015,Z5297,Z2015,Z2015⟩,⟨(R u118 Z2790 118),Z5918,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u65 Z449 65),Z3832,Z6733,(R u65 Z449 65)⟩,⟨(R u18 Z1308 18),(R Z4930 u76 76),Z7684,(R u18 Z1308 18)⟩,⟨(R u44 Z2150 44),(R Z5525 u90 90),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R Z3015 u90 90) u124 124),Z6066,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨Z694,Z4158,Z6978,Z694⟩,⟨Z1492,(R (R Z5032 u76 76) u112 112),Z1492,Z1492⟩,⟨Z2344,(R (R Z5676 u102 102) u112 112),Z2344,Z2344⟩,⟨(R u63 Z3241 63),Z6260,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3491,Z6446,(R u1 Z104 1)⟩,⟨Z952,(R (R Z4714 u112 112) u124 124),Z7331,Z952⟩,⟨Z1808,(R Z5183 u112 112),Z1808,Z1808⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z5802 u102 102),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u15 Z317 15),Z3680,Z6588,(R u15 Z317 15)⟩,⟨(R Z1180 u88 88),Z4852,(R Z7543 u88 88),(R Z1180 u88 88)⟩,⟨Z2045,(R (R Z5427 u90 90) u112 112),Z2045,Z2045⟩,⟨(R u127 Z2849 127),Z5980,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3878,Z6792,(R (R Z506 u76 76) u90 90)⟩,⟨Z1382,(R Z4963 u76 76),Z7734,Z1382⟩,⟨Z2182,(R (R (R Z5548 u36 36) u90 90) u100 100),Z2182,Z2182⟩,⟨(R u44 Z3085 44),Z6098,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z717,(R (R Z4330 u36 36) u100 100),Z7021,Z717⟩,⟨Z1519,(R Z5050 u76 76),Z1519,Z1519⟩,⟨Z2364,(R (R Z5714 u36 36) u100 100),Z2364,Z2364⟩,⟨(R u127 Z3260 127),Z6316,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3547,Z6478,(R Z163 u36 36)⟩,⟨Z980,(R Z4746 u76 76),Z7385,Z980⟩,⟨Z1911,(R Z5228 u90 90),Z1911,Z1911⟩,⟨(R u113 Z2636 113),(R (R Z5833 u112 112) u124 124),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z365,Z3729,Z6628,Z365⟩,⟨Z1235,(R (R Z4874 u102 102) u124 124),Z7578,Z1235⟩,⟨Z2105,(R (R Z5466 u36 36) u100 100),Z2105,Z2105⟩,⟨(R u118 Z2899 118),Z6008,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R u79 Z557 79),Z4018,Z6836,(R u79 Z557 79)⟩,⟨Z1405,(R (R Z4987 u76 76) u112 112),Z7831,Z1405⟩,⟨(R Z2238 u108 108),(R Z5574 u90 90),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3154 127),Z6128,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4434 u102 102),(R Z7087 u88 88),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5099,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2399 u102 102),(R Z5747 u112 112),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3294 127),(R Z6355 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3320,(R Z6363 u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z750 79),(R Z4462 u124 124),Z7095,(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5104 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5752 u124 124),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨Z173,Z3560,Z6492,Z173⟩,⟨(R u18 Z985 18),(R Z4754 u90 90),(R Z7404 u88 88),(R u18 Z985 18)⟩,⟨(R Z1922 u102 102),Z5247,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2668 u36 36),(R Z5839 u112 112),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z375,Z3739,Z6644,Z375⟩,⟨(R Z1259 u17 17),(R Z4887 u124 124),Z7596,(R Z1259 u17 17)⟩,⟨Z2112,(R (R (R Z5471 u36 36) u100 100) u124 124),Z2112,Z2112⟩,⟨(R u49 Z2926 49),Z6019,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u44 Z580 44),Z4046,Z6860,(R u44 Z580 44)⟩,⟨Z1410,(R (R Z4998 u76 76) u112 112),Z1410,Z1410⟩,⟨(R u44 Z2248 44),(R Z5585 u90 90),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3166 127),Z6135,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3378,(R Z6388 u88 88),(R u65 Z31 65)⟩,⟨(R u15 Z768 15),(R Z4540 u112 112),Z7118,(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5138 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2518 49),(R (R Z5771 u36 36) u100 100),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3596,Z6532,(R u65 Z232 65)⟩,⟨Z1037,Z4800,(R Z7497 u88 88),Z1037⟩,⟨Z1983,(R (R Z5276 u36 36) u100 100),Z1983,Z1983⟩,⟨(R u49 Z2719 49),(R Z5865 u112 112),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3793,Z6706,(R u1 Z414 1)⟩,⟨Z1295,(R Z4913 u76 76),Z7649,Z1295⟩,⟨(R u44 Z2138 44),(R Z5506 u124 124),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2981,Z6050,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z660 79),(R Z4110 u76 76),(R Z6949 u88 88),(R u79 Z660 79)⟩,⟨Z1464,(R (R (R (R Z5017 u36 36) u76 76) u100 100) u112 112),Z1464,Z1464⟩,⟨Z2318,(R Z5650 u124 124),Z2318,Z2318⟩,⟨(R u118 Z3221 118),Z6166,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3455,Z6422,(R u65 Z66 65)⟩,⟨Z934,(R Z4618 u102 102),Z7157,Z934⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5161 u102 102) u112 112),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2541,(R Z5789 u102 102),Z2541,Z2541⟩⟩,⟨⟨(R u86 Z281 86),Z3644,Z6560,(R u86 Z281 86)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4825 u90 90),(R Z7521 u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2027,Z5306,Z2027,Z2027⟩,⟨Z2806,Z5955,Z2806,Z2806⟩⟩,⟨⟨Z471,Z3849,Z6739,Z471⟩,⟨Z1355,(R Z4936 u76 76),Z7696,Z1355⟩,⟨Z2155,(R (R Z5533 u90 90) u102 102),Z2155,Z2155⟩,⟨(R u63 Z3024 63),Z6074,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z704,Z4194,Z6989,Z704⟩,⟨Z1499,(R Z5037 u76 76),Z1499,Z1499⟩,⟨Z2351,(R Z5694 u112 112),Z2351,Z2351⟩,⟨(R u127 Z3249 127),Z6283,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3500,Z6455,(R u65 Z118 65)⟩,⟨Z966,(R Z4733 u76 76),Z7340,Z966⟩,⟨(R Z1815 u100 100),(R Z5189 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2597 49),(R (R Z5809 u102 102) u124 124),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3691,Z6599,(R u79 Z334 79)⟩,⟨Z1190,(R (R (R Z4859 u36 36) u100 100) u102 102),(R Z7551 u88 88),Z1190⟩,⟨(R Z2055 u36 36),(R Z5445 u102 102),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2878,Z5992,Z2878,Z2878⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z3885,(R Z6799 u88 88),(R (R Z511 u76 76) u90 90)⟩,⟨Z1393,(R (R Z4968 u76 76) u90 90),Z7751,Z1393⟩,⟨Z2187,(R (R Z5556 u90 90) u102 102),Z2187,Z2187⟩,⟨Z3093,Z6110,Z3093,Z3093⟩⟩,⟨⟨Z722,(R Z4374 u90 90),Z7064,Z722⟩,⟨(R u86 Z1534 86),(R (R Z5056 u76 76) u124 124),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2369,(R Z5722 u102 102),Z2369,Z2369⟩,⟨(R u63 Z3265 63),Z6328,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3326,(R Z6368 u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z754 79),(R Z4478 u102 102),Z7101,(R u79 Z754 79)⟩,⟨Z1628,(R (R Z5111 u90 90) u112 112),Z1628,Z1628⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z5756 u36 36) u100 100) u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R Z190 u100 100),Z3566,Z6498,(R Z190 u100 100)⟩,⟨Z989,(R Z4766 u124 124),Z7423,Z989⟩,⟨Z1928,(R Z5259 u102 102),Z1928,Z1928⟩,⟨(R Z2672 u36 36),(R (R Z5848 u112 112) u124 124),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z386,Z3756,Z6662,Z386⟩,⟨Z1277,(R Z4896 u124 124),Z7622,Z1277⟩,⟨Z2119,(R (R Z5479 u102 102) u124 124),Z2119,Z2119⟩,⟨(R u113 Z2943 113),Z6027,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z618,(R Z4064 u76 76),Z6868,Z618⟩,⟨Z1414,(R Z5004 u76 76),Z1414,Z1414⟩,⟨(R u44 Z2255 44),(R Z5606 u124 124),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R Z3199 u54 54),Z6140,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3397,(R Z6399 u88 88),(R u1 Z37 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R (R (R Z4554 u36 36) u100 100) u102 102),Z7122,(R (R Z810 u76 76) u112 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5147,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2527 113),(R (R (R Z5775 u36 36) u100 100) u112 112),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3615,Z6538,(R u65 Z239 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z4809 u112 112),(R Z7503 u88 88),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2002,(R (R Z5281 u102 102) u112 112),Z2002,Z2002⟩,⟨(R u118 (R u113 Z2733 113) 118),Z5874,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u1 Z426 1),Z3800,(R Z6717 u88 88),(R u1 Z426 1)⟩,⟨(R u18 Z1299 18),(R (R Z4917 u76 76) u112 112),Z7664,(R u18 Z1299 18)⟩,⟨Z2142,(R Z5510 u90 90),Z2142,Z2142⟩,⟨Z2989,Z6055,Z2989,Z2989⟩⟩,⟨⟨Z682,Z4122,(R Z6956 u88 88),Z682⟩,⟨Z1469,(R (R Z5021 u76 76) u102 102),Z1469,Z1469⟩,⟨Z2328,Z5660,Z2328,Z2328⟩,⟨(R u63 Z3232 63),(R Z6240 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z88,Z3462,Z6428,Z88⟩,⟨(R Z939 u17 17),Z4646,(R Z7293 u88 88),(R Z939 u17 17)⟩,⟨Z1783,(R Z5170 u124 124),Z1783,Z1783⟩,⟨(R u49 Z2549 49),(R Z5793 u102 102),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3651,Z6570,(R u86 Z290 86)⟩,⟨Z1142,Z4835,(R Z7527 u88 88),Z1142⟩,⟨Z2032,(R Z5310 u124 124),Z2032,Z2032⟩,⟨(R u63 Z2826 63),Z5960,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z481,Z3862,Z6747,Z481⟩,⟨Z1364,(R (R (R Z4956 u36 36) u76 76) u100 100),Z7709,Z1364⟩,⟨Z2169,(R (R Z5540 u90 90) u124 124),Z2169,Z2169⟩,⟨(R u127 Z3057 127),Z6080,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z709,(R (R Z4214 u36 36) u100 100),Z6997,Z709⟩,⟨Z1504,(R Z5042 u76 76),Z1504,Z1504⟩,⟨Z2357,(R (R Z5703 u112 112) u124 124),Z2357,Z2357⟩,⟨(R u127 Z3253 127),Z6300,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3517,Z6460,(R u65 Z129 65)⟩,⟨(R u18 Z971 18),(R Z4739 u76 76),Z7350,(R u18 Z971 18)⟩,⟨Z1874,Z5211,Z1874,Z1874⟩,⟨(R u113 Z2622 113),(R (R Z5814 u102 102) u124 124),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3699,Z6608,(R u79 Z343 79)⟩,⟨Z1200,(R (R (R Z4864 u36 36) u100 100) u112 112),(R Z7565 u88 88),Z1200⟩,⟨(R (R Z2079 u100 100) u102 102),Z5456,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2884,Z5998,Z2884,Z2884⟩⟩,⟨⟨(R u15 Z519 15),Z3978,Z6817,(R u15 Z519 15)⟩,⟨Z1397,(R (R Z4972 u76 76) u90 90),Z7765,Z1397⟩,⟨(R u44 Z2197 44),(R Z5563 u90 90),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3128 63),(R Z6116 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4402 u90 90),Z7078,(R u15 Z731 15)⟩,⟨(R u86 Z1541 86),(R (R Z5063 u36 36) u100 100),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2381,(R Z5734 u112 112),Z2381,Z2381⟩,⟨(R u63 Z3269 63),Z6346,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3345,(R Z6374 u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z760 15),(R Z4506 u124 124),Z7108,(R u15 Z760 15)⟩,⟨Z1644,(R Z5123 u112 112),Z1644,Z1644⟩,⟨Z2478,(R (R (R Z5760 u36 36) u100 100) u102 102),Z2478,Z2478⟩⟩,⟨⟨Z194,Z3575,Z6510,Z194⟩,⟨Z1006,Z4773,Z7437,Z1006⟩,⟨Z1935,Z5267,Z1935,Z1935⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z5855 u124 124),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨Z397,Z3761,Z6671,Z397⟩,⟨(R Z1285 u90 90),(R Z4901 u124 124),Z7634,(R Z1285 u90 90)⟩,⟨Z2128,(R Z5490 u112 112),Z2128,Z2128⟩,⟨(R u113 Z2953 113),Z6032,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4080 u76 76),(R Z6887 u88 88),(R u79 Z645 79)⟩,⟨(R (R Z1442 u90 90) u124 124),(R (R Z5008 u76 76) u112 112),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u44 (R Z2264 u36 36) 44),(R (R (R Z5615 u36 36) u100 100) u124 124),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u118 Z3208 118),Z6146,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3418,Z6408,(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R (R Z4576 u36 36) u100 100) u112 112),Z7130,(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨Z1729,(R (R Z5152 u36 36) u100 100),Z1729,Z1729⟩,⟨(R u113 Z2531 113),(R (R Z5780 u36 36) u100 100),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z256,Z3620,Z6546,Z256⟩,⟨(R u86 Z1057 86),(R Z4813 u90 90),(R Z7508 u88 88),(R u86 Z1057 86)⟩,⟨Z2009,(R Z5288 u112 112),Z2009,Z2009⟩,⟨(R u118 Z2781 118),(R Z5898 u88 88),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u65 Z441 65),Z3829,Z6727,(R u65 Z441 65)⟩,⟨Z1304,(R (R (R Z4927 u36 36) u76 76) u100 100),Z7672,Z1304⟩,⟨(R u44 Z2147 44),(R (R Z5519 u90 90) u124 124),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z3012 u124 124),Z6062,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z691,Z4146,Z6972,Z691⟩,⟨Z1480,(R (R (R Z5027 u76 76) u102 102) u124 124),Z1480,Z1480⟩,⟨Z2339,(R (R (R Z5670 u36 36) u100 100) u124 124),Z2339,Z2339⟩,⟨(R u63 Z3237 63),Z6252,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3467,Z6438,(R u1 Z92 1)⟩,⟨Z949,(R Z4686 u124 124),(R Z7316 u88 88),Z949⟩,⟨(R Z1788 u36 36),Z5178,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2569 113),(R Z5797 u102 102),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3668,Z6579,(R u15 Z308 15)⟩,⟨(R Z1176 u88 88),(R Z4845 u112 112),(R Z7538 u88 88),(R Z1176 u88 88)⟩,⟨Z2039,(R Z5420 u90 90),Z2039,Z2039⟩,⟨(R u127 Z2841 127),(R Z5976 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z485,Z3874,Z6772,Z485⟩,⟨Z1375,(R Z4960 u76 76),Z7717,Z1375⟩,⟨Z2179,(R (R (R Z5545 u36 36) u90 90) u100 100),Z2179,Z2179⟩,⟨(R Z3068 u124 124),Z6090,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z714,(R Z4238 u112 112),Z7013,Z714⟩,⟨Z1512,(R Z5046 u76 76),Z1512,Z1512⟩,⟨Z2361,(R (R Z5710 u36 36) u100 100),Z2361,Z2361⟩,⟨(R u127 Z3257 127),Z6311,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z146,Z3525,Z6467,Z146⟩,⟨Z976,(R Z4743 u76 76),Z7373,Z976⟩,⟨Z1894,Z5219,Z1894,Z1894⟩,⟨(R u113 Z2633 113),(R Z5824 u112 112),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z353,Z3706,Z6620,Z353⟩,⟨(R Z1204 u22 22),(R Z4868 u102 102),Z7571,(R Z1204 u22 22)⟩,⟨Z2095,(R Z5462 u124 124),Z2095,Z2095⟩,⟨Z2891,Z6003,Z2891,Z2891⟩⟩,⟨⟨(R u79 Z551 79),Z4002,Z6826,(R u79 Z551 79)⟩,⟨Z1401,(R (R (R Z4977 u76 76) u90 90) u124 124),Z7819,Z1401⟩,⟨Z2235,(R Z5571 u90 90),Z2235,Z2235⟩,⟨(R u127 Z3151 127),Z6122,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4422,(R Z7084 u88 88),(R u79 Z742 79)⟩,⟨Z1553,Z5091,Z1553,Z1553⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z5741 u124 124),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3273 63),(R Z6351 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3357,(R Z6379 u88 88),(R u65 Z26 65)⟩,⟨(R u15 Z764 15),Z4522,Z7112,(R u15 Z764 15)⟩,⟨Z1655,(R Z5129 u102 102),Z1655,Z1655⟩,⟨(R u49 Z2512 49),(R (R Z5765 u36 36) u100 100),(R u49 Z2512 49),(R u49 Z2512 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3589,Z6520,(R u65 Z221 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4780 u112 112),Z7446,(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z1945 u54 54),(R (R Z5271 u36 36) u100 100),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z5860 u124 124),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨(R Z403 u88 88),Z3765,Z6692,(R Z403 u88 88)⟩,⟨(R u18 Z1290 18),(R Z4906 u76 76),Z7644,(R u18 Z1290 18)⟩,⟨Z2134,(R Z5499 u112 112),Z2134,Z2134⟩,⟨Z2961,Z6043,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4088 u76 76) u102 102),Z6900,(R u79 Z656 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨Z2303,(R Z5639 u112 112),Z2303,Z2303⟩,⟨Z3215,Z6156,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3434,Z6414,(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R Z4586 u36 36) u100 100),Z7144,(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R Z1736 u36 36),(R (R Z5156 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2536 113),(R (R (R Z5785 u36 36) u100 100) u112 112),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3637,Z6555,(R Z270 u22 22)⟩,⟨(R u86 Z1110 86),(R (R Z4817 u90 90) u102 102),(R Z7513 u88 88),(R u86 Z1110 86)⟩,⟨Z2016,Z5298,Z2016,Z2016⟩,⟨(R u118 (R u86 Z2792 86) 118),Z5942,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩⟩,⟨⟨(R u65 Z450 65),Z3842,(R Z6734 u88 88),(R u65 Z450 65)⟩,⟨Z1311,(R Z4931 u76 76),Z7689,Z1311⟩,⟨(R u44 Z2151 44),(R (R Z5528 u90 90) u112 112),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3016 u90 90),Z6067,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z695,(R Z4174 u112 112),Z6979,Z695⟩,⟨Z1494,(R Z5033 u76 76),Z1494,Z1494⟩,⟨Z2345,(R Z5677 u102 102),Z2345,Z2345⟩,⟨(R u63 Z3242 63),Z6264,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨Z113,Z3493,Z6447,Z113⟩,⟨Z960,(R Z4718 u112 112),Z7332,Z960⟩,⟨Z1809,(R Z5185 u124 124),Z1809,Z1809⟩,⟨(R u113 Z2575 113),(R (R Z5803 u102 102) u112 112),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3682,Z6590,(R u15 Z318 15)⟩,⟨Z1181,(R Z4855 u112 112),(R Z7545 u88 88),Z1181⟩,⟨Z2046,(R Z5428 u90 90),Z2046,Z2046⟩,⟨(R u127 Z2850 127),Z5982,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z507 u76 76),Z3879,(R Z6793 u88 88),(R Z507 u76 76)⟩,⟨Z1388,(R (R Z4964 u76 76) u124 124),Z7741,Z1388⟩,⟨(R Z2183 u108 108),(R (R (R (R Z5549 u36 36) u90 90) u100 100) u124 124),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3086,Z6099,Z3086,Z3086⟩⟩,⟨⟨Z718,(R Z4354 u112 112),(R Z7054 u88 88),Z718⟩,⟨(R Z1526 u22 22),(R (R Z5051 u76 76) u112 112),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2365,(R (R (R Z5715 u36 36) u100 100) u124 124),Z2365,Z2365⟩,⟨(R u127 Z3261 127),Z6318,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3550,Z6482,(R Z164 u36 36)⟩,⟨(R u18 Z981 18),(R (R Z4747 u76 76) u112 112),Z7392,(R u18 Z981 18)⟩,⟨Z1912,(R Z5229 u90 90),Z1912,Z1912⟩,⟨Z2645,(R Z5834 u112 112),Z2645,Z2645⟩⟩,⟨⟨Z366,Z3730,Z6631,Z366⟩,⟨Z1236,Z4880,Z7580,Z1236⟩,⟨Z2107,(R (R Z5467 u36 36) u100 100),Z2107,Z2107⟩,⟨(R Z2910 u88 88),Z6014,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4034 u112 112),Z6838,(R Z562 u76 76)⟩,⟨Z1406,(R Z4988 u76 76),Z7839,Z1406⟩,⟨(R Z2240 u108 108),(R (R Z5577 u90 90) u112 112),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3162 127),Z6130,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4438,(R Z7088 u88 88),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5100 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R Z5748 u112 112) u124 124),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3299 127),(R Z6358 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3323,(R Z6364 u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z751 79),Z4466,Z7096,(R u79 Z751 79)⟩,⟨Z1606,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1606,Z1606⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z5753 u36 36) u100 100) u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨Z179,Z3561,Z6494,Z179⟩,⟨(R u18 Z986 18),Z4756,Z7412,(R u18 Z986 18)⟩,⟨Z1923,(R (R Z5248 u36 36) u100 100),Z1923,Z1923⟩,⟨Z2669,(R Z5843 u112 112),Z2669,Z2669⟩⟩,⟨⟨Z377,Z3745,Z6651,Z377⟩,⟨(R Z1260 u17 17),(R Z4890 u112 112),Z7604,(R Z1260 u17 17)⟩,⟨Z2113,(R Z5473 u102 102),Z2113,Z2113⟩,⟨(R u49 Z2929 49),Z6020,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4050 u76 76),Z6862,(R u44 Z581 44)⟩,⟨Z1411,(R (R Z5000 u76 76) u124 124),Z1411,Z1411⟩,⟨(R u44 Z2249 44),(R Z5594 u112 112),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3175,Z6136,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3380,(R Z6390 u88 88),(R u65 Z34 65)⟩,⟨(R u79 Z786 79),Z4542,Z7119,(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5144 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R (R Z5772 u36 36) u100 100) u124 124),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3602,Z6534,(R u65 Z233 65)⟩,⟨Z1038,Z4802,(R Z7500 u88 88),Z1038⟩,⟨Z1989,(R Z5277 u102 102),Z1989,Z1989⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R Z5869 u112 112) u124 124),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u1 Z415 1),Z3794,Z6707,(R u1 Z415 1)⟩,⟨(R u18 Z1296 18),(R Z4914 u76 76),Z7651,(R u18 Z1296 18)⟩,⟨(R u44 Z2139 44),Z5507,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2984,Z6051,Z2984,Z2984⟩⟩,⟨⟨Z669,(R (R Z4114 u76 76) u124 124),(R Z6951 u88 88),Z669⟩,⟨Z1465,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1465,Z1465⟩,⟨Z2319,(R Z5652 u124 124),Z2319,Z2319⟩,⟨Z3222,Z6167,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3456,Z6423,(R u65 Z68 65)⟩,⟨Z935,Z4630,Z7162,Z935⟩,⟨(R Z1762 u100 100),(R (R Z5163 u102 102) u124 124),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2543 49),(R Z5790 u102 102),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z284,Z3645,Z6566,Z284⟩,⟨Z1129,Z4827,(R Z7522 u88 88),Z1129⟩,⟨Z2028,(R Z5307 u112 112),Z2028,Z2028⟩,⟨(R u63 Z2814 63),Z5957,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z472,Z3854,Z6740,Z472⟩,⟨Z1356,(R (R Z4952 u76 76) u90 90),Z7698,Z1356⟩,⟨Z2156,(R Z5535 u90 90),Z2156,Z2156⟩,⟨(R u63 Z3025 63),Z6075,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z706,Z4202,Z6991,Z706⟩,⟨Z1500,(R (R Z5038 u76 76) u112 112),Z1500,Z1500⟩,⟨Z2352,(R Z5696 u124 124),Z2352,Z2352⟩,⟨(R u127 Z3250 127),Z6291,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3501,Z6456,(R u65 Z126 65)⟩,⟨Z967,(R Z4736 u76 76),Z7343,Z967⟩,⟨Z1817,Z5191,Z1817,Z1817⟩,⟨(R u49 Z2598 49),(R Z5810 u102 102),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3694,Z6600,(R u79 Z335 79)⟩,⟨Z1191,(R (R Z4860 u36 36) u100 100),(R Z7556 u88 88),Z1191⟩,⟨Z2066,(R Z5450 u112 112),Z2066,Z2066⟩,⟨(R Z2880 u54 54),Z5994,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z512,Z3886,(R Z6802 u88 88),Z512⟩,⟨Z1394,(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),Z7753,Z1394⟩,⟨(R Z2188 u108 108),(R (R Z5558 u90 90) u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3124,Z6112,Z3124,Z3124⟩⟩,⟨⟨Z723,(R Z4378 u90 90),Z7067,Z723⟩,⟨(R u86 Z1535 86),Z5058,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2370,(R (R Z5723 u102 102) u124 124),Z2370,Z2370⟩,⟨(R u63 Z3266 63),Z6336,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3327,(R Z6371 u88 88),(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z755 79),Z4482,Z7104,(R u79 Z755 79)⟩,⟨Z1629,(R Z5112 u90 90),Z1629,Z1629⟩,⟨(R u44 Z2465 44),(R (R (R (R Z5757 u36 36) u100 100) u102 102) u112 112),(R u44 Z2465 44),(R u44 Z2465 44)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3569,Z6500,(R (R Z191 u76 76) u100 100)⟩,⟨Z990,Z4767,Z7427,Z990⟩,⟨Z1929,(R Z5264 u112 112),Z1929,Z1929⟩,⟨(R Z2673 u36 36),(R Z5849 u112 112),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z390,Z3758,Z6663,Z390⟩,⟨Z1280,(R Z4898 u112 112),Z7629,Z1280⟩,⟨Z2121,(R Z5484 u112 112),Z2121,Z2121⟩,⟨(R u113 Z2946 113),Z6028,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4066 u76 76) u90 90),Z6878,(R u15 Z621 15)⟩,⟨Z1418,(R Z5005 u76 76),Z1418,Z1418⟩,⟨(R u44 Z2258 44),(R (R (R Z5608 u36 36) u100 100) u102 102),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3200,Z6142,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3399,(R Z6400 u88 88),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4566 u36 36) u100 100),Z7124,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5148 u36 36) u100 100) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2528 113),(R (R Z5776 u36 36) u100 100),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z244,Z3616,Z6539,Z244⟩,⟨(R u86 Z1051 86),Z4810,(R Z7504 u88 88),(R u86 Z1051 86)⟩,⟨Z2004,(R Z5282 u102 102),Z2004,Z2004⟩,⟨(R u113 Z2738 113),Z5882,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3823,Z6719,(R u65 Z434 65)⟩,⟨Z1301,(R (R Z4919 u76 76) u124 124),Z7667,Z1301⟩,⟨Z2144,(R Z5514 u90 90),Z2144,Z2144⟩,⟨Z2990,Z6058,Z2990,Z2990⟩⟩,⟨⟨Z688,(R Z4134 u90 90),(R Z6958 u88 88),Z688⟩,⟨Z1470,(R (R Z5023 u76 76) u102 102),Z1470,Z1470⟩,⟨Z2329,(R (R (R Z5663 u36 36) u100 100) u102 102),Z2329,Z2329⟩,⟨(R u63 Z3233 63),Z6244,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3463,Z6434,(R u1 Z89 1)⟩,⟨(R Z940 u17 17),Z4662,(R Z7308 u88 88),(R Z940 u17 17)⟩,⟨Z1785,Z5173,Z1785,Z1785⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z5794 u102 102) u124 124),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3661,Z6572,(R Z295 u102 102)⟩,⟨Z1153,(R Z4836 u124 124),(R Z7528 u88 88),Z1153⟩,⟨Z2033,(R Z5312 u124 124),Z2033,Z2033⟩,⟨(R u127 Z2834 127),Z5968,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z482,Z3866,(R Z6765 u88 88),Z482⟩,⟨Z1369,(R (R Z4957 u76 76) u102 102),Z7711,Z1369⟩,⟨Z2170,(R (R (R (R Z5542 u36 36) u90 90) u100 100) u102 102),Z2170,Z2170⟩,⟨(R u127 Z3061 127),Z6086,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z710,(R Z4218 u102 102),Z6998,Z710⟩,⟨Z1506,(R (R Z5043 u76 76) u112 112),Z1506,Z1506⟩,⟨Z2358,(R Z5704 u112 112),Z2358,Z2358⟩,⟨(R u127 Z3254 127),Z6302,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3519,Z6463,(R u65 Z130 65)⟩,⟨(R u18 Z972 18),(R Z4740 u76 76),Z7352,(R u18 Z972 18)⟩,⟨Z1879,(R (R Z5212 u36 36) u100 100),Z1879,Z1879⟩,⟨(R u113 Z2623 113),(R (R Z5816 u102 102) u124 124),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3701,Z6615,(R u79 Z344 79)⟩,⟨Z1201,(R (R Z4865 u36 36) u100 100),Z7567,Z1201⟩,⟨(R (R Z2080 u102 102) u112 112),Z5457,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R Z2885 u54 54),Z5999,(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨(R u15 Z524 15),Z3982,Z6818,(R u15 Z524 15)⟩,⟨Z1398,(R (R Z4973 u76 76) u90 90),Z7799,Z1398⟩,⟨(R u44 Z2198 44),(R Z5566 u90 90),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u63 Z3136 63),Z6118,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4406 u90 90) u112 112),Z7081,(R u15 Z732 15)⟩,⟨Z1542,(R Z5064 u102 102),Z1542,Z1542⟩,⟨Z2384,Z5735,Z2384,Z2384⟩,⟨(R u63 Z3270 63),Z6347,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,(R Z6375 u88 88),(R u65 Z22 65)⟩,⟨(R u15 Z761 15),Z4510,Z7109,(R u15 Z761 15)⟩,⟨Z1645,Z5126,Z1645,Z1645⟩,⟨(R u49 Z2509 49),(R (R Z5761 u36 36) u100 100),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3578,Z6512,(R u1 Z200 1)⟩,⟨Z1016,(R (R Z4774 u36 36) u100 100),Z7438,Z1016⟩,⟨Z1937,(R (R (R Z5268 u36 36) u100 100) u102 102),Z1937,Z1937⟩,⟨(R Z2695 u124 124),(R Z5857 u112 112),(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨(R Z400 u88 88),Z3762,Z6672,(R Z400 u88 88)⟩,⟨(R Z1286 u90 90),Z4902,Z7636,(R Z1286 u90 90)⟩,⟨Z2130,Z5491,Z2130,Z2130⟩,⟨(R u113 Z2955 113),Z6039,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4082 u36 36) u76 76) u100 100),Z6889,(R u79 Z646 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5009 u76 76),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R (R Z5621 u102 102) u112 112),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u118 Z3211 118),Z6147,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3420,Z6410,(R u1 Z42 1)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R Z4578 u36 36) u100 100),Z7131,(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨(R Z1733 u36 36),(R (R (R Z5153 u36 36) u100 100) u112 112),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2532 113),(R (R (R Z5781 u36 36) u100 100) u124 124),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z262,Z3632,Z6547,Z262⟩,⟨(R u86 Z1058 86),(R Z4814 u90 90),(R Z7509 u88 88),(R u86 Z1058 86)⟩,⟨Z2010,Z5292,Z2010,Z2010⟩,⟨(R u118 (R u86 Z2783 86) 118),Z5906,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩⟩,⟨⟨(R u65 Z446 65),Z3830,Z6728,(R u65 Z446 65)⟩,⟨(R u18 Z1305 18),(R (R Z4928 u76 76) u102 102),Z7675,(R u18 Z1305 18)⟩,⟨(R u44 Z2148 44),(R Z5521 u90 90),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R (R Z3013 u90 90) u124 124),Z6063,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z692,(R (R Z4150 u36 36) u100 100),Z6974,Z692⟩,⟨Z1483,(R (R Z5028 u76 76) u102 102),Z1483,Z1483⟩,⟨Z2342,(R (R Z5671 u36 36) u100 100),Z2342,Z2342⟩,⟨(R u63 Z3238 63),Z6255,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3488,Z6439,(R u1 Z101 1)⟩,⟨Z950,Z4698,(R Z7317 u88 88),Z950⟩,⟨(R Z1789 u36 36),(R Z5179 u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2570 113),(R (R Z5798 u102 102) u112 112),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3670,Z6580,(R u15 Z309 15)⟩,⟨(R Z1177 u88 88),(R (R Z4849 u36 36) u100 100),(R Z7539 u88 88),(R Z1177 u88 88)⟩,⟨Z2040,(R (R (R Z5421 u36 36) u90 90) u100 100),Z2040,Z2040⟩,⟨(R u127 Z2846 127),Z5978,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z492,Z3875,Z6776,Z492⟩,⟨Z1376,(R Z4961 u76 76),Z7729,Z1376⟩,⟨Z2180,(R (R (R Z5546 u36 36) u90 90) u100 100),Z2180,Z2180⟩,⟨(R u44 Z3079 44),Z6091,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z715,Z4250,Z7018,Z715⟩,⟨Z1513,(R (R Z5047 u76 76) u112 112),Z1513,Z1513⟩,⟨Z2362,(R (R Z5711 u36 36) u100 100),Z2362,Z2362⟩,⟨(R u127 Z3258 127),Z6312,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z158,Z3536,Z6470,Z158⟩,⟨Z978,(R Z4744 u76 76),Z7374,Z978⟩,⟨Z1896,(R Z5220 u124 124),Z1896,Z1896⟩,⟨(R u113 Z2634 113),(R Z5826 u124 124),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z356,Z3725,Z6626,Z356⟩,⟨(R Z1205 u22 22),(R (R Z4872 u102 102) u112 112),Z7574,(R Z1205 u22 22)⟩,⟨Z2096,Z5463,Z2096,Z2096⟩,⟨(R u118 Z2896 118),Z6006,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u79 Z555 79),Z4006,Z6828,(R u79 Z555 79)⟩,⟨Z1402,(R Z4980 u76 76),Z7827,Z1402⟩,⟨(R Z2236 u108 108),(R Z5572 u90 90),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3152 127),Z6123,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4426,(R Z7085 u88 88),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5092 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2397 u112 112),(R Z5743 u112 112),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3274 63),(R Z6352 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3359,(R Z6380 u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z765 15),Z4530,Z7114,(R u15 Z765 15)⟩,⟨(R Z1656 u88 88),(R Z5134 u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2514 49),(R (R (R Z5766 u36 36) u100 100) u124 124),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3591,Z6522,(R u65 Z225 65)⟩,⟨(R Z1021 u88 88),Z4781,(R Z7489 u88 88),(R Z1021 u88 88)⟩,⟨Z1977,(R (R (R Z5273 u36 36) u100 100) u112 112),Z1977,Z1977⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z5862 u124 124),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R Z404 u88 88),Z3767,Z6698,(R Z404 u88 88)⟩,⟨Z1291,(R Z4910 u76 76),Z7645,Z1291⟩,⟨Z2135,(R Z5503 u112 112),Z2135,Z2135⟩,⟨Z2965,(R Z6046 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z657 79),(R Z4098 u76 76),Z6929,(R u79 Z657 79)⟩,⟨Z1447,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1447,Z1447⟩,⟨Z2304,(R Z5643 u112 112),Z2304,Z2304⟩,⟨(R u118 Z3217 118),Z6158,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3451,Z6416,(R u65 Z62 65)⟩,⟨Z917,(R Z4602 u102 102),Z7145,Z917⟩,⟨Z1737,(R Z5158 u102 102),Z1737,Z1737⟩,⟨(R u113 Z2537 113),(R (R (R Z5786 u36 36) u100 100) u124 124),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3639,Z6556,(R Z272 u22 22)⟩,⟨(R u118 (R u86 Z1111 86) 118),(R Z4819 u90 90),(R Z7514 u88 88),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2022,Z5302,Z2022,Z2022⟩,⟨(R u118 (R u86 Z2794 86) 118),Z5943,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩⟩,⟨⟨(R u65 Z452 65),Z3843,Z6735,(R u65 Z452 65)⟩,⟨Z1341,(R Z4932 u76 76),Z7690,Z1341⟩,⟨(R u44 Z2152 44),(R Z5529 u90 90),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R Z3017 u90 90) u124 124),Z6068,(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨Z697,Z4178,Z6981,Z697⟩,⟨Z1495,(R (R Z5034 u76 76) u124 124),Z1495,Z1495⟩,⟨Z2347,(R Z5683 u112 112),Z2347,Z2347⟩,⟨(R u63 Z3244 63),Z6268,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3495,Z6448,(R u65 Z115 65)⟩,⟨Z961,(R Z4722 u124 124),Z7333,Z961⟩,⟨(R Z1812 u100 100),Z5186,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2594,(R (R Z5805 u102 102) u124 124),Z2594,Z2594⟩⟩,⟨⟨(R u15 Z320 15),Z3684,Z6591,(R u15 Z320 15)⟩,⟨Z1187,Z4856,(R Z7546 u88 88),Z1187⟩,⟨Z2050,Z5432,Z2050,Z2050⟩,⟨(R u127 Z2852 127),Z5986,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z3880,(R Z6794 u88 88),(R (R Z508 u76 76) u90 90)⟩,⟨Z1389,(R Z4965 u76 76),Z7744,Z1389⟩,⟨(R Z2184 u108 108),(R (R (R Z5550 u36 36) u90 90) u100 100),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u44 Z3087 44),Z6100,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z719,(R Z4356 u112 112),Z7055,Z719⟩,⟨(R u86 Z1528 86),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2366,(R (R Z5716 u36 36) u100 100),Z2366,Z2366⟩,⟨(R u127 Z3262 127),Z6320,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3553,Z6483,(R Z165 u36 36)⟩,⟨(R u18 Z982 18),(R Z4748 u76 76),Z7396,(R u18 Z982 18)⟩,⟨(R Z1918 u102 102),(R (R Z5231 u90 90) u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2647,(R Z5835 u124 124),Z2647,Z2647⟩⟩,⟨⟨Z369,Z3732,Z6638,Z369⟩,⟨Z1241,(R Z4881 u124 124),Z7581,Z1241⟩,⟨Z2108,(R (R Z5468 u36 36) u100 100),Z2108,Z2108⟩,⟨Z2912,Z6015,Z2912,Z2912⟩⟩,⟨⟨(R u44 Z569 44),(R Z4036 u112 112),Z6841,(R u44 Z569 44)⟩,⟨Z1407,(R (R Z4989 u76 76) u124 124),Z1407,Z1407⟩,⟨Z2241,(R Z5578 u90 90),Z2241,Z2241⟩,⟨(R u127 Z3163 127),Z6131,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4450,(R Z7091 u88 88),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5101,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2401,(R Z5749 u112 112),Z2401,Z2401⟩,⟨(R (R Z3316 u112 112) u124 124),(R Z6359 u88 88),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3324,(R Z6366 u88 88),(R u1 Z8 1)⟩,⟨(R u79 Z752 79),Z4470,Z7097,(R u79 Z752 79)⟩,⟨Z1617,(R (R Z5106 u90 90) u102 102),Z1617,Z1617⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z5754 u36 36) u100 100) u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R Z188 u76 76),Z3563,Z6495,(R Z188 u76 76)⟩,⟨Z987,(R (R Z4758 u36 36) u100 100),Z7416,Z987⟩,⟨Z1925,(R Z5249 u102 102),Z1925,Z1925⟩,⟨(R Z2670 u36 36),(R Z5845 u124 124),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z380,Z3746,Z6659,Z380⟩,⟨Z1273,(R Z4892 u124 124),Z7611,Z1273⟩,⟨Z2115,(R (R Z5477 u102 102) u112 112),Z2115,Z2115⟩,⟨(R u49 Z2932 49),Z6025,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4054 u76 76),Z6865,(R u44 Z585 44)⟩,⟨Z1412,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1412,Z1412⟩,⟨(R u44 Z2252 44),(R (R Z5598 u36 36) u100 100),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3177,Z6138,Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z35,Z3392,(R Z6391 u88 88),Z35⟩,⟨(R u79 Z787 79),(R Z4546 u124 124),Z7120,(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5145,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2525 113),(R (R Z5773 u36 36) u100 100),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3613,Z6535,(R u65 Z237 65)⟩,⟨(R (R Z1044 u17 17) u22 22),(R (R Z4803 u36 36) u100 100),(R Z7501 u88 88),(R (R Z1044 u17 17) u22 22)⟩,⟨Z1990,(R Z5278 u102 102),Z1990,Z1990⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z5870 u112 112),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u1 Z421 1),Z3797,Z6708,(R u1 Z421 1)⟩,⟨(R u18 Z1297 18),(R Z4915 u76 76),Z7653,(R u18 Z1297 18)⟩,⟨(R u44 Z2140 44),(R Z5508 u124 124),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2986,Z6052,Z2986,Z2986⟩⟩,⟨⟨Z671,(R (R Z4116 u76 76) u124 124),(R Z6952 u88 88),Z671⟩,⟨Z1467,(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),Z1467,Z1467⟩,⟨Z2326,(R (R Z5653 u36 36) u100 100),Z2326,Z2326⟩,⟨(R u118 Z3223 118),Z6168,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3458,Z6424,(R u65 Z70 65)⟩,⟨Z936,(R Z4634 u112 112),Z7169,Z936⟩,⟨(R Z1763 u102 102),(R Z5164 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2544 49),(R Z5791 u102 102),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3647,Z6567,(R u86 Z285 86)⟩,⟨Z1130,(R (R Z4828 u36 36) u100 100),(R Z7523 u88 88),Z1130⟩,⟨Z2029,(R (R Z5308 u112 112) u124 124),Z2029,Z2029⟩,⟨(R u63 Z2815 63),Z5958,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z475,Z3859,Z6741,Z475⟩,⟨Z1362,(R Z4953 u76 76),Z7705,Z1362⟩,⟨Z2167,(R (R Z5538 u90 90) u112 112),Z2167,Z2167⟩,⟨(R u63 Z3037 63),Z6078,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z707,Z4206,Z6993,Z707⟩,⟨Z1501,(R (R Z5040 u76 76) u124 124),Z1501,Z1501⟩,⟨Z2355,(R Z5698 u112 112),Z2355,Z2355⟩,⟨(R u127 Z3251 127),Z6292,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3505,Z6458,(R u65 Z127 65)⟩,⟨Z969,(R (R Z4737 u76 76) u90 90),Z7347,Z969⟩,⟨Z1871,(R Z5192 u124 124),Z1871,Z1871⟩,⟨(R u49 Z2610 49),(R (R Z5811 u102 102) u112 112),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3696,Z6602,(R u79 Z340 79)⟩,⟨Z1192,(R (R Z4861 u36 36) u100 100),(R Z7561 u88 88),Z1192⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R Z5454 u36 36) u100 100),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R Z2882 u54 54),Z5995,(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨(R u15 Z517 15),(R Z3974 u76 76),(R Z6803 u88 88),(R u15 Z517 15)⟩,⟨Z1395,(R (R (R Z4970 u76 76) u90 90) u102 102),Z7755,Z1395⟩,⟨Z2189,(R Z5561 u90 90),Z2189,Z2189⟩,⟨(R u63 Z3126 63),(R Z6114 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4382 u36 36) u90 90) u100 100),Z7069,(R u15 Z728 15)⟩,⟨Z1536,(R Z5059 u90 90),Z1536,Z1536⟩,⟨Z2371,(R Z5728 u112 112),Z2371,Z2371⟩,⟨(R u63 Z3267 63),Z6338,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3328,(R Z6372 u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z757 79),(R Z4498 u112 112),Z7106,(R u79 Z757 79)⟩,⟨Z1630,(R Z5114 u90 90),Z1630,Z1630⟩,⟨(R u44 Z2466 44),(R (R (R Z5758 u36 36) u100 100) u102 102),(R u44 Z2466 44),(R u44 Z2466 44)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3572,Z6504,(R (R Z192 u76 76) u100 100)⟩,⟨Z1004,Z4769,Z7434,Z1004⟩,⟨Z1931,Z5265,Z1931,Z1931⟩,⟨Z2680,(R Z5852 u124 124),Z2680,Z2680⟩⟩,⟨⟨Z392,Z3759,Z6664,Z392⟩,⟨(R Z1282 u90 90),(R (R Z4899 u112 112) u124 124),Z7631,(R Z1282 u90 90)⟩,⟨Z2122,Z5485,Z2122,Z2122⟩,⟨(R u113 Z2947 113),Z6030,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4070 u76 76),Z6880,(R u15 Z622 15)⟩,⟨Z1425,(R Z5006 u76 76),Z1425,Z1425⟩,⟨(R u44 Z2261 44),(R (R (R Z5613 u36 36) u100 100) u112 112),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R Z3201 u54 54),Z6143,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3412,Z6402,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4568 u36 36) u100 100),Z7125,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5150 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2529 113),(R (R (R Z5777 u36 36) u100 100) u124 124),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z247,Z3618,Z6540,Z247⟩,⟨(R u86 Z1052 86),(R Z4811 u124 124),(R Z7505 u88 88),(R u86 Z1052 86)⟩,⟨Z2006,(R (R Z5283 u102 102) u124 124),Z2006,Z2006⟩,⟨(R u113 Z2743 113),Z5883,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3826,Z6723,(R u65 Z437 65)⟩,⟨(R u18 Z1302 18),(R Z4920 u76 76),Z7669,(R u18 Z1302 18)⟩,⟨Z2145,(R (R Z5517 u90 90) u112 112),Z2145,Z2145⟩,⟨Z2997,Z6059,Z2997,Z2997⟩⟩,⟨⟨Z689,Z4138,Z6960,Z689⟩,⟨Z1471,(R (R (R Z5025 u76 76) u102 102) u112 112),Z1471,Z1471⟩,⟨Z2330,(R (R (R Z5668 u36 36) u100 100) u112 112),Z2330,Z2330⟩,⟨(R u63 Z3234 63),Z6246,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3464,Z6435,(R u1 Z90 1)⟩,⟨(R Z941 u17 17),(R Z4678 u112 112),(R Z7309 u88 88),(R Z941 u17 17)⟩,⟨(R Z1786 u36 36),(R Z5176 u124 124),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z5795 u102 102),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩⟩,⟨⟨Z300,Z3665,Z6575,Z300⟩,⟨Z1154,(R (R Z4839 u36 36) u100 100),(R Z7530 u88 88),Z1154⟩,⟨Z2034,(R Z5418 u90 90),Z2034,Z2034⟩,⟨(R u127 Z2837 127),(R Z5974 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z483,Z3868,Z6767,Z483⟩,⟨Z1370,(R Z4958 u76 76),Z7714,Z1370⟩,⟨Z2171,(R (R (R Z5543 u36 36) u90 90) u100 100),Z2171,Z2171⟩,⟨(R u127 Z3062 127),Z6087,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z712,Z4230,Z7009,Z712⟩,⟨Z1507,(R Z5044 u76 76),Z1507,Z1507⟩,⟨Z2359,(R Z5707 u124 124),Z2359,Z2359⟩,⟨(R u127 Z3255 127),Z6306,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z139,Z3521,Z6464,Z139⟩,⟨(R u18 Z973 18),(R (R (R Z4741 u36 36) u76 76) u100 100),Z7355,(R u18 Z973 18)⟩,⟨Z1885,(R Z5213 u102 102),Z1885,Z1885⟩,⟨(R u113 Z2624 113),(R Z5819 u112 112),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3703,Z6616,(R u79 Z346 79)⟩,⟨Z1202,(R (R (R Z4866 u36 36) u100 100) u124 124),Z7568,Z1202⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z5460 u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u118 Z2886 118),Z6000,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u15 Z531 15),(R Z3994 u90 90),Z6819,(R u15 Z531 15)⟩,⟨Z1399,(R (R (R Z4975 u76 76) u90 90) u112 112),Z7800,Z1399⟩,⟨Z2229,(R (R Z5568 u90 90) u112 112),Z2229,Z2229⟩,⟨(R u63 Z3137 63),Z6119,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4410 u90 90),(R Z7082 u88 88),(R u15 Z734 15)⟩,⟨(R u86 Z1546 86),Z5070,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2393,(R Z5736 u124 124),Z2393,Z2393⟩,⟨(R u63 Z3271 63),Z6348,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3352,(R Z6376 u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z762 15),(R (R Z4514 u36 36) u100 100),Z7110,(R u15 Z762 15)⟩,⟨(R Z1653 u88 88),Z5127,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2510 49),(R (R Z5762 u36 36) u100 100),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3579,Z6518,(R u1 Z201 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4775 u102 102),Z7440,(R (R Z1017 u82 82) u88 88)⟩,⟨Z1939,(R (R Z5269 u36 36) u100 100),Z1939,Z1939⟩,⟨(R Z2696 u100 100),(R (R Z5858 u112 112) u124 124),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z401,Z3763,Z6690,Z401⟩,⟨Z1287,(R Z4903 u124 124),Z7640,Z1287⟩,⟨Z2131,(R Z5495 u112 112),Z2131,Z2131⟩,⟨(R u113 Z2956 113),Z6040,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4084 u36 36) u76 76) u100 100),Z6890,(R u79 Z647 79)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R Z5010 u76 76) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨Z2295,(R Z5628 u112 112),Z2295,Z2295⟩,⟨(R u118 Z3212 118),Z6148,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3432,Z6411,(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R (R Z4582 u36 36) u100 100) u124 124),Z7133,(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R Z1734 u36 36),(R (R Z5154 u36 36) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2533 113),(R (R (R Z5783 u36 36) u100 100) u112 112),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3633,Z6548,(R Z268 u22 22)⟩,⟨Z1063,(R Z4815 u90 90),(R Z7511 u88 88),Z1063⟩,⟨Z2013,(R Z5294 u112 112),Z2013,Z2013⟩,⟨(R u118 (R u86 Z2788 86) 118),Z5910,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩⟩,⟨⟨(R u65 Z447 65),Z3831,Z6732,(R u65 Z447 65)⟩,⟨(R u18 Z1306 18),(R Z4929 u76 76),Z7677,(R u18 Z1306 18)⟩,⟨(R u44 Z2149 44),(R (R (R Z5522 u36 36) u90 90) u100 100),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R (R Z3014 u90 90) u124 124),Z6064,(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨Z693,(R Z4154 u102 102),Z6975,Z693⟩,⟨Z1491,(R Z5030 u76 76),Z1491,Z1491⟩,⟨Z2343,(R Z5672 u102 102),Z2343,Z2343⟩,⟨(R u63 Z3239 63),Z6256,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3489,Z6440,(R u1 Z103 1)⟩,⟨Z951,(R Z4710 u112 112),Z7321,Z951⟩,⟨Z1791,(R Z5181 u124 124),Z1791,Z1791⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z5801 u102 102),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u15 Z315 15),Z3675,Z6586,(R u15 Z315 15)⟩,⟨(R Z1179 u88 88),(R Z4850 u102 102),(R Z7542 u88 88),(R Z1179 u88 88)⟩,⟨Z2044,(R Z5424 u90 90),Z2044,Z2044⟩,⟨(R u127 Z2847 127),Z5979,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z503,Z3877,Z6778,Z503⟩,⟨Z1381,(R (R Z4962 u76 76) u112 112),Z7731,Z1381⟩,⟨Z2181,(R (R (R (R Z5547 u36 36) u90 90) u100 100) u112 112),Z2181,Z2181⟩,⟨Z3082,Z6092,Z3082,Z3082⟩⟩,⟨⟨Z716,Z4326,Z7019,Z716⟩,⟨Z1516,(R (R Z5049 u76 76) u124 124),Z1516,Z1516⟩,⟨Z2363,(R (R (R Z5713 u36 36) u100 100) u112 112),Z2363,Z2363⟩,⟨(R u127 Z3259 127),Z6314,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z162,Z3546,Z6472,Z162⟩,⟨Z979,(R Z4745 u76 76),Z7380,Z979⟩,⟨Z1897,(R (R (R Z5225 u36 36) u90 90) u100 100),Z1897,Z1897⟩,⟨(R u113 Z2635 113),(R Z5828 u112 112),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z359,Z3726,Z6627,Z359⟩,⟨(R Z1208 u22 22),(R Z4873 u102 102),Z7577,(R Z1208 u22 22)⟩,⟨Z2104,(R (R (R Z5464 u36 36) u100 100) u102 102),Z2104,Z2104⟩,⟨(R u118 Z2897 118),Z6007,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4014 u102 102),Z6832,(R u79 Z556 79)⟩,⟨Z1404,(R (R (R Z4981 u36 36) u76 76) u100 100),Z7829,Z1404⟩,⟨(R Z2237 u108 108),(R (R Z5573 u90 90) u112 112),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3153 127),Z6126,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4430 u36 36) u100 100),(R Z7086 u88 88),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5098 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z5745 u124 124),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3292 127),(R Z6354 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3372,(R Z6386 u88 88),(R u65 Z29 65)⟩,⟨(R u15 Z766 15),Z4534,Z7115,(R u15 Z766 15)⟩,⟨(R Z1657 u88 88),Z5135,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2515 49),(R (R Z5768 u36 36) u100 100),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3593,Z6530,(R u65 Z226 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4782 u124 124),(R Z7490 u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z1978,(R (R Z5274 u36 36) u100 100),Z1978,Z1978⟩,⟨Z2700,(R Z5863 u112 112),Z2700,Z2700⟩⟩,⟨⟨(R Z405 u88 88),Z3773,Z6699,(R Z405 u88 88)⟩,⟨Z1292,(R (R (R Z4911 u36 36) u76 76) u100 100),Z7646,Z1292⟩,⟨Z2136,(R (R Z5504 u112 112) u124 124),Z2136,Z2136⟩,⟨Z2977,(R Z6047 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z658 79),(R Z4100 u76 76),(R Z6947 u88 88),(R u79 Z658 79)⟩,⟨Z1452,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1452,Z1452⟩,⟨Z2312,(R (R Z5648 u112 112) u124 124),Z2312,Z2312⟩,⟨(R u118 Z3218 118),Z6159,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3452,Z6418,(R u65 Z63 65)⟩,⟨Z922,(R (R Z4606 u102 102) u112 112),Z7151,Z922⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5159 u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2538 113),(R (R Z5787 u36 36) u100 100),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z275,Z3641,Z6558,Z275⟩,⟨(R u118 (R u86 Z1112 86) 118),(R (R Z4822 u90 90) u112 112),(R Z7515 u88 88),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2024,(R Z5303 u112 112),Z2024,Z2024⟩,⟨(R u118 (R u86 Z2797 86) 118),Z5951,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩⟩,⟨⟨Z455,Z3847,Z6736,Z455⟩,⟨Z1343,(R (R Z4933 u76 76) u112 112),Z7693,Z1343⟩,⟨Z2153,(R Z5531 u90 90),Z2153,Z2153⟩,⟨Z3018,Z6070,Z3018,Z3018⟩⟩,⟨⟨Z702,(R Z4182 u124 124),Z6982,Z702⟩,⟨Z1496,(R Z5035 u76 76),Z1496,Z1496⟩,⟨Z2348,(R Z5689 u112 112),Z2348,Z2348⟩,⟨(R u63 Z3247 63),Z6272,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3496,Z6450,(R u65 Z116 65)⟩,⟨Z964,Z4726,Z7335,Z964⟩,⟨(R Z1813 u100 100),(R Z5187 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2595 49),(R Z5806 u102 102),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3686,Z6592,(R u79 Z328 79)⟩,⟨Z1188,(R Z4857 u124 124),(R Z7548 u88 88),Z1188⟩,⟨(R Z2051 u36 36),Z5440,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2855,Z5990,Z2855,Z2855⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3881,(R Z6795 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨Z1390,(R (R Z4966 u76 76) u90 90),Z7745,Z1390⟩,⟨(R Z2185 u108 108),(R (R Z5552 u90 90) u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u44 Z3088 44),Z6107,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z720,(R Z4362 u124 124),Z7056,Z720⟩,⟨Z1529,(R (R Z5053 u76 76) u112 112),Z1529,Z1529⟩,⟨Z2367,(R Z5717 u102 102),Z2367,Z2367⟩,⟨(R u127 Z3263 127),Z6323,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3555,Z6490,(R Z166 u36 36)⟩,⟨(R u18 Z983 18),(R (R Z4749 u76 76) u124 124),(R Z7399 u88 88),(R u18 Z983 18)⟩,⟨(R Z1919 u102 102),(R Z5232 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2656,(R Z5837 u124 124),Z2656,Z2656⟩⟩,⟨⟨Z372,Z3735,Z6639,Z372⟩,⟨Z1248,(R Z4885 u112 112),Z7584,Z1248⟩,⟨Z2109,(R (R (R Z5469 u36 36) u100 100) u112 112),Z2109,Z2109⟩,⟨(R u49 Z2920 49),Z6016,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u44 Z578 44),Z4038,Z6845,(R u44 Z578 44)⟩,⟨Z1408,(R Z4991 u76 76),Z1408,Z1408⟩,⟨(R u44 Z2243 44),(R (R Z5581 u90 90) u112 112),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3164 127),Z6132,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4454 u112 112),(R Z7092 u88 88),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5102 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5750 u124 124),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3317,(R Z6360 u88 88),Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38029 ok38029)
