import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s25261 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963877533110681628) (lf 90117) (lf 90117)) (node (lf 1908921) (lf 963869282075672628) (lf 1908921) (lf 1908921)) (node (lf 1843407) (lf 1044957722384859206) (lf 1843407) (lf 1843407)) (node (lf 8255266875) (lf 1098986069003108388) (lf 8255266875) (lf 8255266875))) (node (node (lf 10403029131) (lf 1080981569252753494) (lf 10403029131) (lf 10403029131)) (node (lf 8929061901273685835922) (lf 1135043453861691456) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1126021967331803290) (lf 74774038741000) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 17249018081) (lf 1098976173398786098) (lf 17249018081) (lf 17249018081))) (node (node (lf 10182728842672787832836) (lf 9150593946049359642640) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524816023607) (lf 882810539720867852) (lf 66524816023607) (lf 66524816023607)) (node (lf 15638257831) (lf 7305658327697637818380) (lf 15638257831) (lf 15638257831)) (lf 3522871)) (node (node (lf 270351) (lf 1135024762163740696) (lf 270351) (lf 270351)) (node (lf 1564859) (lf 134148203995172) (lf 1564859) (lf 1564859)) (node (lf 16577880275) (lf 6789203541226405904404) (lf 16577880275) (lf 16577880275)) (lf 3482023))) (node (node (node (lf 1335443) (lf 1080959579020197934) (lf 1335443) (lf 1335443)) (node (lf 4093992997) (lf 8855446060660679245876) (lf 4093992997) (lf 4093992997)) (node (lf 14698602707) (lf 12818677852) (lf 14698602707) (lf 14698602707)) (node (lf 68726792364093) (lf 846767996659007526) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 702640716170477700) (lf 1135039058432458864) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325255864357) (lf 8855446079352376918102) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827031) (lf 9002812823478508863496) (lf 1827031) (lf 1827031)) (node (lf 3195149) (lf 909828287046959160) (lf 3195149) (lf 3195149))) (node (node (lf 14429642899) (lf 810743593928343576) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 105012756578316) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315742763) (lf 801717706734059532) (lf 7315742763) (lf 7315742763)) (lf 3227973)) (node (node (lf 1826971) (lf 8264952078723155656732) (lf 1826971) (lf 1826971)) (node (lf 1613893) (lf 860290894866645042) (lf 1613893) (lf 1613893)) (node (lf 16712114419) (lf 7305793440084505690132) (lf 16712114419) (lf 16712114419)) (lf 3539325))) (node (node (node (lf 10000375941) (lf 1135007172595253302) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567594819598) (lf 8265123229802647207990) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761367) (lf 6567671468958578475016) (lf 1761367) (lf 1761367)) (node (lf 909407) (lf 8560136020396645777450) (lf 909407) (lf 909407))) (node (node (lf 1224996691971768328) (lf 6641530507245635469328) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 134702859493557) (lf 1004384089891045384) (lf 134702859493557) (lf 134702859493557)) (node (lf 1876131) (lf 882780301003620360) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 1098981670956924988) (lf 3522845) (lf 3522845))) (node (node (lf 10537361547) (lf 1135006070465789976) (lf 10537361547) (lf 10537361547)) (node (lf 4362575931) (lf 1004411578487455764) (lf 4362575931) (lf 4362575931)) (node (lf 7584210991) (lf 9002857861673805905932) (lf 7584210991) (lf 7584210991)) (lf 3277139)) (node (node (lf 10805813393) (lf 8265105201110486532124) (lf 10805813393) (lf 10805813393)) (node (lf 7047012421) (lf 105015709368376) (lf 7047012421) (lf 7047012421)) (node (lf 7986667575) (lf 846770192460890148) (lf 7986667575) (lf 7986667575)) (lf 981874338628845584))) (node (node (node (lf 11208417415) (lf 131952334995520) (lf 11208417415) (lf 11208417415)) (node (lf 32439150206995) (lf 9150593969139103825978) (lf 32439150206995) (lf 32439150206995)) (node (lf 991319) (lf 6936642379230459625480) (lf 991319) (lf 991319)) (node (lf 9445859000902036996286) (lf 828760195219259442) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5570207763) (lf 9297978747454954586128) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 122604674056200) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7315693637) (lf 666609717912698892) (lf 7315693637) (lf 7315693637)) (node (lf 3457325) (lf 1098989367538319434) (lf 3457325) (lf 3457325))) (node (node (lf 85837127663781805736280076) (lf 117653516058648) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107765) (lf 122608700391460) (lf 8389107765) (lf 8389107765)) (node (lf 1657386792662171752) (lf 1098955282677858316) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3514795)) (node (node (lf 10847144907794593103878) (lf 9150512897748741242926) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15772377291) (lf 122608700588100) (lf 15772377291) (lf 15772377291)) (node (lf 113643749955258445950943288) (lf 945857082320945188) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 113262784528408)))) (node (node (node (node (lf 155659) (lf 1008913529384468508) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 1116991671687970868) (lf 1400875) (lf 1400875)) (node (lf 15101190289) (lf 111057050501194) (lf 15101190289) (lf 15101190289)) (node (lf 16980599003) (lf 1098987168514752548) (lf 16980599003) (lf 16980599003))) (node (node (lf 11476885643) (lf 1008926174237950042) (lf 11476885643) (lf 11476885643)) (node (lf 31339638579221) (lf 9150548944137946316878) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725718605853) (lf 9002758780282980319240) (lf 68725718605853) (lf 68725718605853)) (node (lf 3219847) (lf 846777891189915704) (lf 3219847) (lf 3219847))) (node (node (lf 10182836931263069331460) (lf 783712100156669976) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 66524279119897) (lf 1004411577950584844) (lf 66524279119897) (lf 66524279119897)) (node (lf 16577781927) (lf 6936741460621285212172) (lf 16577781927) (lf 16577781927)) (lf 3440955)) (node (node (lf 188431) (lf 1135026961187029016) (lf 188431) (lf 188431)) (node (lf 11806492703664705601592) (lf 1044957720237375526) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16309182643) (lf 8560090972305744085012) (lf 16309182643) (lf 16309182643)) (lf 3277173))) (node (node (node (lf 1409359877) (lf 837768497676632116) (lf 1409359877) (lf 1409359877)) (node (lf 7315365931) (lf 9298239976024551850036) (lf 7315365931) (lf 7315365931)) (node (lf 14698569875) (lf 134148203995228) (lf 14698569875) (lf 14698569875)) (node (lf 139105067245757) (lf 8560090984400371990570) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3154239499) (lf 783705503086870544) (lf 3154239499) (lf 3154239499)) (node (lf 64325524299797) (lf 8855446081551400173658) (lf 64325524299797) (lf 64325524299797)) (node (lf 17248821409) (lf 828737104401334280) (lf 17248821409) (lf 17248821409)) (node (lf 3326221) (lf 7305793462074738245692) (lf 3326221) (lf 3326221))) (node (node (lf 963870385950048390) (lf 963865983540641816) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916399583387) (lf 105013292859412) (lf 103916399583387) (lf 103916399583387)) (node (lf 16846250187) (lf 7305739392490930634764) (lf 16846250187) (lf 16846250187)) (lf 3211591)) (node (node (lf 8191210140627507527822) (lf 819740898383806492) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630279) (lf 1004411580500721714) (lf 1630279) (lf 1630279)) (node (lf 16980582645) (lf 8560181044298291658772) (lf 16980582645) (lf 16980582645)) (lf 3539327))) (node (node (node (lf 1105927) (lf 1008913531397734458) (lf 1105927) (lf 1105927)) (node (lf 11745419407) (lf 9150666024534118629430) (lf 11745419407) (lf 11745419407)) (node (lf 135804116164807) (lf 7305541231908302716936) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105583) (lf 8560172049193664806954) (lf 2105583) (lf 2105583))) (node (node (lf 1187983) (lf 8264925050528321617936) (lf 1187983) (lf 1187983)) (node (lf 1098981675520925874) (lf 765686709819359240) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1892515) (lf 9002902895471056437256) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 1044942872669552708) (lf 3490079) (lf 3490079))) (node (node (lf 14698111123) (lf 963870381587218456) (lf 14698111123) (lf 14698111123)) (node (lf 33539064504349) (lf 1044957719029415956) (lf 33539064504349) (lf 33539064504349)) (node (lf 16175194347) (lf 882782500026875916) (lf 16175194347) (lf 16175194347)) (lf 3440987)) (node (node (lf 1335331) (lf 8855446047466539712540) (lf 1335331) (lf 1335331)) (node (lf 7047012361) (lf 882808887433527356) (lf 7047012361) (lf 7047012361)) (node (lf 16712130743) (lf 1044928579017981988) (lf 16712130743) (lf 16712130743)) (lf 1080953530431176720))) (node (node (node (lf 1122313) (lf 138549404860480) (lf 1122313) (lf 1122313)) (node (lf 92487031301390908245950482) (lf 981897974504865856) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 794649) (lf 666607518889443336) (lf 794649) (lf 794649)) (node (lf 8658067553) (lf 9002857882564526833714) (lf 8658067553) (lf 8658067553))) (node (node (lf 10403094675) (lf 9297996761853464100880) (lf 10403094675) (lf 10403094675)) (node (lf 135801968418983) (lf 105012488142856) (lf 135801968418983) (lf 135801968418983)) (node (lf 6778560549) (lf 846753699786424332) (lf 6778560549) (lf 6778560549)) (node (lf 3506479) (lf 1099005860212703324) (lf 3506479) (lf 3506479))) (node (node (lf 88521223348365) (lf 136347495432216) (lf 88521223348365) (lf 88521223348365)) (node (lf 139100906021045) (lf 122609103093796) (lf 139100906021045) (lf 139100906021045)) (node (lf 1974511) (lf 846758097832935444) (lf 1974511) (lf 1974511)) (lf 3228003)) (node (node (lf 15503581351) (lf 9298167915131978907694) (lf 15503581351) (lf 15503581351)) (node (lf 1663117) (lf 107764958199876) (lf 1663117) (lf 1663117)) (node (lf 141303956283577) (lf 1098979471933243428) (lf 141303956283577) (lf 141303956283577)) (lf 123156241842200)))) (node (node (node (node (lf 1204357) (lf 810743601377476654) (lf 1204357) (lf 1204357)) (node (lf 129205167055019) (lf 9150512901047276126260) (lf 129205167055019) (lf 129205167055019)) (node (lf 1974417) (lf 1098989367538212938) (lf 1974417) (lf 1974417)) (node (lf 16846250203) (lf 127550328897572) (lf 16846250203) (lf 16846250203))) (node (node (lf 1155085) (lf 1135026963804553306) (lf 1155085) (lf 1155085)) (node (lf 64325524299827) (lf 9150566958536455831630) (lf 64325524299827) (lf 64325524299827)) (node (lf 1567320846489067548) (lf 7305676339897124077576) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 3293443) (lf 7305793459875714990136) (lf 3293443) (lf 3293443))) (node (node (lf 10537312389) (lf 85766202163224) (lf 10537312389) (lf 10537312389)) (node (lf 136901614297269) (lf 945832893937762316) (lf 136901614297269) (lf 136901614297269)) (node (lf 8121098345) (lf 8560054939110678544396) (lf 8121098345) (lf 8121098345)) (lf 3375425)) (node (node (lf 1319067) (lf 1117024657037197336) (lf 1319067) (lf 1319067)) (node (lf 565315) (lf 882810541734133802) (lf 565315) (lf 565315)) (node (lf 66528306044981) (lf 7231952420594004721684) (lf 66528306044981) (lf 66528306044981)) (lf 3375481))) (node (node (node (lf 2483134469) (lf 1008913530995081268) (lf 2483134469) (lf 2483134469)) (node (lf 7315169293) (lf 927841584031465526) (lf 7315169293) (lf 7315169293)) (node (lf 14161584277) (lf 1099005865245966440) (lf 14161584277) (lf 14161584277)) (node (lf 1153060609606975676) (lf 828755796099006506) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 11745222791) (lf 79169132363792) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025198314593222676) (lf 9298240000213807661152) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 876647) (lf 7305757404690416893960) (lf 876647) (lf 876647)) (node (lf 3522833) (lf 891816086486958140) (lf 3522833) (lf 3522833))) (node (node (lf 3825475609) (lf 819754091852234776) (lf 3825475609) (lf 3825475609)) (node (lf 138001260044443) (lf 860285395295158292) (lf 138001260044443) (lf 138001260044443)) (node (lf 8389501035) (lf 8560117989505461846028) (lf 8389501035) (lf 8389501035)) (lf 3260747)) (node (node (lf 4362346525) (lf 8264979100320919928860) (lf 4362346525) (lf 4362346525)) (node (lf 118211393151111) (lf 105015306715186) (lf 118211393151111) (lf 118211393151111)) (node (lf 16712114357) (lf 81371108966420) (lf 16712114357) (lf 16712114357)) (lf 734172510832263184))) (node (node (node (lf 4764852231) (lf 1135009371618508858) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959233624260750) (lf 1116994970222854202) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553951430) (lf 8559919828922833928200) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056431) (lf 8560199070791429079082) (lf 2056431) (lf 2056431))) (node (node (lf 10805715085) (lf 7600869285471334072336) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 882810539452432392) (lf 1499191) (lf 1499191)) (node (lf 1990851) (lf 1044909887589253128) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 1098986069003436100) (lf 3227941) (lf 3227941))) (node (node (lf 8043618171440365453450) (lf 1116992771199516696) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 105014500835364) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040943791) (lf 891789699281633292) (lf 16040943791) (lf 16040943791)) (lf 3244381)) (node (node (lf 1368227) (lf 9298275991627431346204) (lf 1368227) (lf 1368227)) (node (lf 860169) (lf 1098983325056270396) (lf 860169) (lf 860169)) (node (lf 16577781943) (lf 846774590507466788) (lf 16577781943) (lf 16577781943)) (lf 107214061027352))) (node (node (node (lf 79174032212100) (lf 1008919577168183374) (lf 79174032212100) (lf 79174032212100)) (node (lf 133602945179827) (lf 1008923970718318656) (lf 133602945179827) (lf 133602945179827)) (node (lf 1794139) (lf 801715503818375176) (lf 1794139) (lf 1794139)) (node (lf 8658034753) (lf 8560181060790966075442) (lf 8658034753) (lf 8658034753))) (node (node (lf 14161207443) (lf 8043708236831480463376) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 666609717040283660) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134155989721284) (lf 945832893064970252) (lf 134155989721284) (lf 134155989721284)) (lf 3326259)) (node (node (lf 6936696433977169445004) (lf 1008919572671741976) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 138551150198964) (lf 6376095780) (lf 138551150198964) (lf 138551150198964)) (node (lf 7852679251) (lf 1044916484390027284) (lf 7852679251) (lf 7852679251)) (lf 3211625)) (node (node (lf 127005875364007) (lf 8264961099116549947444) (lf 127005875364007) (lf 127005875364007)) (node (lf 12322848423038629232654) (lf 909835982755938374) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1153058410315284664) (lf 945859281344233508) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 136352529055768)))) (node (node (node (node (lf 1204359) (lf 927837191689322542) (lf 1204359) (lf 1204359)) (node (lf 1053944579064422562) (lf 9298122882434240004148) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12470512453668972421186) (lf 115461539594322) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2072701) (lf 134148204101668) (lf 2072701) (lf 2072701))) (node (node (lf 9731940491) (lf 1117015865977405536) (lf 9731940491) (lf 9731940491)) (node (lf 33538930286629) (lf 9150666037728258162766) (lf 33538930286629) (lf 33538930286629)) (node (lf 778327) (lf 7231925392399170682888) (lf 778327) (lf 778327)) (node (lf 3211529) (lf 9002893914660080746552) (lf 3211529) (lf 3211529))) (node (node (lf 1237015) (lf 1008892084880637976) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 1044912086343737356) (lf 1531963) (lf 1531963)) (node (lf 16712081641) (lf 6936777489418304241676) (lf 16712081641) (lf 16712081641)) (lf 3506497)) (node (node (lf 1826977) (lf 6862999529118679597084) (lf 1826977) (lf 1826977)) (node (lf 1614019) (lf 1044957720505810986) (lf 1614019) (lf 1614019)) (node (lf 13724918087124272316468) (lf 7231970434992514236436) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3219847))) (node (node (node (lf 4630814725) (lf 927841589735833654) (lf 4630814725) (lf 4630814725)) (node (lf 25841409253391) (lf 1116992771199598646) (lf 25841409253391) (lf 25841409253391)) (node (lf 14094467220) (lf 5460866824533992112136) (lf 14094467220) (lf 14094467220)) (node (lf 1056891) (lf 7231970447087142141994) (lf 1056891) (lf 1056891))) (node (node (lf 1187857) (lf 1008885487810838544) (lf 1187857) (lf 1187857)) (node (lf 103915996995733) (lf 860264503768612872) (lf 103915996995733) (lf 103915996995733)) (node (lf 1892581) (lf 9002857859474782650376) (lf 1892581) (lf 1892581)) (node (lf 3326229) (lf 1044938474623041596) (lf 3326229) (lf 3326229))) (node (node (lf 6107144219) (lf 981883680853491736) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150619963546) (lf 882810540257738772) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13429788193594314408036) (lf 7305757406889440149516) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3490127)) (node (node (lf 6509830169) (lf 1116978477548437532) (lf 6509830169) (lf 6509830169)) (node (lf 1035941177349128326) (lf 882806688410271800) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9298276040563618513076) (lf 828753594659684388) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 89619861864464))) (node (node (node (lf 11208302727) (lf 117660831105088) (lf 11208302727) (lf 11208302727)) (node (lf 16107552912) (lf 9298086856935755857978) (lf 16107552912) (lf 16107552912)) (node (lf 9076798001593970114710) (lf 6124985639985762959368) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023647) (lf 1098971775352274986) (lf 2023647) (lf 2023647))) (node (node (lf 1187977) (lf 9297969740255699828752) (lf 1187977) (lf 1187977)) (node (lf 65424633258023) (lf 891787499385962504) (lf 65424633258023) (lf 65424633258023)) (node (lf 7852597349) (lf 6272559594774731063308) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 1044943972449714246) (lf 3162407) (lf 3162407))) (node (node (lf 51131384569877) (lf 1080966172666970136) (lf 51131384569877) (lf 51131384569877)) (node (lf 4362575901) (lf 105015708942372) (lf 4362575901) (lf 4362575901)) (node (lf 8855513644349823500462) (lf 1044912086343974924) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3375457)) (node (node (lf 1368103) (lf 9150404811357684154414) (lf 1368103) (lf 1368103)) (node (lf 12175328513094792527882) (lf 945863686705791044) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121131113) (lf 846777889042399268) (lf 8121131113) (lf 8121131113)) (lf 107214866432024))) (node (node (node (lf 5033287691) (lf 1135020366734786638) (lf 5033287691) (lf 5033287691)) (node (lf 6863008549520194945170) (lf 1117015860944044096) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 104576584825608357357895706) (lf 891787497707962376) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249050873) (lf 1044932977064902706) (lf 17249050873) (lf 17249050873))) (node (node (lf 7748434236364146507923) (lf 8265105194513416765456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558581) (lf 860280996711710732) (lf 35737953558581) (lf 35737953558581)) (node (lf 6912794663) (lf 1098955282677268492) (lf 6912794663) (lf 6912794663)) (lf 3359031)) (node (node (lf 846763051944411276) (lf 981902372551442456) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 532543) (lf 127558314950692) (lf 532543) (lf 532543)) (node (lf 16577896691) (lf 6789167512429386874900) (lf 16577896691) (lf 16577896691)) (lf 3285391)) (node (node (lf 1908903) (lf 837768491032854580) (lf 1908903) (lf 1908903)) (node (lf 16040714443) (lf 108864469696582) (lf 16040714443) (lf 16040714443)) (node (lf 2056315) (lf 1098981670956531748) (lf 2056315) (lf 2056315)) (lf 810737553593761820))))) (node (node (node (node (node (lf 155653) (lf 981874339434151964) (lf 155653) (lf 155653)) (node (lf 1908873) (lf 981883680853590068) (lf 1908873) (lf 1908873)) (node (lf 1974479) (lf 108858899685446) (lf 1974479) (lf 1974479)) (node (lf 8255135803) (lf 108857825738788) (lf 8255135803) (lf 8255135803))) (node (node (lf 11476770955) (lf 1117010366271782998) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 8043744299713359953998) (lf 1482805) (lf 1482805)) (node (lf 9224371956382669815962) (lf 1098953083654012936) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248952545) (lf 7231970454783723536440) (lf 17248952545) (lf 17248952545))) (node (node (lf 10182836931263069331474) (lf 9298167898639304491024) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 66524279136281) (lf 882782499154460684) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040911047) (lf 8560036924712169029644) (lf 16040911047) (lf 16040911047)) (lf 3211577)) (node (node (lf 778273) (lf 1008926169741606936) (lf 778273) (lf 778273)) (node (lf 1564855) (lf 860280998456541222) (lf 1564855) (lf 1564855)) (node (lf 16577880243) (lf 6936777493816350752788) (lf 16577880243) (lf 16577880243)) (lf 3506545))) (node (node (node (lf 1597587) (lf 1116988376039227438) (lf 1597587) (lf 1597587)) (node (lf 2885984269) (lf 9150593965840568942644) (lf 2885984269) (lf 2885984269)) (node (lf 16309215443) (lf 7248535644) (lf 16309215443) (lf 16309215443)) (node (lf 114852675792889672658419772) (lf 8560199068592405823526) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1171471) (lf 1135043456478969976) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 9150593984532266614870) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827023) (lf 6936804508817045258248) (lf 1827023) (lf 1827023)) (node (lf 3244301) (lf 101162318266424) (lf 3244301) (lf 3244301))) (node (node (lf 12282159239) (lf 819750793317302296) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 76973062479884) (lf 103916399648939) (lf 103916399648939)) (node (lf 7181262891) (lf 9002812825677532119052) (lf 7181262891) (lf 7181262891)) (lf 3260741)) (node (node (lf 1237135) (lf 8855247889082935050268) (lf 1237135) (lf 1237135)) (node (lf 1459221259480481796) (lf 882810542271004722) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136905641320629) (lf 8560172037099036901396) (lf 136905641320629) (lf 136905641320629)) (lf 3359103))) (node (node (node (lf 13221601413) (lf 102265520652346) (lf 13221601413) (lf 13221601413)) (node (lf 11745452199) (lf 8855446061760190873654) (lf 11745452199) (lf 11745452199)) (node (lf 5839151175) (lf 6789032397843495747592) (lf 5839151175) (lf 5839151175)) (node (lf 115457138689183988937637950) (lf 846770195682263082) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 9731956877) (lf 702640711002193936) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025301) (lf 105012487553032) (lf 134702591025301) (lf 134702591025301)) (node (lf 1925351) (lf 891787499184635912) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 891820484533469252) (lf 3359007) (lf 3359007))) (node (node (lf 12550643867) (lf 837769590141796376) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026781) (lf 909808494965243924) (lf 35738222026781) (lf 35738222026781)) (node (lf 7449960495) (lf 7305793435686459179020) (lf 7449960495) (lf 7449960495)) (lf 3293523)) (node (node (lf 15100813469) (lf 9150548916650155622428) (lf 15100813469) (lf 15100813469)) (node (lf 4765294601) (lf 101162318291000) (lf 4765294601) (lf 4765294601)) (node (lf 16712130803) (lf 882798990016725028) (lf 16712130803) (lf 16712130803)) (lf 1008885487810928656))) (node (node (node (lf 13355901063) (lf 131954482479168) (lf 13355901063) (lf 13355901063)) (node (lf 63225878454323) (lf 9298167921729048674362) (lf 63225878454323) (lf 63225878454323)) (node (lf 712729) (lf 7231790284410349322248) (lf 712729) (lf 712729)) (node (lf 2105473) (lf 9002839868166017318962) (lf 2105473) (lf 2105473))) (node (node (lf 3422773267) (lf 837748699823554576) (lf 3422773267) (lf 3422773267)) (node (lf 101717107957911) (lf 1044940126038065160) (lf 101717107957911) (lf 101717107957911)) (node (lf 7315693605) (lf 9002677717688710758412) (lf 7315693605) (lf 7315693605)) (node (lf 3359023) (lf 115455969427538) (lf 3359023) (lf 3359023))) (node (node (lf 86322065875085) (lf 119852807749656) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570810909) (lf 108858027065380) (lf 68723570810909) (lf 68723570810909)) (node (lf 1657395039200723052) (lf 765693303332306964) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3539297)) (node (node (lf 10847144912192639614982) (lf 8265123225404600696878) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14698504331) (lf 1044942878508122180) (lf 14698504331) (lf 14698504331)) (node (lf 136905775554793) (lf 101161244229668) (lf 136905775554793) (lf 136905775554793)) (lf 117658683621400)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080953531236483100) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959808043) (lf 1135006070465888308) (lf 3959808043) (lf 3959808043)) (node (lf 16174932113) (lf 1044957722653294666) (lf 16174932113) (lf 16174932113)) (node (lf 16980598971) (lf 1044946171204288548) (lf 16980598971) (lf 16980598971))) (node (node (lf 13624369291) (lf 1008926176385433690) (lf 13624369291) (lf 13624369291)) (node (lf 64325255864371) (lf 9298122896727891165262) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725987057693) (lf 6789167505832317108232) (lf 68725987057693) (lf 68725987057693)) (node (lf 3227907) (lf 8560136028093227171896) (lf 3227907) (lf 3227907))) (node (node (lf 10537312403) (lf 810733698323546136) (lf 10537312403) (lf 10537312403)) (node (lf 66524816023577) (lf 909832137485139980) (lf 66524816023577) (lf 66524816023577)) (node (lf 15503777959) (lf 7231889365801174908940) (lf 15503777959) (lf 15503777959)) (lf 3473723)) (node (node (lf 778263) (lf 1080987063388209176) (lf 778263) (lf 778263)) (node (lf 96718788228421268288241696) (lf 105014501408806) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9224480056519836713138) (lf 801722104780570644) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3309941))) (node (node (node (lf 2483101701) (lf 98966985769012) (lf 2483101701) (lf 2483101701)) (node (lf 7315218445) (lf 9298276004821570879540) (lf 7315218445) (lf 7315218445)) (node (lf 133605361377491) (lf 127556167499880) (lf 133605361377491) (lf 133605361377491)) (node (lf 141304224719037) (lf 9002812842170206535722) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5301985295) (lf 810727101253746704) (lf 5301985295) (lf 5301985295)) (node (lf 64324987297813) (lf 9150593986731289870426) (lf 64324987297813) (lf 64324987297813)) (node (lf 140752589668512) (lf 828737105475076104) (lf 140752589668512) (lf 140752589668512)) (node (lf 3375377) (lf 8560172059089269456956) (lf 3375377) (lf 3375377))) (node (node (lf 31337759285257) (lf 1008901980485435416) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001394393259) (lf 81370236092436) (lf 138001394393259) (lf 138001394393259)) (node (lf 16846250155) (lf 7453313345080875483148) (lf 16846250155) (lf 16846250155)) (lf 3162443)) (node (node (lf 1318945) (lf 9150404801462079504412) (lf 1318945) (lf 1318945)) (node (lf 5839118407) (lf 105015306584114) (lf 5839118407) (lf 5839118407)) (node (lf 139104933028021) (lf 891794097328144404) (lf 139104933028021) (lf 139104933028021)) (lf 89620667195420))) (node (node (node (lf 2617319431) (lf 1080966176089964602) (lf 2617319431) (lf 2617319431)) (node (lf 16040452263) (lf 9298276005921082507318) (lf 16040452263) (lf 16040452263)) (node (lf 118211661586583) (lf 7453115184498247565320) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105567) (lf 882798992701292586) (lf 2105567) (lf 2105567))) (node (node (lf 88520417976457) (lf 9297942718657935556624) (lf 88520417976457) (lf 88520417976457)) (node (lf 1098979476296319124) (lf 828737104602660872) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1990891) (lf 909801898767892488) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 107759388033092) (lf 3522847) (lf 3522847))) (node (node (lf 12550627467) (lf 981884780365135896) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860085) (lf 105013293449236) (lf 68723570860085) (lf 68723570860085)) (node (lf 16175194343) (lf 9002893890470824935436) (lf 16175194343) (lf 16175194343)) (lf 3490139)) (node (node (lf 303139) (lf 9150593952646429409308) (lf 303139) (lf 303139)) (node (lf 860229) (lf 1044940129527726140) (lf 860229) (lf 860229)) (node (lf 16577880279) (lf 93465736462372) (lf 16577880279) (lf 16577880279)) (lf 1116982327450206224))) (node (node (node (lf 1677860873) (lf 963883580894396494) (lf 1677860873) (lf 1677860873)) (node (lf 92487031319405306755432466) (lf 1008919572671742016) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8120967193) (lf 9002677715489687502856) (lf 8120967193) (lf 8120967193)) (node (lf 8658067521) (lf 7305793456577180106802) (lf 8658067521) (lf 8658067521))) (node (node (lf 12013707411) (lf 1008885487811166224) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418967) (lf 74774039224328) (lf 135801968418967) (lf 135801968418967)) (node (lf 16443580645) (lf 882782497342259212) (lf 16443580645) (lf 16443580645)) (node (lf 3522863) (lf 134148204101724) (lf 3522863) (lf 3522863))) (node (node (lf 103914654638229) (lf 138546787123224) (lf 103914654638229) (lf 103914654638229)) (node (lf 139100906021021) (lf 115461539381284) (lf 139100906021021) (lf 139100906021021)) (node (lf 1974505) (lf 882786895388770324) (lf 1974505) (lf 1974505)) (lf 3260771)) (node (node (lf 12282290311) (lf 6863008549512073887796) (lf 12282290311) (lf 12282290311)) (node (lf 1613965) (lf 107759388057668) (lf 1613965) (lf 1613965)) (node (lf 136905641238713) (lf 882808885621522468) (lf 136905641238713) (lf 136905641238713)) (lf 123158389325848)))) (node (node (node (node (lf 1335429) (lf 819750800632234030) (lf 1335429) (lf 1335429)) (node (lf 129204361715851) (lf 9298086853637220974644) (lf 129204361715851) (lf 129204361715851)) (node (lf 16175079569) (lf 115455097012306) (lf 16175079569) (lf 16175079569)) (node (lf 16846250171) (lf 7248511012) (lf 16846250171) (lf 16846250171))) (node (node (lf 1140957195) (lf 1135026965952036954) (lf 1140957195) (lf 1140957195)) (node (lf 29140480991253) (lf 8855446074954330406990) (lf 29140480991253) (lf 29140480991253)) (node (lf 1826911) (lf 8560054936911655288840) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 7748515317645549535288) (lf 3318163) (lf 3318163))) (node (node (lf 12147990677) (lf 927827290380009496) (lf 12147990677) (lf 12147990677)) (node (lf 16711622839) (lf 105012756447244) (lf 16711622839) (lf 16711622839)) (node (lf 13282196226605860044900) (lf 765688909715030028) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3408193)) (node (node (lf 1319063) (lf 1135039055815114776) (lf 1319063) (lf 1319063)) (node (lf 581699) (lf 882798991828877354) (lf 581699) (lf 581699)) (node (lf 13724936103172250681444) (lf 8560117993903508357140) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3424633))) (node (node (node (lf 4630618117) (lf 1135006073083625524) (lf 4630618117) (lf 4630618117)) (node (lf 7315365901) (lf 981884780365217846) (lf 7315365901) (lf 7315365901)) (node (lf 16443400341) (lf 1099005867393450088) (lf 16443400341) (lf 16443400341)) (node (lf 140754468946108) (lf 8560118005998136262698) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 13892706439) (lf 927820693310210064) (lf 13892706439) (lf 13892706439)) (node (lf 103916265447603) (lf 9298276029010826690656) (lf 103916265447603) (lf 103916265447603)) (node (lf 942183) (lf 846751502910849032) (lf 942183) (lf 942183)) (node (lf 3178773) (lf 8560181066288524214332) (lf 3178773) (lf 3178773))) (node (node (lf 3825410057) (lf 98960341893144) (lf 3825410057) (lf 3825410057)) (node (lf 7010609527555859234970) (lf 1004400583371014164) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7584194661) (lf 828739304498331660) (lf 7584194661) (lf 7584194661)) (lf 3293515)) (node (node (lf 6509830173) (lf 9150422815860589019164) (lf 6509830173) (lf 6509830173)) (node (lf 127008023044231) (lf 1098983324385181746) (lf 127008023044231) (lf 127008023044231)) (node (lf 16980549861) (lf 1044916484659019796) (lf 16980549861) (lf 16980549861)) (lf 783715955024183312))) (node (node (node (lf 4765048839) (lf 113260637044800) (lf 4765048839) (lf 4765048839)) (node (lf 1433745) (lf 1135009369000771642) (lf 1433745) (lf 1433745)) (node (lf 999917328870719638) (lf 630578721870413832) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056415) (lf 93465736871978) (lf 2056415) (lf 2056415))) (node (node (lf 10805715085) (lf 8264952072126085890064) (lf 10805715085) (lf 10805715085)) (node (lf 31339772796967) (lf 882780300131205128) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990819) (lf 9003056017858387312648) (lf 1990819) (lf 1990819)) (node (lf 3260709) (lf 909835983628353606) (lf 3260709) (lf 3260709))) (node (node (lf 1286173) (lf 1135007169977434136) (lf 1286173) (lf 1286173)) (node (lf 4362575925) (lf 105014769303588) (lf 4362575925) (lf 4362575925)) (node (lf 16040911055) (lf 9002902897670079692812) (lf 16040911055) (lf 16040911055)) (lf 3277149)) (node (node (lf 1400995) (lf 8264952088618760306734) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 891820484734795844) (lf 1663051) (lf 1663051)) (node (lf 16577650871) (lf 882803388063301668) (lf 16577650871) (lf 16577650871)) (lf 107214463729688))) (node (node (node (lf 1138699) (lf 1008919579315667022) (lf 1138699) (lf 1138699)) (node (lf 133603213615283) (lf 1117010363385823296) (lf 133603213615283) (lf 133603213615283)) (node (lf 51133398278219) (lf 828737101985251336) (lf 51133398278219) (lf 51133398278219)) (node (lf 8657969249) (lf 891810590002561074) (lf 8657969249) (lf 8657969249))) (node (node (lf 12013756563) (lf 8265069165716397735952) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 105012755988492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892455) (lf 76971988254732) (lf 1892455) (lf 1892455)) (lf 3375413)) (node (node (lf 720662262378037388) (lf 1080977167783411736) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1135011022429913244) (lf 14966030372) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7852679219) (lf 81371108507668) (lf 7852679219) (lf 7852679219)) (lf 3178861)) (node (node (lf 8486322024707295297670) (lf 8855256909476329340980) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12322920488879339945998) (lf 1004413780866187334) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1121531563521933496) (lf 103360267517988) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 138549404860440)))) (node (node (node (node (lf 1335431) (lf 963865988708352046) (lf 1335431) (lf 1335431)) (node (lf 1053937981793255562) (lf 8265123228703135580212) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12470404365078690807826) (lf 115455969452114) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 68727329366109) (lf 6936741474914936373286) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537246859) (lf 1135030262339436640) (lf 10537246859) (lf 10537246859)) (node (lf 33538930286613) (lf 9298276019115222040654) (lf 33538930286613) (lf 33538930286613)) (node (lf 778319) (lf 7305712368694143107080) (lf 778319) (lf 778319)) (node (lf 3227913) (lf 8560181064089500958776) (lf 3227913) (lf 3227913))) (node (node (lf 3691192343) (lf 1080949679992307736) (lf 3691192343) (lf 3691192343)) (node (lf 33539064487979) (lf 1044940126306500620) (lf 33539064487979) (lf 33539064487979)) (node (lf 1117024664621465828) (lf 7231925394598193938444) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3522881)) (node (node (lf 1269911) (lf 810733699129049116) (lf 1269911) (lf 1269911)) (node (lf 1630403) (lf 105014769844266) (lf 1630403) (lf 1630403)) (node (lf 13724936101522781798452) (lf 8560136008302017871892) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3375485))) (node (node (node (lf 9463472261) (lf 1008906383028650038) (lf 9463472261) (lf 9463472261)) (node (lf 61026049810471) (lf 1135007169977516086) (lf 61026049810471) (lf 61026049810471)) (node (lf 16376283284) (lf 630578717038575624) (lf 16376283284) (lf 16376283284)) (node (lf 1056879) (lf 7305757423382114566186) (lf 1056879) (lf 1056879))) (node (node (lf 1224988445433233416) (lf 1080943082922508304) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702859460787) (lf 630578720997998600) (lf 134702859460787) (lf 134702859460787)) (node (lf 1925349) (lf 7305793433487435923464) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 103361341521980) (lf 3391773) (lf 3391773))) (node (node (lf 3959644171) (lf 1008905279020367896) (lf 3959644171) (lf 3959644171)) (node (lf 9224227823600260169882) (lf 882786897200971796) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1957999) (lf 7748479264659274694668) (lf 1957999) (lf 1957999)) (lf 3539279)) (node (node (lf 4362346513) (lf 1134992876326354972) (lf 4362346513) (lf 4362346513)) (node (lf 1035945575395639430) (lf 1004411580903374904) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2023543) (lf 846767993437601828) (lf 2023543) (lf 2023543)) (lf 107212047908880))) (node (node (node (lf 13355786375) (lf 119857706909760) (lf 13355786375) (lf 13355786375)) (node (lf 1466419) (lf 8265123232001670463546) (lf 1466419) (lf 1466419)) (node (lf 794711) (lf 6272559592575707807752) (lf 794711) (lf 794711)) (node (lf 2023615) (lf 6936804531906789441586) (lf 2023615) (lf 2023615))) (node (node (lf 1319057) (lf 819734301314039824) (lf 1319057) (lf 1319057)) (node (lf 65424633159703) (lf 909801897895477256) (lf 65424633159703) (lf 65424633159703)) (node (lf 7047258181) (lf 6789068428839538032652) (lf 7047258181) (lf 7047258181)) (node (lf 3211559) (lf 9003056051943247773766) (lf 3211559) (lf 3211559))) (node (node (lf 51131384569869) (lf 1116994970222805016) (lf 51131384569869) (lf 51131384569869)) (node (lf 8389140541) (lf 105015977410596) (lf 8389140541) (lf 8389140541)) (node (lf 1974385) (lf 76973062455308) (lf 1974385) (lf 1974385)) (lf 3408225)) (node (node (lf 30239724199943) (lf 1008901980485582894) (lf 30239724199943) (lf 30239724199943)) (node (lf 12175328519691862294538) (lf 945863680263340100) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 66528306077753) (lf 882806686598234148) (lf 66528306077753) (lf 66528306077753)) (lf 10939269144))) (node (node (node (lf 5033385995) (lf 981902379597906006) (lf 5033385995) (lf 5033385995)) (node (lf 8929061901273753084066) (lf 1135030259721961536) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1126021967331868874) (lf 945830694041714696) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 17249050865) (lf 97863783383090) (lf 17249050865) (lf 17249050865))) (node (node (lf 1220629) (lf 9150548910053085855760) (lf 1220629) (lf 1220629)) (node (lf 31339772813337) (lf 860285394758287372) (lf 31339772813337) (lf 31339772813337)) (node (lf 16040927463) (lf 6789149493632830849036) (lf 16040927463) (lf 16040927463)) (lf 3408183)) (node (node (lf 846764701413179532) (lf 1008923970718318616) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 516155) (lf 12818677796) (lf 516155) (lf 516155)) (node (lf 16846332147) (lf 765693306687799316) (lf 16846332147) (lf 16846332147)) (lf 3375473)) (node (node (lf 12416508041) (lf 9150422829054728552500) (lf 12416508041) (lf 12416508041)) (node (lf 16040714439) (lf 122608834805830) (lf 16040714439) (lf 16040714439)) (node (lf 8389615707) (lf 891820483057057828) (lf 8389615707) (lf 8389615707)) (lf 837759151358033948))))) (node (node (node (node (node (lf 286725) (lf 981891931620196380) (lf 286725) (lf 286725)) (node (lf 15637880969) (lf 1008905279020466228) (lf 15637880969) (lf 15637880969)) (node (lf 1695889) (lf 122608834936902) (lf 1695889) (lf 1695889)) (node (lf 16980599027) (lf 1044943972181000228) (lf 16980599027) (lf 16980599027))) (node (node (lf 13624254603) (lf 1117010368419266646) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286643) (lf 8265105228598277226574) (lf 33538930286643) (lf 33538930286643)) (node (lf 68725987057755) (lf 747672311108517896) (lf 68725987057755) (lf 68725987057755)) (node (lf 1157563659344281824) (lf 7453331383668640809016) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 10182836929063844724740) (lf 9150666003643397701648) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35737953542169) (lf 891817738975625228) (lf 35737953542169) (lf 35737953542169)) (node (lf 16040911015) (lf 747674511205515276) (lf 16040911015) (lf 16040911015)) (lf 3359035)) (node (node (lf 221207) (lf 1080983764853276696) (lf 221207) (lf 221207)) (node (lf 1564847) (lf 882796792805621798) (lf 1564847) (lf 1564847)) (node (lf 16846315731) (lf 7231925398996240449556) (lf 16846315731) (lf 16846315731)) (lf 3539313))) (node (node (node (lf 7158066364012550996100) (lf 1116999921649516590) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315218469) (lf 9298167918430513791028) (lf 7315218469) (lf 7315218469)) (node (lf 14430134419) (lf 14966161500) (lf 14430134419) (lf 14430134419)) (node (lf 114852675792889672658288700) (lf 1044926380263669798) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3154255887) (lf 1135043458626453624) (lf 3154255887) (lf 3154255887)) (node (lf 33538661720085) (lf 9298167937122211463254) (lf 33538661720085) (lf 33538661720085)) (node (lf 1843297) (lf 7231952413996934955016) (lf 1843297) (lf 1843297)) (node (lf 3260685) (lf 1044936275868319800) (lf 3260685) (lf 3260685))) (node (node (lf 14429642887) (lf 95661806960664) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648923) (lf 1098983321835044876) (lf 103916399648923) (lf 103916399648923)) (node (lf 16040943819) (lf 6936804511016068513804) (lf 16040943819) (lf 16040943819)) (lf 3293509)) (node (node (lf 1564823) (lf 9150395794262824747036) (lf 1564823) (lf 1564823)) (node (lf 1876165) (lf 882803389875388466) (lf 1876165) (lf 1876165)) (node (lf 16980549875) (lf 882786898073387028) (lf 16980549875) (lf 16980549875)) (lf 3383707))) (node (node (node (lf 13221666949) (lf 927843788759089210) (lf 13221666949) (lf 13221666949)) (node (lf 11745452175) (lf 9150593966940080570422) (lf 11745452175) (lf 11745452175)) (node (lf 7986667591) (lf 6936606350433440595976) (lf 7986667591) (lf 7986667591)) (node (lf 2105595) (lf 9002857878166480322602) (lf 2105595) (lf 2105595))) (node (node (lf 9731956877) (lf 8264843985735028801552) (lf 9731956877) (lf 9731956877)) (node (lf 134702859460757) (lf 74773166325768) (lf 134702859460757) (lf 134702859460757)) (node (lf 1990887) (lf 8560181037701221892104) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 8560181070686570725444) (lf 3408159) (lf 3408159))) (node (node (lf 14698127515) (lf 100059853537304) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311931) (lf 1044940126843371540) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449927727) (lf 882782498953134092) (lf 7449927727) (lf 7449927727)) (lf 3342681)) (node (node (lf 15100813457) (lf 8265123215508996046876) (lf 15100813457) (lf 15100813457)) (node (lf 860231) (lf 1098983324787834936) (lf 860231) (lf 860231)) (node (lf 16712130791) (lf 891806189405683748) (lf 16712130791) (lf 16712130791)) (lf 1008895936393117712))) (node (node (node (lf 13356032135) (lf 136350381572160) (lf 13356032135) (lf 13356032135)) (node (lf 32439284424723) (lf 9298276008120105762874) (lf 32439284424723) (lf 32439284424723)) (node (lf 8120885273) (lf 7305577260705321746440) (lf 8120885273) (lf 8120885273)) (node (lf 8658067577) (lf 8560136024794692288562) (lf 8658067577) (lf 8658067577))) (node (node (lf 5570453523) (lf 8264979093723850162192) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669491) (lf 1044909887320743944) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852564549) (lf 765688905285795852) (lf 7852564549) (lf 7852564549)) (node (lf 3408175) (lf 1044950569519480914) (lf 3408175) (lf 3408175))) (node (node (lf 103914386186389) (lf 123151745286168) (lf 103914386186389) (lf 103914386186389)) (node (lf 8389107741) (lf 122608834625572) (lf 8389107741) (lf 8389107741)) (node (lf 1657395039200723048) (lf 801722100888141844) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3162467)) (node (node (lf 12282355879) (lf 8855446057362144362542) (lf 12282355879) (lf 12282355879)) (node (lf 8634058124478159274122) (lf 1044942872669577284) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905775554745) (lf 1044936275599491108) (lf 136905775554745) (lf 136905775554745)) (lf 117660831105048)))) (node (node (node (node (lf 1106053) (lf 1134996726765027356) (lf 1106053) (lf 1106053)) (node (lf 7181033515) (lf 7896134304032744914996) (lf 7181033515) (lf 7181033515)) (node (lf 1974497) (lf 111063493083210) (lf 1974497) (lf 1974497)) (node (lf 16846315739) (lf 111057922768932) (lf 16846315739) (lf 16846315739))) (node (node (lf 13624500363) (lf 1080983768276009050) (lf 13624500363) (lf 13624500363)) (node (lf 33538661834789) (lf 8265123242996786741326) (lf 33538661834789) (lf 33538661834789)) (node (lf 1567320846489067610) (lf 6936741458422261956616) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3260675) (lf 846777892263657528) (lf 3260675) (lf 3260675))) (node (node (lf 12147925139) (lf 819740897712504856) (lf 12147925139) (lf 12147925139)) (node (lf 11511308769138242387992) (lf 909804096918732812) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 9076870068535266164902) (lf 7305676342096147333132) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522875)) (node (node (lf 778255) (lf 1117015860944044056) (lf 778255) (lf 778255)) (node (lf 11806492703664705601568) (lf 860285396771553322) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 2007157) (lf 9002812830075578630164) (lf 2007157) (lf 2007157)) (lf 3342709))) (node (node (node (lf 4630585349) (lf 927840490224205876) (lf 4630585349) (lf 4630585349)) (node (lf 4093943821) (lf 837769590544482358) (lf 4093943821) (lf 4093943821)) (node (lf 8929206034056095482002) (lf 127550597431391) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140754468946164) (lf 6936804527508742930474) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 11745222795) (lf 819734300642705424) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025198314593337380) (lf 9298276025712291807322) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 876645) (lf 9002839845076273135624) (lf 876645) (lf 876645)) (node (lf 3457297) (lf 882808888305942588) (lf 3457297) (lf 3457297))) (node (node (lf 1677893641) (lf 1116988373152940056) (lf 1677893641) (lf 1677893641)) (node (lf 102816351084699) (lf 122605478903828) (lf 102816351084699) (lf 102816351084699)) (node (lf 15772246187) (lf 7748461250260765179916) (lf 15772246187) (lf 15772246187)) (lf 3195211)) (node (node (lf 2214830105) (lf 9297978754052024352796) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821735768159698950) (lf 1044940128856637490) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712114405) (lf 8560199058696801173524) (lf 16712114405) (lf 16712114405)) (lf 113260637044803))) (node (node (node (lf 4764803079) (lf 1116994973108994106) (lf 4764803079) (lf 4764803079)) (node (lf 16040452239) (lf 927843783054721082) (lf 16040452239) (lf 16040452239)) (node (lf 135804116164759) (lf 7748263089678137262088) (lf 135804116164759) (lf 135804116164759)) (node (lf 2105535) (lf 8560181056392919564330) (lf 2105535) (lf 2105535))) (node (node (lf 9731940489) (lf 6715425569931664982032) (lf 9731940489) (lf 9731940489)) (node (lf 1098981675319574676) (lf 1004403881100640264) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1925315) (lf 1044909887320719368) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 1044942872938086468) (lf 3178789) (lf 3178789))) (node (node (lf 14698111115) (lf 1008906378532012056) (lf 14698111115) (lf 14698111115)) (node (lf 4094124061) (lf 81371108990996) (lf 4094124061) (lf 4094124061)) (node (lf 16175194319) (lf 891789698207891468) (lf 16175194319) (lf 16175194319)) (lf 3539291)) (node (node (lf 319523) (lf 9298167905236374257692) (lf 319523) (lf 319523)) (node (lf 565257) (lf 1044957721713770556) (lf 565257) (lf 565257)) (node (lf 16577880247) (lf 1098971775351734308) (lf 16577880247) (lf 16577880247)) (lf 1134996725959720976))) (node (node (node (lf 9739988966106397196292) (lf 963883583041880142) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102816619602099) (lf 1117005965339246656) (lf 102816619602099) (lf 102816619602099)) (node (lf 991257) (lf 747672307484622856) (lf 991257) (lf 991257)) (node (lf 8658034801) (lf 8560172053591711318066) (lf 8658034801) (lf 8658034801))) (node (node (lf 14161191059) (lf 1116971880478670864) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 1098953083654496264) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15638241477) (lf 891789696731217932) (lf 15638241477) (lf 15638241477)) (node (lf 3162419) (lf 1099005860212736104) (lf 3162419) (lf 3162419))) (node (node (lf 103914654638221) (lf 963883575726948376) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100905971869) (lf 122609640030244) (lf 139100905971869) (lf 139100905971869)) (node (lf 2105585) (lf 891794094777729044) (lf 2105585) (lf 2105585)) (lf 3309923)) (node (node (lf 15503646887) (lf 819754092523339828) (lf 15503646887) (lf 15503646887)) (node (lf 13557596300) (lf 1098986074036666436) (lf 13557596300) (lf 13557596300)) (node (lf 1153058410315284712) (lf 891816085010481188) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 131952334995480)))) (node (node (node (node (lf 1597573) (lf 837765199141748782) (lf 1597573) (lf 1597573)) (node (lf 129205167022219) (lf 8265105214304626065460) (lf 129205167022219) (lf 129205167022219)) (node (lf 131956429406352) (lf 1044950575089516626) (lf 131956429406352) (lf 131956429406352)) (node (lf 16846119099) (lf 127550597431332) (lf 16846119099) (lf 16846119099))) (node (node (lf 1946296333) (lf 1080987066810892384) (lf 1946296333) (lf 1946296333)) (node (lf 64324987412517) (lf 9150593980134220103758) (lf 64324987412517) (lf 64324987412517)) (node (lf 794719) (lf 765686710691774472) (lf 794719) (lf 794719)) (node (lf 3326211) (lf 8560172056890246201400) (lf 3326211) (lf 3326211))) (node (node (lf 12147925125) (lf 963856087935844376) (lf 12147925125) (lf 12147925125)) (node (lf 16711622837) (lf 76972190040076) (lf 16711622837) (lf 16711622837)) (node (lf 16712016103) (lf 9002776796880513089548) (lf 16712016103) (lf 16712016103)) (lf 3440961)) (node (node (lf 1319055) (lf 1135043453861691416) (lf 1319055) (lf 1319055)) (node (lf 614467) (lf 93464864456746) (lf 614467) (lf 614467)) (node (lf 112434676557187077582389300) (lf 828743702544842772) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3449251))) (node (node (node (lf 2483200005) (lf 100066497396790) (lf 2483200005) (lf 2483200005)) (node (lf 1351139265865875468) (lf 1008906378532094006) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 16443285653) (lf 134153237332076) (lf 16443285653) (lf 16443285653)) (node (lf 139105000128700) (lf 828755797172748330) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 13892968591) (lf 963849490866044944) (lf 13892968591) (lf 13892968591)) (node (lf 101716973740181) (lf 9298276037806919712880) (lf 101716973740181) (lf 101716973740181)) (node (lf 942187) (lf 8560136001704948105224) (lf 942187) (lf 942187)) (node (lf 3277077) (lf 8560199080687033729084) (lf 3277077) (lf 3277077))) (node (node (lf 1269787) (lf 927840484519739416) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 860288693830090772) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389533805) (lf 9002839847275296391180) (lf 8389533805) (lf 8389533805)) (lf 3342667)) (node (node (lf 2214797329) (lf 9297996768450533867548) (lf 2214797329) (lf 2214797329)) (node (lf 1035945575865442498) (lf 860290895269298232) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16980549813) (lf 9003056024455457079316) (lf 16980549813) (lf 16980549813)) (lf 819744752043212816))) (node (node (node (lf 9597689991) (lf 113262784528448) (lf 9597689991) (lf 9597689991)) (node (lf 1974447) (lf 7896134307331279798330) (lf 1974447) (lf 1974447)) (node (lf 1108007568553951382) (lf 9002641686692668473352) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056383) (lf 1044928579286925354) (lf 2056383) (lf 2056383))) (node (node (lf 1187981) (lf 8855247882485865283600) (lf 1187981) (lf 1187981)) (node (lf 31339772796951) (lf 1004410478170505224) (lf 31339772796951) (lf 31339772796951)) (node (lf 8929278100447367282850) (lf 1098953083654602760) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 1044943972181180486) (lf 3309861) (lf 3309861))) (node (node (lf 33537050976269) (lf 102258876825624) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221977629) (lf 105015306240036) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040911023) (lf 8560199054298754662412) (lf 16040911023) (lf 16040911023)) (lf 3342685)) (node (node (lf 1466531) (lf 9150395804158429397038) (lf 1466531) (lf 1466531)) (node (lf 12175328519692063694914) (lf 1004411581708681284) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9150697582724241866934) (lf 1044932977064558628) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 107214597963800))) (node (node (node (lf 5033271307) (lf 1080977171206242382) (lf 5033271307) (lf 5033271307)) (node (lf 102816619585683) (lf 1008926169741606976) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398212635) (lf 846751500763168776) (lf 51133398212635) (lf 51133398212635)) (node (lf 8657969217) (lf 8560199075189475590194) (lf 8657969217) (lf 8657969217))) (node (node (lf 14161240211) (lf 9150512881256066826256) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 76972189581324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047274535) (lf 1044912086343516172) (lf 7047274535) (lf 7047274535)) (lf 3391797)) (node (node (lf 846764701413228692) (lf 1117005965339246616) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 138551150198940) (lf 127556167467044) (lf 138551150198940) (lf 138551150198940)) (node (lf 8255332403) (lf 1098959680723779604) (lf 8255332403) (lf 8255332403)) (lf 3244397)) (node (node (lf 1515687) (lf 9150404814656219037748) (lf 1515687) (lf 1515687)) (node (lf 12322920488879339913230) (lf 945864779774967878) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1153058410315186360) (lf 1044938474622779428) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 138551552344088)))) (node (node (node (node (lf 1204363) (lf 981880387217866798) (lf 1204363) (lf 1204363)) (node (lf 1053944578863022218) (lf 8855419039062914973748) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12470512451469747699730) (lf 1098993770618060882) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727329366077) (lf 6936804525309719674918) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537279629) (lf 1135030264486920288) (lf 10537279629) (lf 10537279629)) (node (lf 64325524332597) (lf 8265123247394833252438) (lf 64325524332597) (lf 64325524332597)) (node (lf 1843423) (lf 8560090965708674318344) (lf 1843423) (lf 1843423)) (node (lf 3260681) (lf 891813888537444408) (lf 3260681) (lf 3260681))) (node (node (lf 5838921751) (lf 1116978477548142616) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665770) (lf 1044912086343999500) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925227) (lf 7305712370893166362636) (lf 1925227) (lf 1925227)) (lf 3547567)) (node (node (lf 1269903) (lf 7600869292068403839004) (lf 1269903) (lf 1269903)) (node (lf 1663171) (lf 1098971775352168490) (lf 1663171) (lf 1663171)) (node (lf 13724936103172250566708) (lf 846758101054357524) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3391869))) (node (node (node (lf 10000343173) (lf 1008913531129298998) (lf 10000343173) (lf 10000343173)) (node (lf 11142112669538808283150) (lf 8265069186607118663734) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 134154513055892) (lf 6124949611188743929864) (lf 134154513055892) (lf 134154513055892)) (node (lf 1007727) (lf 7453331375972059414570) (lf 1007727) (lf 1007727))) (node (node (lf 1224996691971784716) (lf 1116971880478343184) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 134702322573461) (lf 1004379691844468744) (lf 134702322573461) (lf 134702322573461)) (node (lf 1990885) (lf 882780299929878536) (lf 1990885) (lf 1990885)) (node (lf 3473693) (lf 1044938474891575356) (lf 3473693) (lf 3473693))) (node (node (lf 6107389979) (lf 1080962874132037656) (lf 6107389979) (lf 6107389979)) (node (lf 1548349) (lf 891817739512496148) (lf 1548349) (lf 1548349)) (node (lf 7584211051) (lf 8560136003903971360780) (lf 7584211051) (lf 7584211051)) (lf 3162451)) (node (node (lf 6509830161) (lf 7896134290838605381660) (lf 6509830161) (lf 6509830161)) (node (lf 8486466157489704943750) (lf 1044940129259290680) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121147479) (lf 1044926379994693668) (lf 8121147479) (lf 8121147479)) (lf 927831143100301328))) (node (node (node (lf 11208351879) (lf 123156241842240) (lf 11208351879) (lf 11208351879)) (node (lf 32439284441139) (lf 9150566947541339553850) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120967255) (lf 6567707497755597504520) (lf 8120967255) (lf 8120967255)) (node (lf 1958111) (lf 7231952437086679138354) (lf 1958111) (lf 1958111))) (node (node (lf 1204243) (lf 8264961079325340647440) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 1004413776705437704) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7047258149) (lf 6936642381429482881036) (lf 7047258149) (lf 7047258149)) (node (lf 3309863) (lf 1098987168515063878) (lf 3309863) (lf 3309863))) (node (node (lf 85835946946058649289785356) (lf 1135009369000722456) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723839311901) (lf 107764957872164) (lf 68723839311901) (lf 68723839311901)) (node (lf 62129856946281) (lf 1044912086612508684) (lf 62129856946281) (lf 62129856946281)) (lf 3473761)) (node (node (lf 56628540203047) (lf 1116988373153087534) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 1004418178778546244) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121131065) (lf 891813885987192868) (lf 8121131065) (lf 8121131065)) (lf 13086752792))) (node (node (node (lf 5033517067) (lf 1008923975214694486) (lf 5033517067) (lf 5033517067)) (node (lf 8929043885775664726162) (lf 1117024657037197376) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 999919527894007962) (lf 74772964999176) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 17249050849) (lf 1044932977333436466) (lf 17249050849) (lf 17249050849))) (node (node (lf 29139004497941) (lf 8265123208911926280208) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279136309) (lf 860288693293219852) (lf 66524279136309) (lf 66524279136309)) (node (lf 16577798375) (lf 6936723446222775697420) (lf 16577798375) (lf 16577798375)) (lf 3424567)) (node (node (lf 270363) (lf 1080981565829988376) (lf 270363) (lf 270363)) (node (lf 516151) (lf 7248535588) (lf 516151) (lf 516151)) (node (lf 16443662547) (lf 8560054943508725055508) (lf 16443662547) (lf 16443662547)) (lf 3408241)) (node (node (lf 15637733513) (lf 9297996781644673400884) (lf 15637733513) (lf 15637733513)) (node (lf 13893165199) (lf 1044943978019749958) (lf 13893165199) (lf 13893165199)) (node (lf 8389615675) (lf 1044942872669356068) (lf 8389615675) (lf 8389615675)) (lf 89620667170844))))) (node (node (node (node (node (lf 155655) (lf 1008895937198424092) (lf 155655) (lf 155655)) (node (lf 127555698213000) (lf 1080962874132135988) (lf 127555698213000) (lf 127555698213000)) (node (lf 16175079631) (lf 945866978798223434) (lf 16175079631) (lf 16175079631)) (node (lf 16980599019) (lf 108858899480612) (lf 16980599019) (lf 16980599019))) (node (node (lf 11476787339) (lf 1135024766928781398) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579237) (lf 8855401038958056620110) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332555816989) (lf 747672312182259720) (lf 53332555816989) (lf 53332555816989)) (node (lf 3162371) (lf 7748479288848530505784) (lf 3162371) (lf 3162371))) (node (node (lf 10182836931262867980292) (lf 9298275985030361579536) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524816023605) (lf 891789698409218060) (lf 66524816023605) (lf 66524816023605)) (node (lf 16577781959) (lf 6789167508031340363788) (lf 16577781959) (lf 16577781959)) (lf 3391803)) (node (node (lf 221199) (lf 1117012562409111576) (lf 221199) (lf 221199)) (node (lf 11806208975238779568160) (lf 1004410480183771174) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16846315699) (lf 7305712375291212873748) (lf 16846315699) (lf 16846315699)) (lf 3178869))) (node (node (node (lf 872488965) (lf 1135002774548742190) (lf 872488965) (lf 872488965)) (node (lf 4093992973) (lf 9150666023434607001652) (lf 4093992973) (lf 4093992973)) (node (lf 16309248211) (lf 134153237332060) (lf 16309248211) (lf 16309248211)) (node (lf 114852675792889672121417788) (lf 6936777505910978658346) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5301739535) (lf 702640708586242064) (lf 5301739535) (lf 5301739535)) (node (lf 64325524299813) (lf 9150666042126304673878) (lf 64325524299813) (lf 64325524299813)) (node (lf 12987084341976450695200) (lf 7305739390291907379208) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293453) (lf 1098979471933669432) (lf 3293453) (lf 3293453))) (node (node (lf 14429905047) (lf 927837185984806936) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393267) (lf 1098955282677751820) (lf 138001394393267) (lf 138001394393267)) (node (lf 16040943787) (lf 7231952416195958210572) (lf 16040943787) (lf 16040943787)) (lf 3342661)) (node (node (lf 1826967) (lf 9297969746852769595420) (lf 1826967) (lf 1826967)) (node (lf 1613957) (lf 1004410480989077554) (lf 1613957) (lf 1613957)) (node (lf 139104933028069) (lf 9002893894868871446548) (lf 139104933028069) (lf 139104933028069)) (lf 3441023))) (node (node (node (lf 882786900221427845) (lf 1008908582051905594) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 16040452267) (lf 9298167919530025418806) (lf 16040452267) (lf 16040452267)) (node (lf 5839052823) (lf 7231754255613330292744) (lf 5839052823) (lf 5839052823)) (node (lf 2105591) (lf 7305793452179133595690) (lf 2105591) (lf 2105591))) (node (node (lf 9731956873) (lf 9297861653864642740240) (lf 9731956873) (lf 9731956873)) (node (lf 846777897163571348) (lf 122604673597448) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1892547) (lf 891787500258377736) (lf 1892547) (lf 1892547)) (node (lf 3473695) (lf 891820485607211076) (lf 3473695) (lf 3473695))) (node (node (lf 12550627475) (lf 927841584031383576) (lf 12550627475) (lf 12550627475)) (node (lf 4094124085) (lf 1044916484390510612) (lf 4094124085) (lf 4094124085)) (node (lf 7449731119) (lf 8560172032700990390284) (lf 7449731119) (lf 7449731119)) (lf 3391835)) (node (node (lf 123156108116112) (lf 9150566931048665137180) (lf 123156108116112) (lf 123156108116112)) (node (lf 581641) (lf 882810542942093372) (lf 581641) (lf 581641)) (node (lf 16712130775) (lf 93464662720548) (lf 16712130775) (lf 16712130775)) (lf 1008885487811190800))) (node (node (node (lf 7305658333200028598407) (lf 136352529055808) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 92484965266054652776169490) (lf 963883575726948416) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 991329) (lf 666607517815701512) (lf 991329) (lf 991329)) (node (lf 8658067569) (lf 846774593728774194) (lf 8658067569) (lf 8658067569))) (node (node (lf 10134659219) (lf 9150422809263519252496) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 1044957718224109576) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852564517) (lf 828739301008506892) (lf 7852564517) (lf 7852564517)) (node (lf 3457327) (lf 127550597431388) (lf 3457327) (lf 3457327))) (node (node (lf 103914386186381) (lf 131948912050200) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399665309) (lf 111057050353700) (lf 103916399665309) (lf 103916399665309)) (node (lf 1657395039200706664) (lf 828743699055018004) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3195235)) (node (node (lf 11745419399) (lf 9150593962542034059310) (lf 11745419399) (lf 11745419399)) (node (lf 1663173) (lf 1044957722250641476) (lf 1663173) (lf 1663173)) (node (lf 141303956283625) (lf 101162317971492) (lf 141303956283625) (lf 141303956283625)) (lf 119859854393368)))) (node (node (node (node (lf 1138821) (lf 1135014318951071772) (lf 1138821) (lf 1138821)) (node (lf 102816082649227) (lf 8265069185507607035956) (lf 102816082649227) (lf 102816082649227)) (node (lf 1843345) (lf 111057922941002) (lf 1843345) (lf 1843345)) (node (lf 16846315707) (lf 1044950569250865188) (lf 16846315707) (lf 16846315707))) (node (node (lf 7453250302387237781643) (lf 1117012567442522202) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538661834773) (lf 8855419053356566134862) (lf 33538661834773) (lf 33538661834773)) (node (lf 1567305453124927516) (lf 7231889363602151653384) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3285391) (lf 9002857885863061717048) (lf 3285391) (lf 3285391))) (node (node (lf 99516339626117) (lf 837755296490422296) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639157) (lf 945860934504169484) (lf 12416639157) (lf 12416639157)) (node (lf 1908841) (lf 765688908641288204) (lf 1908841) (lf 1908841)) (lf 3350935)) (node (node (lf 86441664369572614215221262) (lf 1135030259721961496) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806492703664705568800) (lf 860288695306485802) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 68727597867061) (lf 6936804515414115024916) (lf 68727597867061) (lf 68727597867061)) (lf 3252619))) (node (node (node (lf 1409392645) (lf 963877534721294388) (lf 1409392645) (lf 1409392645)) (node (lf 7315365925) (lf 9150422830154240180278) (lf 7315365925) (lf 7315365925)) (node (lf 16443400389) (lf 127558314983528) (lf 16443400389) (lf 16443400389)) (node (lf 1153060609606975676) (lf 7231952432688632627242) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 13892706443) (lf 837748699420622864) (lf 13892706443) (lf 13892706443)) (node (lf 93091568025198314593337364) (lf 9150666047623862812768) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 942181) (lf 7231970428395444469768) (lf 942181) (lf 942181)) (node (lf 3490065) (lf 7748524327043827548220) (lf 3490065) (lf 3490065))) (node (node (lf 3825410069) (lf 1135002771930857496) (lf 3825410069) (lf 3825410069)) (node (lf 138001260109995) (lf 860280997248581652) (lf 138001260109995) (lf 138001260109995)) (node (lf 1126030764498567338) (lf 828739303424589836) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3244363)) (node (node (lf 2214830097) (lf 837755296893321244) (lf 2214830097) (lf 2214830097)) (node (lf 127008023109831) (lf 1044957721042681906) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905641205941) (lf 1044916484390486036) (lf 136905641205941) (lf 136905641205941)) (lf 89619861536784))) (node (node (node (lf 2617368583) (lf 1116999922454822970) (lf 2617368583) (lf 2617368583)) (node (lf 131403384971431) (lf 1008908577555349562) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116066455) (lf 630578720796672008) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056439) (lf 891806191956049962) (lf 2056439) (lf 2056439))) (node (node (lf 9731940489) (lf 810727102059282448) (lf 9731940489) (lf 9731940489)) (node (lf 1098981675520925844) (lf 860290892048072712) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1925283) (lf 74774039199752) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 9003056050843736145988) (lf 3195173) (lf 3195173))) (node (node (lf 14698373275) (lf 1080963973643681816) (lf 14698373275) (lf 14698373275)) (node (lf 8389107771) (lf 1098983322371915796) (lf 8389107771) (lf 8389107771)) (node (lf 16040943823) (lf 8560181039900245147660) (lf 16040943823) (lf 16040943823)) (lf 3178845)) (node (node (lf 417827) (lf 9150666010240467468316) (lf 417827) (lf 417827)) (node (lf 7046995977) (lf 105015977803836) (lf 7046995977) (lf 7046995977)) (node (lf 16577781975) (lf 828760191729549348) (lf 16577781975) (lf 16577781975)) (lf 95668450738200))) (node (node (node (lf 9731907719) (lf 981897979403911246) (lf 9731907719) (lf 9731907719)) (node (lf 100617462112403) (lf 1135020364117164096) (lf 100617462112403) (lf 100617462112403)) (node (lf 1549304248956272664) (lf 765686706262540296) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8658034785) (lf 9002893911361545863218) (lf 8658034785) (lf 8658034785))) (node (node (lf 12013723795) (lf 1134986279256588304) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 860268902083624972) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443547845) (lf 909804095509135372) (lf 16443547845) (lf 16443547845)) (lf 3309875)) (node (node (lf 103914386137229) (lf 981897974504865816) (lf 103914386137229) (lf 103914386137229)) (node (lf 103916332548252) (lf 12818546724) (lf 103916332548252) (lf 103916332548252)) (node (lf 1990771) (lf 81370034765844) (lf 1990771) (lf 1990771)) (lf 3342691)) (node (node (lf 15503515783) (lf 7896026217641687826484) (lf 15503515783) (lf 15503515783)) (node (lf 1695823) (lf 1098986069003329604) (lf 1695823) (lf 1695823)) (node (lf 9445854497302812360888) (lf 909830483788398628) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 136350381572120)))) (node (node (node (node (lf 1138823) (lf 95668450885678) (lf 1138823) (lf 1138823)) (node (lf 837765199679471754) (lf 8855401024664405458996) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1728595) (lf 1044957723190165586) (lf 1728595) (lf 1728595)) (node (lf 9298289549712696230074) (lf 1099005860212703268) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9887580933094851559428) (lf 1117015863829921888) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64324987412501) (lf 9298167932724164952142) (lf 64324987412501) (lf 64324987412501)) (node (lf 778331) (lf 6789203534629336137736) (lf 778331) (lf 778331)) (node (lf 3350935) (lf 882806689282687032) (lf 3350935) (lf 3350935))) (node (node (lf 810733704834072708) (lf 981870486713761816) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136351858475188) (lf 122604942491660) (lf 136351858475188) (lf 136351858475188)) (node (lf 16712016101) (lf 6789203536828359393292) (lf 16712016101) (lf 16712016101)) (lf 3473729)) (node (node (lf 1564833) (lf 6715425576528734748700) (lf 1564833) (lf 1564833)) (node (lf 680003) (lf 1044940128319766570) (lf 680003) (lf 680003)) (node (lf 13724936103172250681396) (lf 9002839851673342902292) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3187075))) (node (node (node (lf 4630683653) (lf 107214598045750) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 1080963973643763766) (lf 1433647) (lf 1433647)) (node (lf 16376283332) (lf 134148204101727) (lf 16376283332) (lf 16376283332)) (node (lf 140754468896956) (lf 9002839863767970807850) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 7600842263877932630150) (lf 981863889643962384) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702591025331) (lf 127558314950719) (lf 134702591025331) (lf 134702591025331)) (node (lf 106994141370981130044981282) (lf 846751503984590856) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293461) (lf 8560235109484052758588) (lf 3293461) (lf 3293461))) (node (node (lf 3959660571) (lf 963869282075574296) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 860290892853379092) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389501029) (lf 7231970430594467725324) (lf 8389501029) (lf 8389501029)) (lf 3359055)) (node (node (lf 4362346521) (lf 1008892084880932892) (lf 4362346521) (lf 4362346521)) (node (lf 963883583311200390) (lf 882810542673657912) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443547829) (lf 1098959680724369428) (lf 16443547829) (lf 16443547829)) (lf 837759150552727568))) (node (node (node (lf 10134560903) (lf 117658683621440) (lf 10134560903) (lf 10134560903)) (node (lf 1974417) (lf 8265069188806141919290) (lf 1974417) (lf 1974417)) (node (lf 1108007568553853078) (lf 666607514057605128) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023663) (lf 9003056036550084984874) (lf 2023663) (lf 2023663))) (node (node (lf 10805715081) (lf 9150395787665754980368) (lf 10805715081) (lf 10805715081)) (node (lf 30239992635415) (lf 891817738707189768) (lf 30239992635415) (lf 30239992635415)) (node (lf 7315726437) (lf 666609713080860684) (lf 7315726437) (lf 7315726437)) (node (lf 3326245) (lf 108858899660870) (lf 3326245) (lf 3326245))) (node (node (lf 51129237020685) (lf 1008908577555300376) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311925) (lf 122607492284452) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040714415) (lf 8560235083095773691916) (lf 16040714415) (lf 16040714415)) (lf 3318163)) (node (node (lf 10773348927598900822020) (lf 819750793988456494) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12175256455500754599946) (lf 909834883244310596) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2039929) (lf 1098976173398310948) (lf 2039929) (lf 2039929)) (lf 102265520603160))) (node (node (node (lf 2885804043) (lf 1117005970372755534) (lf 2885804043) (lf 2885804043)) (node (lf 133603213631667) (lf 1080987063388209216) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357961242) (lf 882780298319003656) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8657838145) (lf 909824988512075826) (lf 8657838145) (lf 8657838145))) (node (node (lf 14161436819) (lf 9298086833846011674640) (lf 14161436819) (lf 14161436819)) (node (lf 1515577) (lf 860278797688422412) (lf 1515577) (lf 1515577)) (node (lf 7449927719) (lf 76973061996556) (lf 7449927719) (lf 7449927719)) (lf 3424565)) (node (node (lf 846764701413228684) (lf 1135020364117164056) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 138551150149788) (lf 127550328922148) (lf 138551150149788) (lf 138551150149788)) (node (lf 7718199347) (lf 6936723450620822208532) (lf 7718199347) (lf 7718199347)) (lf 3342701)) (node (node (lf 1368201) (lf 9297978767246163886132) (lf 1368201) (lf 1368201)) (node (lf 13893198023) (lf 1004418178912763974) (lf 13893198023) (lf 13893198023)) (node (lf 1153058410180968632) (lf 103361341259812) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 783715955829489692)))) (node (node (node (node (lf 1335435) (lf 1008901984982138926) (lf 1335435) (lf 1335435)) (node (lf 8633913991695749628042) (lf 9298140896832749518900) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12470512453668770955282) (lf 127558314950748) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727329235005) (lf 8560136018197622521894) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537246853) (lf 1117024659922944112) (lf 10537246853) (lf 10537246853)) (node (lf 31339638464533) (lf 9150566962934502342742) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827035) (lf 801715507710803976) (lf 1827035) (lf 1827035)) (node (lf 3293449) (lf 8560199078488010473528) (lf 3293449) (lf 3293449))) (node (node (lf 12282159251) (lf 1134992876326060056) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 1044957718492545036) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315742795) (lf 8560090967907697573900) (lf 7315742795) (lf 7315742795)) (lf 3178821)) (node (node (lf 1564827) (lf 7896017197248293535772) (lf 1564827) (lf 1564827)) (node (lf 1728707) (lf 860288695843356722) (lf 1728707) (lf 1728707)) (node (lf 139104933028083) (lf 9002857866071852417044) (lf 139104933028083) (lf 139104933028083)) (lf 3416479))) (node (node (node (lf 13221568645) (lf 1116999922186387510) (lf 13221568645) (lf 13221568645)) (node (lf 11142328850567594852366) (lf 9150512902146787754038) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16376168596) (lf 6272523563778688778248) (lf 16376168596) (lf 16376168596)) (node (lf 1007711) (lf 846770194608521258) (lf 1007711) (lf 1007711))) (node (node (lf 1224996691971784712) (lf 1134986279256260624) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 103916265447573) (lf 666607518017028104) (lf 103916265447573) (lf 103916265447573)) (node (lf 1876163) (lf 8560172030501967134728) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 9003056046445689634876) (lf 3490077) (lf 3490077))) (node (node (lf 10537361555) (lf 1116991671687872536) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026805) (lf 891794096455729172) (lf 35738222026805) (lf 35738222026805)) (node (lf 7584211023) (lf 846753703007846412) (lf 7584211023) (lf 7584211023)) (lf 3227987)) (node (node (lf 6510092321) (lf 8265069172313467502620) (lf 6510092321) (lf 6510092321)) (node (lf 581701) (lf 1044957721445335096) (lf 581701) (lf 581701)) (node (lf 8121147447) (lf 828755793682972708) (lf 8121147447) (lf 8121147447)) (lf 963859940119330832))) (node (node (node (lf 13355835527) (lf 123158389325888) (lf 13355835527) (lf 13355835527)) (node (lf 63225610018867) (lf 8855446063959214129210) (lf 63225610018867) (lf 63225610018867)) (node (lf 6510272537) (lf 6789068426640514777096) (lf 6510272537) (lf 6510272537)) (node (lf 1958079) (lf 8560118010396182773810) (lf 1958079) (lf 1958079))) (node (node (lf 3422724115) (lf 9150404794865009737744) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 1004418174752014344) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852630117) (lf 8559955859918876213260) (lf 7852630117) (lf 7852630117)) (node (lf 3326247) (lf 1044946171472969802) (lf 3326247) (lf 3326247))) (node (node (lf 85837127663781805736280084) (lf 113254932676632) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094074909) (lf 107758515421220) (lf 4094074909) (lf 4094074909)) (node (lf 13577380161132323242088) (lf 9003056020057410568204) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3490145)) (node (node (lf 10846928735012479320070) (lf 8265069182209072152622) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698537163) (lf 107758515617860) (lf 14698537163) (lf 14698537163)) (node (lf 8121032761) (lf 909828284765110308) (lf 8121032761) (lf 8121032761)) (lf 113260637044760))) (node (node (node (lf 9597722763) (lf 1008923977362178134) (lf 9597722763) (lf 9597722763)) (node (lf 8929061900174174208146) (lf 1135039055815114816) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1126021967331868826) (lf 1044909887320260616) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 17249018097) (lf 9003056040948131495986) (lf 17249018097) (lf 17249018097))) (node (node (lf 83417800140907063963435012) (lf 8855446040869469945872) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737953558553) (lf 860290892316508172) (lf 35737953558553) (lf 35737953558553)) (node (lf 15638257863) (lf 7231871351402665394188) (lf 15638257863) (lf 15638257863)) (lf 3506487)) (node (node (lf 270359) (lf 1117010363385823256) (lf 270359) (lf 270359)) (node (lf 516143) (lf 134153237332004) (lf 516143) (lf 516143)) (node (lf 16443662515) (lf 765693307761541140) (lf 16443662515) (lf 16443662515)) (lf 3457393)) (node (node (lf 1515657) (lf 927840484519837748) (lf 1515657) (lf 1515657)) (node (lf 8781650092016033906830) (lf 1044943972181205062) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332411) (lf 107759387836452) (lf 8255332411) (lf 8255332411)) (lf 927831143905607708))))))
set_option maxRecDepth 524288 in
private def p25261 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ce23abc1d31e21099e0e78266871f0de41c7423f86fe08fa1eec39507b91d2e0dd8f00894f125425342e186fa0b820f1c1cd03c507860e681e083bf07340ef424186fe090211ec37f04790f661ca83d885bb0df416e431d86f60c720ebc1cb03ad09ae0e7826a8e3b0de4777438b86f20e2a1c4c37907110e1e1bc8386883b0e5c20e43ad87260eb220cc3970831106e1cb841a88f3125c23c43f389360fca361c71d0d851c6e38e871a8e1b1c7438647018e3a1c02375c71d0dd51ac638e86b0831f1d840c746bf8ec21afa39cc7610e711c3e3b0874a8d5f1d84357400b8e1e002a36bc70f0dad1aa638786a88de31c3c37846918eae1a42353c7570d4d1d0e3ab87428eff1e043bf46e78f021b9a370c7810dc11bde3ca86f68ef31e7c3ce47478f3e1d1a383c79f0e0d1bd63cf86f48ed71e943b546958f4a1a5239bc7a50e6d1c163d287048df31e9437c476f8ef21e223a9c7790ea51d463c787508e5f1e3c39746a38f1e1a8a381c7990e051d963cb87648d0f1e5c343473d8f2e1cf2321c7a90c851db63d386428ed71e8c32144b78ed612da3b4c769096d1d9e3b384b68ecb1d9425b46cb8ede12da364c76d096d063e364818e8d8f1b1c0c746c38d96063a34ac6c3031d002e34a800a8d231a44005468d8d1a002a345c68b00151a1e343800a863f0dec18f432186f60c8223bc49708ed0fc624d83f087eb126c1fa43d7872a0f5a1edc39507b50f561ca83d4883f0e5c20f4f8f83a63e3a7c4c3811f113c5e24f8f169f07074c7c14f3b87023cea7bdc09d1ef53e5e0de8f5c9e8719dc7a14f538b123d4a792c3911e493e560e184aa9e7f0dec79f4251870a09421ffc4a307fd085e0e982168437074c10d421983a6086223dc49f08f50f961ce83e485df0e0c17742f387060bca17ac38305e90cee1c0833a866b0e0419a433387020cca0f9c1d103e508760e9821c84f3075413c427d83aa09f2216c39f08590eee1cd83ba88b3128422c44578942115a22ac4a108a90bb61c182ec85e30e0c178428183aa0a0213dc1d504f509fe0ea827e843f074c10f43b987360ee21dac39b07690ede1cd83b688a3128422844538942114a241c49f090511fe24f847e88fb127c23e4481893e12021dec39b07793dd60e98f749e431284790417b83aa05ea795c3831e553e4e27585b89bc310c46f046c58d8a063a7c8c4c50b711bf63ca86fc9f1f0914043821a9f1b1adc3c543bd80ca142c1de40b1816202b40124f8b83661d8c0af86c18e3a1b027c4c60b066915262a5854909a91e4e3ca879298cf3e24633815902b630e2633cc6702aa313a7c4cc61188a055c6594f878c8e193c3164f7f9efe26e41a089b29f0b25a41a0895a9f070e7429684d49f03010478a433787020cda284c5090a0a1982134c1cf04d13dfe1a6835914a13cee30583368ee319ec79d469f8eae1a7a371c7710dc53df605282409ef707041b58f7686730e0419c4f798702182c19c4f77828605da7bac52d011a08727b9c6650b1e18927b8c5550aa213527b7c91d012a22f27b6c133025a336a1fcc3f907c935e6645812d1af127d677e8f6d1ede27b418589f49edf0bfc1818a089edb3bf449f8931060224ca7b5c64f0c8a17d27b4c3810af615fc19d4f6780660e8e27083a28e4b1d5c39246b78eae1ada7b2c7270d731c3c35c46178986131430b4f638f3a1e7c3be438d8cd20de40df835b07193d862a085350ac53d7e335838a9ebb125433984a69eb73d2433c86609eb30e6c25184a107793d5e09681048ddb1e5c3764f559eaa139c2718ed09eab37fc26f8e009ea703dc21642df86fa0b7a7a1c3791e853d463888f4f8f4a1b8a7a6c75b0d771e7c35d4f4b8ee21cda7a4c6070c0a13527a3c5250ab13d1624a81bf1e86129c38c875f8ec21d7a7a1c1bf071d3d0602080e700493cfe301813d063d3cf61c086131e77152433044ab893a12aa79cc5a90c6105ee2c480f704f905e60bc819102f53cde14b80df020d3cd626e81d69e671b3c34cc7990d3117de30586608be717dc32385f29e6319ec3164f2f8c36166a796c39107451dd63c78774819705b406580a08c3b0a9c30e859a9e57174c09382f08e571cac3cb871e9e53005c0078f27819e01c2792c4e5006e0e8a791c0e1020d3c862e9812708a93c7e1cb857101c2107a78ec1071e371b4c35ac7790d693c662f185e70cc13c5e304847e9e2b020c0504f1381ce045a788c0830486086a787c117003a039c06880a081cf03a407381a89e1b128c2ab83fe9e1708a46e346379bea08a46e446358c6a191431b4efb83aa0af477d46df9bd608a46e146978d2e1b7a3b8c7a50ef51d063cb872a8d1f1a3c3a046898d121dc2394c6890e513c26397878f0e7d1cce33385648db71e6436d46938d261cca36cc7970db13c1e060875d0d5b1e043564f05824204940124f038246047c0124f01814a02fa77fc37907193bf677e8eff06120bf44a24eff9dfa28e417d89689dfb0c1c17c830512a13bee075857f04f93be60c9819b02ed3bde0ca819d02ed3bd677b8ef51df237e41438e689def3bdc14e82850532375a77cc28b0542374277acef51def3bdc14882a71b9d3bde6f4828d1cc53bd66ec8e5b052a3a3a779c05d00c206a2778cef11de6009c0158cd69de73bc462b803118713bc6014802f006a30ea777c1bf0715) (q (ReplayFast.packedGroup 6 0x2cf65828bf9167942fe2358a9ca14b136414b90a4a17b117c55550bb89ce42e614a81d6a16f126c055818ea16b22b418088b097f3055c5fc50a58ae64292859c7430da942c61c18385215f142c03281f2a15b130c00b81f2a1571b5c0eb50a980b60eea853c07d0a460f6a852c5d90b31427e0a9909e8b2b1b4c3b7859493af275c1818924a147036403850a187020e0c07bc0f70b120a0284fc61906e9427653e8303146d426e1c290998ad6096284bc381070a42525c5c16f06dd2d462bf827a95ef2bdc5a84b83933626641a289a695ef0e041c28b8b044a08c45c18af7212b020c10b5093806a041478dcf1b03ad424621a85f0a11f13fc1dd508d8aee039420e508b825e0412844c93b210f24e42428940a10b193432d85f4a1071dbc36950818ae6166283fc3570f1d41f61bd85fd0ed541ee33a900b83763f3a2c3c587201541e62d285b31ee141de255864708ad0fce05583f2a0eb0274839c1c102ed3cce79981d6a0e3053c30a847ea0df19e42d485f0a0db1a042f8506b8d023e52834c6e1071d419e2e882f4a0cb19a424284a6a0c71a0425549a5837a2692830c36504163fda137cf03004a09bc178505f8a7e158a7a0c08303a63d02170c303023616fc170505da0ba3a942ee8eeca0bb17642ef8ea695472a8c4c6846112f52a8e231846d1545416e2348467123903d623480f4a0b3049c22c5057890a247a82ac5fb1e7103d6233845b12fd03c607a80f10351414e2108450a0a3044c0b8504f836e0d5c3358305071541361c081430351412e0a18338a09305141f08480a08f26542428986a03707941284fa9837e1c447d4411d823a406a822c3412087082c7e350418a36081a81fc16b01cd40f614190231de940ee19090351dfd40e60df820b0682180c09e8fa9206f0c8481ac7070e253d467a8823ea0270dac8095033837e3ea279dc1431e751b1e36380bca06300ec050502f884211527b0c1af1ec20572816c04b03c540ae295821c9ff706cc7fd50298bf6189a813c03d00e1409609f810b02e53cfe12e8f3ea04703ac13c5021824e115a4f0c0a7014a278279cc6691e713cde79b84a6a0334064210864f08fd407e1cf839d08f940760a18174a037170416f5019884211f422a83e31e09405e0a6848093f714fc35586af0e6e1e0c4fd50158032045a777c667035e14d404a8eeea00f01a405f4f7d9efa02fa52ec5fd0bf629727f4c6c102c13eae29a8faa9fcf01040504fe38d121d9a345c72f0d153f2601e8f1100493ece1ac8a08944f141c1dd4a238c123eca508c21b042e14b47e4475b8e8e1d6a504ceff02c21afc38c49a5814e02f246bc8d70822235c20789a493ab04fc0a08024934b288c4d281bf1411269651188d7080a28444d280ab13a9269646b84051422289c7f38fe3134a070404e8a09200e3ea24d2ca2711ae10145088fe3134a28241ac8fa89fc714fc33987190e2e1ce43bf89fb87ea0f142b248d79fc6103446b46c78d5a1b1a46bc8d71fd2235c7f18a2713f62822809c1431ef1404609f810b02e93e7621a83ec9457191c327863293f719d47f38f9d1f5a0d041ad89fb1456403e33e9002a01b172c33043f38a8e0fca805c5830cc140262a3823ea00f3ddc1a089faa00b184c19c50038c1618ca7dcc35d1f7140067be80bc9fff029405e4ffd8cae09427fdc48b0cd2129a7fcc35d1fad3fde09b85fd06413fd63358ff29fcf3f9c7f14ff39dfe189c7f8c7790e253f9e2068fe69fdf18247db4fed84160c827f5c67d0955275612989d49fcf3f8c513833d081e282446b867503763f9a7f4c1bb14113f9e7d68f9d8e2e1dfc38c87390d5e3e727f2c1451f653cbe0df8f2e9fc7288c234893e9fc3027c08881729f9b19d47e64fdf9e9e1aaa7eecf0305e53f5605583f49f3b3f547ce4fdb8a6a3bba7ecc48b1f4d3f5e0d8848b1e5d120e30a84829f4f06cc04a8f971f4e1d740c386ad01793f562008a110a7e3f4e05383f5079215927e8c0a51f9f3bfc37080bc9f9b3ebc7e5cfa10ac53f260a784808d8b1aec36246c18d821e827e3c13d0c060c827e2c1610d7a02f27e1c5a50c593f06104823e9f7f0f7c23e4fbd87d610e279ccf39094d3eee3708efe9f7319ac77f4fb7828a12027dac50b077511e609c84890bf611e27d9c3df09013e9e0d98fa69f57199c7d58f969f3f17f43ce854104161dec7a787051f3e08fa7d8c3df0c77053c30a84808acf195c22b45618ace18ec2b04faf83623eb27d5c75b0eba1de43bf8faa9f5b19d477f4fab8c4e18f42b146e18d5e1c6211aceff046a1b8438b4fa98cee3bfa7d3cf971e9a0582797c6771e5d3e963bf85649f4714fc1d583f49f431c6c3c24f9f830e0c827cec0bf014e10045084f9b894e3e663af87828d631ac405f4f7d8e6e1aaa7b1c54704813d8606086bd8d5a1af27afc68f0e453d5e2fd84769e8b3d8c3134f398c4e3cde3bc875a9e5f3cbc77f4f35813a05ca797c7190ebe129a788c05500ae06a2787c6910d913c1e7838f969ddf02f42b186b18d621e123d4c0a7017d1e9e09385d31e42108c17a80f704fd1e9607b858904fd1e8e0208f0e87f30e741fc479f80523d5a3cec6671ec11e6626f8f2e8c3b139c30e479786f23d123b8c6070ee11e561bf8f7c8f1f0de47af43a387220e8a3c4c1cb1e69032e01d80ca8f0300dc79b47618cf2) (ReplayFast.packedGroup 6 0x2d4c1354b318ae2039485990c2965f0c8c13f4b1380ea147c1ec4ad18ba6416251cc0310056311a2edcafb1626176c2198b0e8bb713a401c85db128a24c67af8f2c8bb72c84239822516150c6e098843d17162b4418d85db17220a341498b368bb713a401c8b3117420a940eb86d50d6e176c2d88b2f166219340cb819f021205d4255905b0de311b44e545db965e0e0c5d68b9f0de20c5a18dc2cd147224c418d85db17412cbe0ac8baa863713a401c831b169e2f4406f81d70daa1adc0838159184d0c6e56b838107062d6459b9097165e0f2c18d8b4513d60b4c59a4b598ae613a401c8ad70706037c5ac81d70d9a1b4c376876f04d2166416985d7062e2ed25acc0df0ae613a401c8b5903ad24c64988afe96b31b3436a86d30dda1adc3b7826b0f020d442cd4ad1971604c421e8ad109d200e45c68b58975b04bc0844ba389d200e40eb4b5995f62bbc57e80df0526075c36a86b721152b460988b8b09d200e421e8ba315f62bbc06f829315a22c9478d8b5895a315cc14980df15a12e8e0988b8b087a2e3251cca3916620aac5d94b8da12e2e445c68b4b05262ec25c6cb8d044a2cba5c6c293044a2e325c8c4e921a12d6616083810706041c0a98b58971704c45bdcb01212e436a5acc3730b520c5a5aac4e70ae6075c1348b538dda1b32568c03509ce2b440eb4b399f721a5634a8710941306c45044ad187021b5436986b70ede041c84f859a94730a541498b4e928b03942bb841e926308bc59046f18bd60f2c5d645db8442425c5c64131887a2d740988b5916ba08040ff8b75079e2b0a03bc26b0de21b2a027c1cd00ee013c0054131967204c220ec473083d04c65aa85db15e62ca44a2893115ae0b4c17b864d032e0e0c32d841d16fe17c425585dd026604c44fa8a39148a2b0c1648677067a0e0c51c838513b22bcc0678fd111bd107656b82d308662dac2bb80e504d21bbc3a18463083925161c08283050a2e2c5ad493196522b5c16982f70c9a0e0c32d893101ca2dac2198b7f0be217744a8493196522b5c1698af301aa2b445a98b6b005a15dc13486ef0e86107c1c1893107020e0c0898943128a22b4486813d06863d825a9cad705a62b445b5857704d242c43774ad195ae0b4c2198b7f0ae609a437687870bba16622edcb5501be00dc144812f020a1ad43918f2c8a4316d41ba443d8a422e445ae85db050610f45bf82bd05762ca45f18b2916b600dc79687270d722b4221ec52116ba2e4457985db16a6433421e4b5396f6132c8648b5317462ca415c822916b52e8e8508b6b0ae20a0c792878b0b36186c5b745dba1420e041c190230bb52e462908b5d167313845bd4ad1820e05645b745218a4213a42718be88a4314845c88ad117b2428460e90c5182a2ce401c8ba29673428460a80e100720e041c18c310afe2ce41408bbd178a004400c81d70daa1adc082812b00e22b8a862c0390402431415581d70daa3c963928f24a18b00e48628bc587020e0c141829f04f615fc5e24c1d968a307459ac2011669307660e8b370532434260ec381070630742bf82bb04f5307617b8039169e435c8624bd997222f6406a8aee97b32f645688bed80720a7c8624be381ba307221ec58d214210f25eccad100722e4485080d5161e2bbc57e8ba316722c925e3c49908392ede27f90ac97470aac5d14b3987020e0c2bf82b704f52b465c885212142096c5f18b0117b22ce401a8bc721362b445d1c1d70ae2038436686d50da61cf435b876f083a0414232859895a302e412d8bc7006a2b5c5d18bed056e2edc0eb86d50d3e42ac0668ad0a157012c095806c978f0a0c1558ba297230e041c190cd2046132c15c90dd16022f1c864822117211e36855878c92470c041858922a1930e041c290c8a1bb0e0c1c090230506434601c90c583ae1b54858c7251e5942b62b5851a8a430f2c290461d8022006485145db84f615fc21e452184b60e041c185210506408c5d182ab167114868508bd9072e2b5c27a81cd07020e0c1c285db04f2408c13d801d167215bc2658035043e1e245c886cd0eca14845f445db9602176c3c480351672425c15c90d08bb72c041c286d30d9e1dbc344861d15a2176c2ad90ac8bb72fa456b84f507020e0c28985db17da15fc14080191e4f00ec79350ad819a096230ecbe915ae13d403486cf0d121b4c3b78b010c3a144c2ad8af781aa2bda30ec50f15ae07642ed8bed056e081a2edd0a117b2176c2b88bb7056618745e34bf988e60f6a57bc38504b12b5e8628af7215a2b5c5fc822304622e6a5fccaf7215a431457c822516412b5e1f58af703ee437457b8bf921622b5a86ecaf7215a431486dcb91044a2fa25fccbf9185643145fc8af7044a42b45cb50d980ea0f62863d0c7005a009c58050c795a200cc55c50c5a1b2431c1f58b5c96172be48628b0aa1b32bcc5bd90d904562d4a86cd0ad15ed431e5fc8b7515ee42c486350d785420aac59a50d58996087a60ec0e107020e0c85082810afe3072869c2a103ad2b5e1e083cf15ad42b61c08383070a08648568216a1a32e441108bc6a19f039434350cd87020e0c0758280a197132c2dc4ba387020e0c5f68b511745431e1e083cf218d4326041821ea18f07dc56b50c587020e14296808d043d42ce859841ca18700ac14a8788a107420c3cc50c185261e225fcc1f915ed))) (q (ReplayFast.packedGroup 6 0x117c44b50c984ba0aba7e9c53f014e1c6438b86af0e721dfc7e980be8a9f153c26a4fb3836619dc7d947978cee1e5a862c5350cce158a861c0a70a7e0fd285fc083043942f632486510c59416633c85eca0af16c42f95023827206cc0b04ff786020bfc4c64c258462309220ec0e108393f8e15b827c9f9f15f42164f5381c2424a78ec57f0b713c1e01a8f1d03ad31760b78f8098670c8c1704c27853e075a25ac473096a2e7a60fc01d00220282318c36b0c61305e06a8f80981705bc7f34c01806a309a5f3c5a906ed2efe01a8104975f020c10d4b8996f2317449d4b7988ba11ac49b4a9f88862a7a5a4c1bd1e0d2d060b78376963f035478a4ae79fc6144a03bc0e50aee01da55bc61b0b25251617990229273007408b478184b207d4128474d81d6045a3a4c2a111ad1c9e15f83768d1b013c1e883c5158230bc5a0465395be30bc5fb459995ba30bc5f94493872a15d407284928aeb11cc4a242e18afe03ac15e827e809f013c49c8be6809f0fac027842f182e194c21a8b49025a2b9c6178c010886307c24e84a10332068458f817302ae11a44e0404f85c2013c1f58be685c330cc0278be7163e0b8482c857507ce302a2bacc1f00ea30bc60083930732194c250849f08e6305c7a98431175e2d240e7829701be00bc0ab812f020e2efc359868700a607ec5c442e185c2302c02783e717cd0b86573804f17ce0b8460f44938d1e1a32170c65320b204b42398b490862305a027d0571f9e013a028c0510d0d013e82c8c3309ca3cb4391876f0e3e1bb43938653156e1284249849f182e0e7c7a98baf0ae6013c5a482e116f21662170cc1f186615cc329846508d62de424e84a10b36285424481131381013e2b986b909ca0e4414b878101be166c2cc81ad027215d41358269091211dc1a8811b0e921d3437e870d0d860b840278ff6a0b3194c325849d0942196424f85ed20b242f454f5059893a128424f8465217d3f3e20b83a1086d2de614a8b789f4b147c23983d4985f12842518c1c927324e41df8c00979b023429683e4973315fc13f493f802e028249cc4a109460f341db805b15cd24a62d889408ca724e4329849d131e116c49449399f9e307c24e849f0ca6262449c819903422e645e6817506c20b0c49f4b999f9e307c24e849f0ca6262449c82c11e4a41646178fa502de2d245bc822505262e641918bae9f4b3e9458f509f9fe2188a82cc2c106e13f3e60f849d093e194c4c48c331f9e2d2482c8f25213e05bc58f8b79052a2ebc1118b9921630c8c1b8509f983e194c82c8f2518662f341538b78a0b33f3c5a48c1f093a127c329811313113f3e6198c1f093a127c329898902a624e40cc81a101f605d47e7828305662ebc5bc80df006a139c78dcf1b01fd3f3e60f865318663c941558b789e4b127424f90888ca72de43298b491f9e427c494893f05262ebc82c8c172162307c3298b491f9e24fc1498baf20b2305c24f85a91eb2302c2398f25130d4166250849f18613d66250849f09460ed41db84c3002e0f92329cfcf183e24a424f84a30ca62de484f8433086a30bc60b8be709c6110c01c8f2d18021c7c82c873d003a00640758f59175e130c4a283e508e6302a859c32306dd194e5bc865302de2c7c1188c2e8ca7194c3258632a0b3128c2508117001a0eda7e7cfcf1271411e2da86309f1b3e342cd4fcf8ca6192c3198bbd858218b249cc6530c962ef4316893884e30bc4179827103da135249cc64b0cb22ef42f78c33183e127424f8fcf2166411c82c84850b1e24e282ccbbf20b22502859c98f1276163c4c64fcf983e12743258659177a17bc6198bbf21663f3c2ee898c9f9f127424f8989033206842518485208e25dc337811302e605d4048809d067a22fc4b581bd014e3f3a859c49f0c9619645de85ef18662efc2ee8986977b307c24e849f216624fc86185b513132ef4862898309162622862c4870912263a861d0b3127e2efc60f81990342430c0898174a187069c32c849f06da0aec17890c31296258c18085b1130d430e24e849f218625944a683010b622632861c48512d6254c18085b1208d24fe60f8929093a127c49d8939090a25042d4845d127d42ce5df8929034e128432c84a316f20a7c1438b49175e3bec21982f3077a305c858c443180124a624e84a1093e24a45df897912f6307c2438485122a260485985a90b6a42c44bf50b38ca6192c25086590bde18c44bf836d216324dc1838960a01302ac804509f8ca6192c316508b8b6a18b282cc2a116f1415e01c8b789ea302ac2a38f509fe719d429f81bb1f6b3d0c1c74fa584622de27b0c67507113d0e7d2871692532de4250849d12f6128c4b682f7125225f429f86730aca1e1438d8f4312c124a612b825512c222d44948677037e0e3c05387190e221abc7a78fff044640227afcff10c493c9624e84a108c2119c236897a98bb119450a4c31873e3d4a613c2ab03ad307602d83b6982b19f47ca4bf98c2a053c19c4be386ba0d444aa4bd98cd617ec7f945758aea17f41354bc580ca3ed25dec91720ae24625d9c67f0be917de33d85f6975b055c63e4bab80a607825cfc07517f12e36383831e9717088c64a4b5996b20a5414b8c5696b331741558c70896b12d420f4b5389fe0ee25a7c27f168b132c10e474386463dd2377c7430ddd2cde191821c966b) (q (ReplayFast.packedGroup 6 0x1d460cd847e8e431d4439051c782ae041c00480969f3719cc7cd85628a0b471c8d8424f8a0a093a8e6cde71a66088c71a51cb845608cc6e04c3f987e08ac1188c6ea3933eb48e3cfa1234922063f6888108be2252270c4dd1dd9136e27084db1c29471626e84e309d23b328e1c2bf087d166e2b9859aa38315c42cd518f8686463a7e6c3591f9930fe61f8225187546fe1808946a37b088c72a4b8b98a62e2c64051bb9bfe392c1108eaca37301340258d00a347138c0eb519b89c23d52645cc8b044a31ca717ce2f044a376a32fd1a30cbd3d0e33a8f431f5d463e09b8a0894630c0c51849ab9d4a08c46f2470ba33626aa373c70b0dce402232fd18f0cbd46de69e82311be946d669f8e43044637da8cdc30b233546ce10590089fef14442b24b8d8cae140c8ab9188948b3fdc522830b129920de41b8b8ca36319d41c7519988ae03d241bd199061620da7cccf990ac1290e52182ff131546be08982cea35b04b46c751ab8b5617ba8d4c5ab0be1157e33a855f234f3e847d64271861e458413851a58cea158a8d1d18f036e06c448c49b1a3460d141ae89b0a347298c1a189cca32f17ec09c848908ed26ae4d582ff123929167fb8a44945f256c17f8a2e971b465c3f849b3971a0d141ae89b2971b27441a18a649497265417f8a4a8e1b2e34877470186f616fc17e825d0c861c0438691a1a1de06160c2831e83c723bc1b188ce80a7014c0f1519f822605e25c6cb8d0df5453e0c984aa86930d241a589baa16b029c05289de9f87453c7e18548a08f1944324904691bf06dc0d688c28613363c72d82931bb10c1e46f830711da0c244584307860a0c1c45e48df91ae233c18588aa875b014c1d648db807601c2463c8c7216a0c2c18188da918f23b445e82ff11bd2306463835706ba2302463c8c706aa23621d8c3b100cd03b60768436a33b1e9417084389f8719443248fc2a3372444180890c928725541808942a33320dc18087d4a32f219c17f883e9b5f36bc70882931cf10e2e338838aa32b26dc527835114f52a9e5539197232a262a8cbc46b08ca2a828cac45d12f9464e2bf827ca293253c1808966a13b452484e5191884a11528c7c1bf036606e4488518da31a0f2c1e88caea31b3aac1e68cb4a317408407a51898a060ed20e2c1c509552a8e00d8017001a07ac781806681eb03d455146c1a2aa1b0276ac33f06aa0d5c4da465f92ca06b44db465d8cbe194432e864921e2457c25d85589d933b541e18ec8a30f020403f81a8a30b010c050518380be0ee28c0c527043545fe04481a8a2fb10dc0768116a2f7074c0ea885b2242210a8bcc0170771296e2fd8a5aa2ef118449b48378fba0c0c41b51758e721c628b9c01b077145c626284cb0ab145be18288d6a1ff0cd487f8336a2cf459c17a516d884611528b5c19b1e2d45a618a85b120d9459e0cd833aa2cb010408b51638b6a42f28b0c1d103aa0bba8afc4fb0a35153e2a9854ea2bb09cc19b515ba0f242f28acc42322af11542288125077145561cf839b08a1454e0ea839f0b1213528a8ce05078637f2360cf0508ad057e2fd81390c4a1b040af4f0781c23c1a8a7c5b32179450e1879142a29b0c8c10c514384da3caa88fc12705e93e2e7c584a696032c048a1914d1c2d2d665ac911ea29b0a5c1558dd4993b31fc14a8c9ca297064423f4aaf88d211b4557514986160bfc524514783360bd28a2c11b21dd450e5808d70a2830f3c1e48dfa9e673ccc036513f80723cb289ec5b709e144ee2db83a509e10eb627c83ac9da70f247695139824e0bca89bc01900e144d6015803118a544ce6ae8c5307923542898ccd11d9a0f0c76c4bab89f22eaa88ec0f3223944be0d8835d0f1d1d1e3a387129b5736ac1e48db2a25b04e47f490289d8f3b1c66383bf19813b1e1e683c71d8d2cd62b98b3496b32d646358293194144ae19182caa25310848384d21852a3482553caaf1322117c553512786460dd286dc6d921b52cbe15d8b2ea233020488c5125807e01c2891c05708b144860a7833aa23f2d64641511d864a09fa88dc421086d24fe006893ea22b376c88a8c72a233059c050510d8082443288bd11718ee0efc63c5117878e0f346fd5107801e441a704cc830786382288ac3c31bb91e663cc8e10a2270ca410e511181d609f2887c3c9079e3b1a886c16f022e0074050510b80b62d4a884c143066d093e127855895cf13d45735107802e01c2882c2e3220703bc13e510180b60ee287fc089043501de1cb80768927073c24943f98a4a0fe22edc43d0bb52ade26f8ab696ab0a545aa5055890a41527cfc34f1f3d3f460dd8fd0a047121c81150fd819a40c2613c035184d43ee0198f2c8bef0e042fb50b786fe42da7ecc3651fb1437609190dc9f730d647d74a39807228e27b3c1b11f710e461c88f668e3b19dc38e50f9a1f243ec4288343101943ee1a2835d0ff543e6421886906a21ff287bc1d503a643d61b8837721e7050c19d50218ba64082878c4fb09fa1982877c5bf05bd43b621090eb828a11fa874c29f0546320a871c60d21c5439e03183b6a1cb066c0c98172a1c70514215847ea1c3140c1dc50df80be06a286ec1eb05e5436e27a81e096032c0473f82ab1b112c0614a82931b69176e2ed8b008fcb161c13f47e38fc61f9426a50d7836206ec0db88a6a19b1d4439f48839106) (ReplayFast.packedGroup 6 0x222a402c809090a2012341c6831f291f7623487dc8f7709543dd4855822616e23ddc7bb10aa01ac3ee48558f76218c92288550a7e029c92380bf0d561abc39b87831f463fdc42c88672493171c8aa5247836a1f72922c55707360e7405a83fea487066c0c981749e17490c7858e12a48708841178e52a03f051480f4ec387923b0a920c9a51fbe4022786c0b51e1948fe12a821a9e2f2e643d280f31e2d44ae89582cea06b17f481a429185220a9c7dd4291a47e35d41488d64a47f0a3c1548dd6a47b11b4233893aa47716bc2f950a985e6141c2e990a89f1706cc2438f8a9e73122c0d98f388117022c1f252398a0e171c85443d987de0f6291bc5c920dd47f633c85f4a19712ec86549f393e647f417f82fb140d4876090917ea323171c8c851c58cae19242fa44dba38a136c6ff84d71bf947f649e82f912cd28de090845493e727cc4a78305146d47ae0e9805b073600ec90e51c19ae20a3c6ea51a199ea055c6b8517f8b8e115223bc13908ed45760d98487094d447e2e9911ea25b142c0fa8f2b03e5442e00b800f21450236046852d043540de26284bd0a3540361fb83b88203001c0804d83852a0a9c1558d829f773eec14982a51cd13eee6cf828d1b193d760dd8359012a3eea76ac6e10175058609b835102c11d6e244912c88ef06cc2438f5d0eb611da5c1c5a90c590d265c18ed5069226ba803c4a120193f9e2c382808853049c2e981e505e905260a4842908f93e661928280818342744c840bb8176060406046c386fa046c3614f9783360cda7bec66b027212245044e4b814e41ea689c0a71efa430a685c3431f5e04dc81b4c258c1e45721a5cf991f2d02f61a580bc97f7085c043917e97d316ac2f94be18b9217d2134c0e504d12dee28a851709a9176e2ed8af296e733dc1108d1296bb1324260851a962f08cc6734ae189d2137474a4791898612ec28d478d83a647aa384c5190cfe0c4c2fa47019a16392c6ff82231a911be65ae8b7b16ba08c45f446f387ee442a15ac38107060ad413c455d836e06ec45c441396e6104c5f0855d15c230bc5fd83c10406013a2aec4a109460f3c1e1804f24562fea209c3eb184a2c5a17ec4e70f1a470216ec083031705bc0c4c0d51fcd0616335853523fa04220bec571083d02f617e825d0bfa19942c786f90de61e6c1568623017a1c24112831c817b163c2fe866504ba0bf437c879b0c4616fc3c885e10de60ab40c2817d0f1e1aac14182d10bae1bf416e914521de06240c587010aba119c2098a7704ae23ac11880bc882707642878967062e104c1039007116105f617e825d02f91be637c8705234148d60a29233838605d2918c5c708a148be2d685a109a948b61c285550cc148ae27f83b4a44f053491347a18f42188a914c61521d93fa604a88f294673fa4312494b94660c2c180894a9467258c1818a328f431e8438d8efe9487290c53b522782920092215c60d08560f8426a442b8856172c8ab43e187c211ea241c14f09051836306861109a91d163988753091d148e36b874480fb126c24b807d0a460f72908d21b2422487a912c67f23f5488e34091faa433126c24b9218a44315c424b84990831487e24b8495091948760418024891b186c246521b8936125c28f83d4a43301d41eb50cd82ae4854866848ea42f055c2475215892e1264070841aa4270f5c908c7410e9d09a62bb8268a41f147c1ed520d87061724330520b80ca48328a8c36d0c693bce77981f29c8f391c72483c9191d35166ac8d4d07920f0462791251a894506905914122a1483628583b8a41731fc63b83c118f145de2e78456a05711b48bb4c99865640aa2c2c58704f5160664d83bf193115ee2c285810cc111662e586610b0a11622bcc57b0af21982904c1af06ca02540b052078c160cea902c1bb24070d6c77f5201821604440585035a06a0c727b1c0ab1ec547fe2e285c309a947f631e8622a0d306ec83451fb8b8e17b2834d069017d47e633c862ca3ef07040b951f58896018c1dd51f38b8e115a825c3672095043e087809f02f147c61da918923df141c33046e381561b8a8f6d0f10a3547ae0e88250a3d33dd412851e7837647227fecffd05e93f3e21f8fcf0871479602f83b6a3c706ec77f51e1837619d47e98efe8dc715042b186e304813fde3368ff6a3bf082c8ca4f1b806a3c6a820c1d1099213048205173899245ca8eec25104b1476e29f91c89f773eec06051d98bfa40ea386c1af06ca0254896417f86ae19ac7af904e82fb05fc0be870c830b1c5438886fd0e0a061416f51d78b5218d28eacf2b0f4a3c828e9c5b50c6947462d49058a0770d0410586750a82474411f8181030e40ea8e8c6e51e9e1c1c388832102fa3eb28cad00907e63f2e39c86e8821319d47e58388820704240018102936326c48ca4a7f8ce619a453f50ab805242aa127c527049d136e27484da91bf06d446f516d8b9645b28a2c30322893f562a38fd4a273174c89c50498c22412279dc36b1e75406680f9018a39f34c469483c11a4d448e02d9122a39716d416751b587f64382441c2311b7d1fbe8da88830fdd46d68da87e908ca21f28dac46b08ba1f8a6e1cce52369342e68582310456370a685cd0b044a33aa672cce5239546f670a91bd1ab933961198229045e33928e5d1cb19d2089468451cb8462472a2acc4fb0ab1)))) (q (q (ReplayFast.packedGroup 6 0x104400f81d3002602843ad9063032a1f3c3c686570ca245a41b7876110091d6e00d8013081a428c00f80a103aa074c3ad9041061e20443d9920706ee1fda3d9c36f0f6520460ea81d103a6066c0ce8ffc8f671fdc40987b310221e3440ac6510c6520460ea81d1034628ac17a475b881a006c00990a320820c5c40882c1057e1d6c7f58195217a1e323adc6bb22e60dd43e787bb09a600840e881d3087610b425586470c921d6c22b47cf83aa074c0c881950f9e0cea408c013003e02843fb8811095606543c690471027074c40248118fee074c33e8805a1f2370a400c869069e210a3fbc1d503a60ccc19a819d0f9f19443c647b383aa07440e986470c920bd43adc1a304a11aee05a85570f19104635d875b0fee200440b8411081a100c3d9881f1032025433b91a88d771d6c3fb86bb102e074c41086751f721c5c3bf885f0f9e1ecc40c853f234a15941e880d9187d1f3e42f84050f651d6e3e7882f0eb60db440888231002205c4248387100a208433a8469103e103c3d984011fa62062402c40d08d2207a3adc75b103e11a43e7475b909e209a35dc849105e204c35d875b0f760dd235dc013003e204c0508801102e103c40f86bb0026007c40980a1081e207c3fb8091105e2004811881d0c121eec1b785b5100a18b2409c0911002205c04e87b31026207c20688210802392c40c4813902e02743d98801109220bc431836d1022208c1c387110e0a1c6435781d51e7620540b3809103a2269440c8a23103a3cfc409911f08b6206a431c817013a1ecc04888270cd6481438c86af109e207c4d2881910ab100c12c484f9092200440b840d0802208440c853523b5212640b81b70f9d1d6e413881d0eb614d4410881d102e2004206881f090a3cba3adc8170cd60244400875b0fee02745ec8485103e20fe2068258907b14fc41bc1bf239120be400881703a6370c0488837105e096241bc80103a603546e1483181aa0282417c7b3081a207c81987190d5e269420188189003205c1a0835b06a62054413880110212096048918e9047205c18287ce9013199c29a86228f77053c3dd4805881e207c33c882308d61f3a400c1d503a60da47c447f58aa209423f8c67120d11fae0e181728fcf050c1b88178871f06dc76a838e8fc70cdc19987e18a562eba3eec93d0a6a25023ecc5c50a191f563358f5f07111f4e24587968fa306cc0d881af11d51eee0ea81d30c2a0cea3b6c1b1035e1ee2381c6751f691bfe37f8caf07923aaa37fc3c3078232d237dcfd323611bd603590688d8b0dac801466f9a620f0469445bb991632aa120c541048115d633c91aa89a330fc5c544cd8e061b3a263c3cf1c9909060ec8240897f0de409c8b38873f0d9c0e0809d1eed0e762e482f2873702943629208873306dc8d842df997a330c1e08ccc82ff1cf4846415f86d619ec801402386ce407200ac023073200541cd839d073e05fc568915508a64924323864f032612ac23d8437087203ec16f81170b6a0b14161880502be20dc744835b0fb9057e0af817f24921fd423588a485bf0e7c1cc817f08724924089885502fe49241cd839f15a21344011839904fa10dc79d858d13ea057c1cd839f02fe114c0c991550c8e12ac32b839d03460ffc3f0864f08f604642dd924915a212fc3f8883f111e235c42781b9027a097416f86ff0df642dc37a882521920cfc3dd44bf82be0e6c1cf817f08a6064c8aa86470956195c1ce81a307fe1f8424d864f08f604642dd8ad108d619bc3ea87e70fa61f641be860304ba43bc37d86fd0dea1db48648547067e1eec3e8415f87360e7c0bf84530326455432384ab023249245688023073200543f58899107a0c0c21b84390b1a03ec77d815f113a16d408b88311e76212412e90ef0df61bd41a390c882bf0e7c1cc817f0736114c0c991550c8e12ac3f59249113210dc56884391df603ec2c6839d0c9e11ec0cd84d1097e18643328855100a16e440482c5035a0cdc0af417f82fe20bc43f84c7182a41ac42a44c782fe20bc3ee84cd098e12fc26887e300460e6400a839d073e200421b843910c6045c44285b505860b1415e830b110e0d747418e851cb63a246ec85751d0d20be417886308c611843f8482f905e21cc60a8854905f41ac23187ea82ff0e641cf84a5086e16340bf845f10ce218c2d485b1203e1fd43e9888b090a19a43ee81bf06ae3cdc7cb417f873e0e6421b858d09a212fc26684c70fc611ac44288630b5216c480f8887105e21ec242817f0fb921ce3f584651131219e22e845f0fe11f8643988670fc146a6053900aa1f70d747be4fbb87563f527d1c6750ac91aee35d871320653e5e2fd866b0c49222e3f3845f111505fe26884bf099a131c3f1887b110e17ec0bf4931834219822bac03909d224c42ba4d838b920bba1eec7410e3e43ea03cc1430665014603c80508017002c39a83dc912709b417782ed0c9e3e5a384c5c90e11217e05c825890b3193c32285f0901f19e48d4405389f2014a3eec89301aa1eec12c840d0fba217a402c80510b2203a3ddc2530f75224e1cc839d07d921de6c18fba90db14d429f8f9a90cf11ac22f8877249221b235ec6bd2045215626884bf07320e7c21c8855086d216642c889c90c7008c1cc8015073e10e421b85b1022d2166243889282bf222c424835102bd201640284890916) (q (ReplayFast.packedGroup 6 0x3e620c3c1bf0ab9057633b8a7e8277020c64c40b181d60ad203bc015046e006c058402f805e471a009c4c522b1002e0e9801b0016082c03b80130ad639046e1840307d645cc19a40138026038a005c01b046e004c12c800b0026074c0ea8f8900ee370c206884701221edc00d88430cee3f42009c01320ea051404e801f099e10141f28013001605e47ce863480ef01dc1a08077068e20ac8e9800a80ef07540e9800b1f1204ec426884306a601dc414413b83aa074c0058f890fae004c0ea81d300163e242358c15108d01de00581d50b560c54164401380ee103c0ae81d503a6002c7c480130fee1ff2009c13b03aa074c0058f89003e004c0c387b505ad061e2078076827704ec05c815d83a60b6209dc34d03aa074c0058f89027501de03b815d003e004c418818e82bb07540e9800b1f12006c105813b8ff60d6442140e3803602a611b825880ef07540e9800b1f12006c054884710861fdc03b90330e223d3c8048405108902a605480e301aa074c1a68dc28153038c40380a906821ff2054c18703a6006c09d880b03a2386c2a087ab03fe1ff464690332076012c38886010bfe05747a780a9047d061e0e98dc103aa389c0058e2d050e1fe42da82c882bb074c6e081d51c4e074470d81c9040207fc7208c8d09ea137401586c90ece1a4436d8265205904ee0ea81d300163e2400d87fd0fee40cc3888f4f201208e2071c01f0026028403b87fd03a60d3435f8d0880ef004c00f80a103aa074c0058f890fee370a005c01b03aa007c0e481d3002601dc0ae81dd04760ccc1c780a119ca1304106839b081611c433588230416206c2fe87110e26389c6e08d091e9e1c143bc80312012418419086230f561ffc0c380e302762d541ef823f03b638f42a1800a89830e3c009801f066602840ae80770036074c260820b1a1216e43fe86bf812a1ee22dcc01b0416208c3888f4f0e0a402483084010ffd13060ae8333071e077403b801b10861edc40c866b1fa10e3e20783330476077403b801b0816082c12b838e88171fec245884687371ff4245885c871f0ccc0ee815d00ee074c72185350f5e2252199c1d302ba006c199820b046e370c04e8259080615ac1f591731c820cd671c83c11c750cce00d81dd108601dc335815d03a6370c048809d1fa21eda11dc1dd02ba01dc11d8843066614d4425840d1e5e211a199c15d1d7508ee0ae801b03a6082c71f423988161ffa0eec39b03aa074c19981430f7601dc0ee840f041b08ec245823883bb07540e9833302860774048839b041a01dc3358135066a17e43dd815d1412130412b838e89833fd40df840f100d0e6e0ea81d30666050c0ae82d9803e004c16bc0a11b8508ee4018485100d08e62448888841b07540e98333026a050c40f87bb02ba01dc00d837f003e0744009885b106a1ff424b8489041a1ee4050876d012a0e6c67e82d71a3108360ea81d30666050c3fe80770f76216c2448497103e20d419a85f902ba074440e815d00ee074c1068e430a6a095c430420d8036057403b837f03aa08ec12b88610cce14d43138e6705b21e6a0eec15d031f074c6e1415d80ee07540e9835b06ca200403c87fc80ef07540e9886900ee0d041ac885100f2203203bc07702ba0c543f9846d1145057600d84d303aa13040e9883302ba21441058e271b82097414a88411c8a20842dc415d906601dc17b886903aa074c1998143026a20340d883870e321afc0c78e271b820a4c0ae80911b85063e03b82f710d207540e98333028620340d883870e321eec4488497103e210409a8869101a06c4419801b06fe00840e880130fe6045c08d80fd031e08e46bb4077803621a40ea81d3104e082c42887bb0666207c0a18891026a21044068497036201dc41982f90f2a1c641c3407783aa006c413820b041a0b242d881d505920b1c42884330506207c4208869003607240e888a3060210d472d8dd91c3a3a1c74181dd09d201da413c86903aa07440e98e1b1c4e38b416988411042228c18587f2904b17e42fd85fd22f51e5600d837f03aa07440e982f91cb6387471682d70472063a16dc7111e9e1c641bf80a503761e5416d818e904719ac8f18f670f610b6616c876a904307540e883131b05207e0ea81d103a60cd4199864f228d207670d8dbb044a388240dc01b03a2074c105834f1c3520663fd80950f6d104639c8fd480371044129801a8fdf07540e8911f09a6130426784c91b061fba40bc5a90be5111622287be8d7716d48a8401b88221aec00d82550829204e903836e902319ac90247cb814e41a23dac7b90f6e0d0c3d847af90c219dc450884b03a60dd44058dc3091620923c6c11302e51d6e0ea81d321e5006e207801a871f0e3c40588a11efa22321c7c6750a6a203444881391411006e208840d0eb6006c00990a30f5e070c35d81d10f6a081c17b838f10ea21843f680a700d61fc4831889e871f1aec0e987cb10a61f7c0dd8675236201ac1c7871720d202443bf80a3187e1e3429d91a48f9714fc37d87db036a01ac3d486af0f06431460a88688df706ec33a86fa8f6b1304264906b0a351ebe35d81d503a21ef43e487af0a7e1ee40db87cb040e41042878d830e060bfc3da47cb8a7e0bdc381851120d61f2a402c5111e851fde1a083590ff51f3e0e984d08f6719d40dd8fd31ecd1d860dd91b08eb7) (ReplayFast.packedGroup 6 0x9ae2bb826a894304e47c5449f803a087224ec00d2029104e45682f91161013e02784128333280c50284851415013e2d18199009e192c32c85f48757037c1448104834f1d0439e84b4834304cc4c44199809e150c0cc8bbb078e080c5664199833207e42a185a3009e19640d382f30c9617c42d88433086a0eaa0ccc199025e04cc1018ac083331964027864b094212740cc80f50be216c483781a1093e262479281730b5e2cb4144859b16ad16be0d08199093a196402784a101ea41bc24f898902e6192c2f885b11e4a0a7c1438b330b3730c47de43ab9df6166c1d58b648b37013c32c81a705e6166c5ea84831751166e25083bf170e2e9c5ee82d3050e110c4f7459989d22fb2251c2fb1469120e274828721a1013e2518599185e2d9402783ab877e2d82027c4a30b3230bc5b28483085e2db41e2804f07ce17ac1d58b688b33128c241849d09422b1c07a85eb07a2013a251c4a30402013a1d5c49d0942127c22184730756119c54e44a3890616bc251842f078a0f442cd86530cd20f9c2cc466987d611cc3348c2f180a08c45844669834203ec0cc8173093e2af40ab89168b371274250849f08d2118c54e859b17ee11cc1f38bf28c870fac0b9459b985e3d64096859a8b5f143c241868d086a128e1e583c50942128c5ea83d1183a2b522d1c49d094203d22cdcadf08e62b720bed20f001205f22a2c4e7052a166a2a1c4a1094648aa241c2010c96127425086590bda03d2223c0a70a7e3f6a222c379014e20440dd86948757128424f8473153d0dfe2d48f86863b2f8c487834512210b6e6b082231cb109962d785a30641098e0b68f14829f053c30a8bf9066e02340bd848284c30c5482b423d8556360209bc5c70be1038e1158e18817f447c18b405381c6100c02940a989121eba049c42108a5014e00d80530ab602a2029c01b026e02940498053103a002c19e8261037a08f43ff87fd20661c6435787390c8602fa11ec1bd00160cf400d823d012a3ffc356875d0e2e3fec81988691086182c8bd426180360294005833d108e201c42e880d0cc619ac338889b112e182c5c1423d837a002c19e801b012a1af47ff41378126014c40e87b10f8a1edc3dd87c1090e002c19e8f2f0f71024e04981368393082c3739060826f014c40e800b067a006c3d887bd0f8a06cc09b820b232a40241e986e90dca1ce485b87071faa3fb42fc86030f82111c23d84210f7d024e029881d0036024c4388807041606bc04a90091fbe3ffa049c01b014a014c005833d01261ffc41188528127002c19e801b0416490480480951e9e3ea43fe40538f922074005833d0036014c3de87c50f72126c2a3867720663cbc38c87110e720fcc7ea83d301261f3424287c1028a1eec23e87b70842111483e40938016006c1b58fef0f6e40e43e040538016006c02982650126226c438836b108e082c8ca900907a61b947f78707208a2222049c01b014a002c19e81c90cee40cc7e887190e221abc7a787050e96009c16d87ad10f20db41b5882d108a40e4105809310de08fc11e8fef0c7a15142a1804b063a0f9c2b5826104c6136c78742db8036002c19e90330e321abc3a587390c850996005833d0036214c434836b1086082c8ca900907a61b947f787072086216a029c26505b6014c405883480a7002c19e81d503a240cc79787190e22121439c8f4f00a620e488f87df08be21aa029c01b07e63f548048f63214e1cd434b805285b7002c19e801b10ba21c433591e30e321ce47ea81d103aa20ec88f83ab10f90996005833d00360dfc132885d10e219ac24d85471fa2478c38c87110e261ce47a7877907e6402433488470eb61eec2fc888904561dac814847505b519a6105801a84cb006c005833d04ca40cc38c86af0e721d2c32184690fbd190e1e38fd484cb06f4005833d0036214c13288430f76216c83290550eb21d747a786ad201208ac4d242658c86099443246438036151c4128669092a0dfc2df86430dd646ca132c3190c32002c0ea837102260c54132480b83aa074488f882110ae117443247c9903a1f244058861112a21d441388a100160cf400d90331e5e1c642428739111a0fcc0a283d308fa1084440482780160cf400d836b10c2212c819820b1ea11f2600d87c9014a207444a800b067a2184411c6771019207e1df8d4e903b006c11b883e8abf14d42af47fb828a1fea40dc06321bd1c36244870c903316a433c81dc901b0254805480383820274400c6bf02e51fee0e08f348ff337e414b8dd08fef02cc01247d786b23cba3dac42122d640ba3d7c1391eae1d1c89747ab8992140427f806700491e6e2558193205d1ac60da806b0d623fda281c50323dd1e560fc82508edb0d847b94015802a2dea3b3c015245d10ae00a842a8c1b005430646db802a489a364c01524011afe00a89d48d2300548ff4601802a3f72138c01504e117fe00a8fc28b730054551454f802a153a2aec01522b5152600a907884df005413744d5802a3d02267c0151ee1130600a8fc8881700542a4439b802a3d6a1c7c0151e910cd600a8f02866700547824025802a0092190c01509a90b665c488d685af005478c852b245d0ad62438fb28523171c5d942658b620b2a11dc19f126108e62a08fa2841b0cf4148406580ca44b20eec6090c59004e2e1801283b743dc005418f81e6))) (q (q (ReplayFast.packedGroup 6 0x32d41e28cb09027204c1bb41478d7e051a284cad70a1131be42383708c4719ac3118ff1209d316e8fd842f22fd1b6e36d847c9893066c047833498872ccc4cd835b134d30fe1a6899a93330d041ac89988bb7176c18d4c3187060cd401281a901e60bd2519ca3312c9116622c9177064130be2e7850c957b048455e4c05870206a2600c5a923f118de31b822f0c6e08947204be397c632025fdc02b1e6527be0b789ef06ed2f8e5f18c9497ef38b46ec82251d192fce11282311a212fb65f68c6f045231d25f6c225045e32325b9c2bb1e3927be15c89ee844f370c5b98227045a372a0a3c14706e92f9e6ee82311a512f8e1108cb697bb04b44c44bd5926616d44b54bbb86ee0dd41598a0896c338d41108e8c937714ac10c49b596c226d44d7834f13752ea66218c73046232aa5d3c22d1a652e8611782311a492e2e1188e968dcf280c3734b878cfe17b432d8b86971333d41158dc8910b085c442876a970f19fc2f692250c9e1cd25c1c0f52316482c88f4883a39a2e0c11588829707339c1128d0696f7280c59c83810a062ce4194854286932d841a44b6d824e174c13682f496d3005c5a949b586820d6c4da4b65863a247a5b0c35906ca0d345294b5780ce1afa59cc219042e130c8bc45878af2161c1664b3386a60d7c1b089ba965f40e44c34a7992ca11b453c4b2d88ce25a2584c12f0266316a44fc4490871226e44f889a900306544004adf8112444a56ec2bf22192b56191827b099642fa566c2110646173417a4ac78a5e0c82560c08904392af62128452955f1394274919b1c31228e27586290eb1183e19d860f11452a8e1368374953f171c4074085810a14ba53fc6570c9217c2309c60f0c260052536c4ff22ed24c61c0864b0cb224c222bc65b034a115a086c10d00491bbe377908c944f193c513488191021daa51fc65b034a4662519c45b12c1280e2958a02944f14bc2e64a23955e2644233898a941318548904885802e2212501c32b043127be19d837493b3013c1dd488d825a32aa14bcde91b9e0a5c6b345759bce22346ca43118b920c442ba49d58cf21b9a471c8e319d5128e50284a312c924c63078320922f401c2e78320919b233c45582ff1199207e40f8d43078a351a40fc3cb103d243e4878dfb078a37f2487c3cb077e3812471cced078233d2435c86b150121fe51a887f14f122b60358964837306e445848a58b1603c421181289147184c19048a1826604bc634489f9eda04bc61c489d9b6636941e78c6891373db462148998bb234c244bc32902ce0dd244ac503077117362e885cd064118366688c93044a31fa240c60d0db612022dfc5bf1291224626582808a5314a4325488f85820dda446c2931cc1222e2f285e90c9522266ed8de507823772443c3d1078a3122442c01d02511756325833b0b0e1752440c329035121fe181896490fb0d944b54869826621a23fec0630ff921ce43985df0bba3afa43dc9d905fe24b243cc8791d560f147544879877e0f2c75941079f1a041a43bc33321cd21d6898910f19820f0466344c79c8e21d42638c9090eb0f041e18c9290bb33441e28cc68dff1bfc42e8ea890e73a3c2ec8e8a90e3238c1a788ee90df14341c747e381061f8c10b408181020282435ca3b060625aa434c12f18c1219e8d68ca290cb076456b81a9066a1ba2431c6790c5d21860ce819502e9217e14f909290bb3acc1e78cb090b73a3c1558d8e90af1a441cd4853854637e228cc5190cfe3dac384850903e521460758024909f034406181a8909b04e42fd8a329097212c67b84d719e9212e26e84e31ab921261e28ddc908f07040a1817281f306740d180f8908b2e6413d811f1055210e33c8841871e18b241fc53f1e8520ee2d88be690730ddc89382ca906b48f446b48338db611fa418c60d08f520be07b82ca818342748a480c0905b29b417f8a3e90570e7417984fd0a3520a62738c00904f186c17e44ad88e612b42578b9f1e121062412c7410e7a483c004841a90470ccc229481d8b8e455a2d1c7670b45206e2c3827c8f1b0dc43c68374900f201c40d8d510446393a40dc225046234323b4c46315490cc629483e4843f0cc410f44b78f4a18ec618417d89be147c1ca84730ae21da425b872f0d1e05f2063c0c70351202e1f1847c900f33b4703822b1b891ffe6e38cf30456384a0a3c14b028e00923fec44f144d1fe60e086948fcb21dc3fc8d6887c310841f047df86461e923e6c4e9227d1f2603b82508f8b090c04647c180c201740d447bf82c606a23decbd1052a2e823ddc333022243923dcc08903511ede2d885190f630c542f947ad8b8e17d23d1c7a3026604b46b347a398e604bc62b404f809e206a281c04f0a050b5e02782d68b0b013c2c24771809e3c4a3b5c04f17f51d960278fe68ebb013c9164459809e11623adc04f0fc91d6602791ec8e97013c8c3457b809e15ea2bcc04f0af11cd602791f08dd3013c77946e7809e483235ec04f21e117de02785f68b0f013c2c34697809e40fa34ac04f2099135602784d481e3013c07844c1809e1302346c04f1e2119a602787708a13013c284439b809e0e6a330c04f1e3119660278f3c81cf013c0734653809e1e8a325c04f0cc106a602781a88b5f0db42da91ae8b471a442f8459b809e058c7894543809e206c1dc44f98afe2cba25ac4f90ec9) (ReplayFast.packedGroup 6 0x26ba49cc00f12713ece747864a94a70d4c1a3836114a53ea6088810b004936fe60f9164955b36fc24584871559113e22781a89ef30cbc32540f384fa09ec0798f7883cb079412c4c3f933230fc4fc4d9f849a096242dc7c904b1214e0f29138854f0a9c154cd9f0552214c6b442a9853a0a6c6ba42a790b60a9c6f482a91acd351e3238d469b3f0a7c14c82a11b3d3e8e17782ed1f33191c8a74f9182f610ea7c6c1f9227107b60f682f29f17346413c4f8983ea0bd2047c141011d3df688e81729ee70c5c79080f49ee305ac0b2868c96df004489b4b2996de055c5944f6d870209e25fec3cb077e2ff2076c43701da10b27afc31d08da0d42618c5b9186138be0b48e2e85b3083416c4f5b810e3d6602f80b681db03b421f4dbf9b7e2aca701ce0318f93d5e5e28f21215d380e70183c91c2139ae1e683c71cd52456236846112293d46236846111693d262ec8df893832704234845b1229341e77d817b087116262c484368fef2654245891c815f02bc3fb4c2f9a0e04440bc4b5b875e30ba571c6f9079a0f2c57147bd8f7a2d6a7a0c08f06653cf64b4899506ba247279bc5d917953bde0aa8d58922f191c3278657122d161e8b885869a8f193c32b865b122d14a6294827c893f37cc6b4815719d10cbe295832f093e1d92504ca0914f60d944db4a0986b60d644e649d9a092438c19043fd87fa150a466c38f0c5d230e1ba82b914111ee604387b890fb21f4461891090fb0d6443e4303860628b20a8c3bb13b2005c0a8441388262332623cd4718a20f2c6234d47879a0f446a34d079df22d5e0bb8ef716ad2fb62da8f30898f21d42638225228117be1bf85ee97c7095404647a18cd61e82523ca4714f5298e53d834114c5230e1ad891e9183171468343b197da2f8a059c12501660ec20f1c8c103c6230a79ac0950e171c2c4d48911060626e272fc08d07d931260d18c4891d30654364817290e321c41ad88ef068223a2526c34f06b62932717c10b02c6013c0124dbf89122aaa5fbce2f1d2d2d865b08dbf17ed25362b5820692932534743846908b60be44a44d11946611a46884dd39cbe25ac1a78954997b32f41674ca78b4a16cc1904a37850203dc51b4ca1a2ea3f525b2ccad0556317a4f8cdd3051638024d9c9b305420a2c63849b399420a1c641495d9cba376c14a8e98899b329c4f88ca4863b0c745b2896b068625721a8c9b306a10c3618684cd03ad26ae4d58d309e23482c7884cbb87a232ea799c3c7100d3c9627f83fe85af074c16b4d078c9e170c6834f19857242ca109c21304a13c4e2ab8f0d016a47a2788d139076a439c28382f29e07155c781426781be099a787c257127e3c1620183b89e0702d412847a3914208bc3d14ef3822610fa722c2111c89397e1ad834112b917362e682ee81c733e40718dcc9b7f08a41178dbe974f14d44ca4ba18a4e14ac3304b6196c2379a2cbc5971cbe2e9c6f34b179a320a022cec5b5087d165e72f8ba1162d12be2ce84af0b2d226682f8f4b21851c3629a86670e19043608a810c8ca7226469a40c38186194a311d0c3014e4002282c1b70c4618f42824e9b81063a3e12391809d131c5c3bf8e849bbb0f1c6ee4ca7879a0efc6534e8788b611a449b4e858a6a1582733c53512cd216e42d8dd89cc3346413f4e5f9a4a37641188e8c9c7f09f40bd921c94f32cb453c43519c7e29441a88a809cb708b46ae4e59a36e3af2727cd471bfa08c47664e4b890a2612723c03b03ee1f22722c0770fe921be85e886e9a4335846908cf699cb139c776422799ca089a50dc32b06e102a64d08a1b140a02a45124e4385c60c9619281a88fcb3bb41188d5e841b08343f24e41851a37d271fc9b3137136060cd8d809c7b17cc21792309c7716c421f4e2d82da059c0d44a278cae289a713c4b91f21387613f91710eb534660778d188a1b152c2864be18d022f8270dc60b0d79381e0a291f69bf7364c6f282931cbd285e510893d08be285a602d1930afe14a607980ef180a09ea292c5250a51372e185916e8acf0d941ac8a0a88b3159c22c4dc99b923a541df8e9a9b930f141e58e909b8f18f47fa4dc5865a43541404dc384ca29fa551c2cf15460b2a6e0c64f0c8a17b2418c367038d109e21388309b77191c7ca4da58b9a18025bccb7911ad0a366d282a5051a36226d2ce650526366a6cbce0b1cea0a4c6d64d8f8ede42926c0c19302e135de01590b8888b126c222480d86b22032028c39300a112fe0d884be93330d4c4cc4877a2e621da3cac5570f290f8630883e09aa315fc7f1480b829a202a090c121232114260ec8508897f125c25f418586b60612137d16104dd0a9e15282a71b2d341e12b80531a0d063e165818f059d350e6a18d5106ae0d744d042f185e2458419a4d51940a0d8c4db4d43939a29ec1aa8a2493a7283c7ea89d2948b0bb417981d50b9918068b0860093e30f1c748430186160c044a9487f948a21fa251c4a3129b27c449d82f9129927c617f830513e1291e4c782ff148d346607981a88f1f19ac84f878e8f5f263c48c898313121eba688c96508c629c24e0c91908c62702686c5b30815342619984549a0f102c5634b2d88d22cb2666c45b1301035e2e391fc818f035c0634917922e192a661c67b0c6532f616583690501324619382b30eb51fe61bb87f906e1323633883889917)) (q (ReplayFast.packedGroup 6 0x383401383d11c4a3b9473e804b09250bd612b812908d2057429a8e4a82bb24bc4bb8fd51f964022094c15d0a6a2a4c53b812913c9057654b8a7b025227a20a6c19907121c6439c89d308d22482094cca10711049e094825719363bac3ee8a171d0e118c29a8aa4811f07041b88695011e21dc74c40c581160c54062808882170704129852881a7022c18a8e388117080404540c58082027406280d30ee1022e12981f501aa02240a68113062e042c08884050382103c12b80c902ba0fb4093800b02ee18d42a98f771df2022c3428e1d16ae130c88f83b4824f045c0d4812701e90576089840f08623dca0a6c08901aa07d4129814d062e103c20280c901b61dc4022815d044e0b8c5c1415d8e4e0dbc72183ed0c163e1c17a414d881e197c15f86350016045417b8257080a089c10482d901ea29e45f983870e321c443af8f4f13ce057425389c72032053421086108a57086c10b852b221114a629482268b0f14ac10d45299df23ddc3b5440985062e42044c20101110c962a091c885eb02348b342d9941229e41ac905a841b27445408365137106ae63f812d1ae104a6031812881532cc4773408983ea032412980d501b606ac192808905b20c5418982270b0e0bdc6e08863080a2ce40a780a90a523e2c26285428153159c6e0820d21fe0cdc261819b076a45fc20b80a908d2421c65942d9844e0b6418b8e0301e90b661138257061e0b343ca87fd00c646d47bc86350d09022619281ab01b60354129840905b21a0491183b7009e022411342d988120c940d580db01aa094c06481f5044e071432382d9062e380c17190e705e90b66113830f059a0b643ca432581aa0c9418a8dc123f23f123fcd0e50ff10c9620781ab01b6035412980c903ea3f2407a8fd3061e3c8488f8127064a1e927e9c31706d2101459c8dc49f93103c0d580db01aa094c20282570d0a2dec6e24fc598de0dda774cf8720b137165c483d109a10b66873844b087506ae06d80d504a603240d582d9062a089c2c38dc110c636062b38c8a8b0f36042c3876a906f14fc29a88368b0f360434a42d98356036c06a80c903ea161c18b840f044e380c16c82e385c63712701d11f024e371619681a88f5f05e42b345878356035406d825301920bdc18782cd1a32103c11387951b020b3412b8a7901ea101431a86850b0e0a04894843b082e3bac3d78e02835706ac189840f231506ae06a80db04a603240d583171d32280c440819b02e637120d5c253062a0cf406a80db01920bdc207840514f203d421d8e99084222040cd90e503560e1c38887171e9e1dfc74c820904ae3bac7018fc508ce11b4774898a9f8b279c234905b090e261a774cff708ce11b429f89708f5f1ebc4e34e039c063ba411883d1189d3bae42e83d11dc70f1c76c4e7b878e3812598ce131dd63b8c6678b311cf5279e54a900913cd3f0e4c4846d138d1ebe233846d0f5d32ce75c83d1196524864908fd512693d560e6817c90df18b47c3886e87770fb40ee83310c5908ee28183ba843f0f341e58c7e81130ed48c48507011208ec295821e9c6301d49074aaf955e3d5260cce311bc608947514b6b983208c45b54b45846631d2196c089065a2d1473040f38afe03ca127c24f0c953e2e1968f8a8acf2ccc2b34c8f844a323a7dec807077e1c027dac4d10e020f0c4034e4186fe41ba146c28d238239027b6cc7707a237f27a4c37f23a13d061e88e489dc32f141288f032311051e0338146987f1c045c483cf09a126664cc8c3e9d332e2426883c9100d39de5e2820693a30d6c1ac89d091230c8c448914c89b3136474c4e7189ae385426f8e1689af137426c84d71c31327664f8c81052a335264dcc9b193a0f1c7384e0d9dc2383414a8e769dd33ba46ac4611a0e23dd410e861108f5327664e8cd29ce3381476d82951ce1326e1e283d118f2326c14a8cc89dd338441188ee69cf3384477482951cf13ace1198cf497e739642ec8f491d8208c46a04b89a37a2fcc5c44c7987a20f1463c4bf397e646f2672c1d723463392248c15709213a662ec85929c730ddc1b7860b23f11e560d48d190f2937168fc83769917322c1e883c71d6506e60c381b899e7061c67981b511d535de31a836f0c1618b268ac08d044d33de1128d1499e7061c0dc89648b7f089471c45bd8b7a16fa621c01d084a34222b3c567188506ae0d581730cbd06e60de81b899e30d6c7fa481b9eda206a08bc165022d33be03f80b68ebb02544e845d18ba21d72648d0d712212d6e8df895e959b3a6414a8e5c950b125424c849b1509296e28481f2896f12dc21c4a318bfa296a4eeceb1078a3ae207cc25101f21f22416c9dd1059166e0cf859a888f199c22347ada07a0a9a3cac0891b89154e0a2907289631914518441f89ce35da1edc55316b5084e34087ac815b19ac9014005815a084a001c0b50f2900060158027005a33ac0348ef1086a33e42188cf10ae2000c1f38cef19e611cc20f868f0002001467b817d09621cc41ed485183aa21423f6c05304ae1fb2452c1a3114917561c085d4908b15fc4224aad835e3f12451c62b114521960e98acc909b122442641d183a221922cdc1910b3528c63288c9093971dbc25749c7955a272c4e88485138d27761858a3090f721ec4ee49df8a7e277a4d7c19b03463d024d0c095134126661af8999068e) (ReplayFast.packedGroup 6 0x7fc2ed83d907a21be455c45db887a2dd40ff83d1158512b682d86f1123110f610080b107b2080c84d83e7080a103c0cf843d23ee1a742ed80b9034a196c22a89c124562ca459e823116d6110c6108c0d095a2d2a34ed09b04ae02c4276864d032e196c21784ab040217c428d84ff147d176e1ec85db15de080421e45db87b2080c55c909b01722b5c01485db04022bf4855812b0d3a1ad4082829f15e510f605881a50c9a065c32d8435086210f22edc0df01c22bec8508b0e887b17c42558ac087b30fac058431b905a2d6c4ba41ad835a237c64840b187b2176c21e831b01622c6a21ec5db07b210f237cc23115d1176e1e586f8887b2dd41188c2a87b30f641018ac3079a1be21ecc3d917162b5c1c083831122176c5928aff087a2bec14a820115fa0b2416989ed068227aa07fc0df01fd22461ec8231045a2f3a1ecc6f904060f641e68ac287b308041018b8b0df20e041c1838507b208c41118bc11736085c00e889109062ec21ecd0c70df22b5c3268197070a176c5928afd087a2c8455c8afb1942089416983c30d9a2be45858b55160a1d0428f800907b22dea5a5cad715d22d2c5e0804b02560a7c5fd4b8b812202c418d459b8b3646ea5a2cccf07a23b9a36fcd471a1105660ac8d9d19c2056c6d845d982ae333a0acc5d902b205546ad45d99a7e055c75d44b5896a05640ab8d3c896b3bdc75c4393872612d22dfc22f1ae1166e36f822f0b7d156686285350cce3d12289cc3b168a3202188c31113a913662ec84d90966144a1cbc38f0c65001e849800717f5007e089859a800b007c00241cf872e073a227c19d089d149e29385588b3702c42cd4a11816a2e2a262c0111885109e2628426865f191419744d5816213523efc5871421195610187de837333cc25281b88963195425840a1808202843dfc16901621efa061c0b1018522960d288a49187002c617484589d6211225ec0411c5d1166461837688af115c22c4427897a109a197c651065d2ff60ca8fe1015d06c61899236835b06b40d781b111612f4667e82589797193c323908a87731154229850707712ed67b591c50a5d2b8e165912b01ed2b3e5678da7079a0f2c5714b7f819e2bde01f8c0a959f0fac6718acf1ae92b8e63582031b692b3e1188db6955b0a1c5f94a53a3423842518c19d032a05ca4f7cbc51e06479477047bd814e2ab20e7c1cf219d18be8af8f250a350d4609182ec869f24ac4c78f9f12ad04c6621864f0cae14bc6a340b195ee15ac0588351012204c41f5843c826304c4164834e86a3425c09886550c9a067c31689ee816307fc058834f057e0d445e583d1159d0d463268655026218bc32d85ed212e0e043de811306a11ef63de85d916ea08845cb47bd96fe08bc61a434f8c9a196c09885ed0caa0e045da862f0f7a235c1a78f3717a11ef61c08a530f7904c60d2864d032e196c2198455095604c42d880f48263024421a8131032e193425581a50cb610cc22a8ae3212e0e0c77d8bb514622e3e4a48d1095c7080421a8ae3086a2e3a5dad097033e05bc4094b8f8df201045fe80cf18152b0622a80f494632e3c1108bb482e342fc560817093f3294c1a7c34f14160d044fe434f869e0d6c4fc47d594621f5267ec243040d02ee04880ba87f715ac5d082d707f615661238558889f066c0cf8880822f113c32540e981d2045a656ccad052a325a66cd17d087d335e66b8231045e33f266bce21045a3412669c2a711ad332608982ca998b0ae417740058642133c0024917922e1142659c01d001e083c3e44c499892289c1794ca189ce00ac8694c0b80b601c25f9cdd717e61b543928ca10f9a39ba5f9cdd717e632cc73f8dd701aa0fac73784e9198a39a474082251c56020c6058d8d184e08047314cc59bae08bc7404cb399420f2c7374ca19bae0fac5f9cd2304623a02061c0c31b7d2b1e0b780c32219166e24e8055001a166c0b4868c87fb05b41fe8e2c8ec33b543b048cd871e2b1a3d5c00b0cf2145428b88cc8bc319c42f0413f833a04fc3d54bcd9efa05e25c5cee11e192d5e0f48250966342fc59841e783ce0962124c2590492081a2f7c62d0bde181c302801496632b7c0b94a43899e09624e9c40117991c863908f2c93a33e2418b459589ce0a842ca81d69387418c20a492181b201ca431c1bd1e01205678982588fbf08040fc894c820f15cc06f810686231814303801506211eee78890208f371f7c88f47959bb62e2c693476ba2c20bbc2bf83208e4f32647d9462799b233841128cd68c23469c11c458584723e84819455394420c144c5452984ae290a253c66b0c4d124e324881485eb423c73b42e789fe4032127c4210f3612ac327914a82bb192c1728584829b0c8470d90be8253016c8134111879a0442093c463138504461df8cc48117022c1e283d11991042e63c8e7b18fd034e7ba83ec818b3b341e68cd081530b9c127408b9db60f1c6694089989e35641e48d4c80e701cc062810b00e602240458315018a094c06480db0ee2011468a83ec80e708040398f8720b2022a039c08b062a022406980c504a60c4c17b81f501921a5c03983ed011f023461f4073822207041b88695081e101419e843107ce41c46e081db011e082419181270882171c8fd87bb08a2198c03983a9029a02a412b812908d21e5c733815c829b053417a8d21193a))))) (q (q (q (ReplayFast.packedGroup 6 0xf761ee8beb07ce303c03a83dd17d60f5424d849707ae1cc434787532442306c2188b4d147e308a1eec3d509ca0f2c1ee8c2d181e29be1df8c030de60f345754a5984622d7a526c421150901f603e8bd6947f125c24a921687bb0f7490c4a379a8e414a09bc681026d0f5661b83d517011d163a7848e87ab0f545f783cd0e890f561188b27008603541ea474595da1d141188b268e8b00ec06783d58936125c24a822507d22e746088f150a3e054c614874507a9151630d854493ef382470049ed8bbe220a42dc20310f11e466d083c51b4504463c883cb02211e463c883c7078a32fa3c8ccbb1d891e2602783b68f033a24408475b8a1e3a12319c04f16a5181610482508bab14d47cd414d86460572054c85b1a6100be206802f074a103c0298c150cfa053425584010322064c0ca85d50c5202a42cf8a4310ad02a62ea82c106de18a40548f690b4902a618b836f0152219412c45d580a618cc24986070c1618141c785a5043a086400e85b50b520c5c3ad81f120cd16960298259099e1e020a6c3eb029914261258258829b05343c48791005e0e942078c150cfa12ac2008191032618a4029883b0b6a10bc2d2875906de081c284920b04b2079422984cf0ba91e4601783a5081e014c60a867d007e01c45b784ab0b6a01641f38191102631248c94789805e053460a867d081e1e2401f8af709563c540c9843500e210bc5b78203107616d402c845309f20bb44fa87910aea37ec424823110b70f146944791a056235a3c4c14d005e18a41d2840f182a19f441d875917a1053601783a5081e014c33e814d145618cc24986070c160e3c4dd90bf043a003c72085b503d227b44fa8596829b053433e840f04b21d543288251032a12aa3aac67d0c6505361d2840f00a619f412c81e9072d00be1d2840f00a619f430c89f7029a10341f58635108209640f4886f15ee00ba35ccf35118d00be0f482970506081c159802e8d53189c11582311ac500be252802e89230f446d941078f123392017cef1066200bc24881070d52468c11886d318aa31446c78c408d532eb461d41078d5239c4641810718e11aa611884e318aa041c62044919de2176466a8c81193e139c083402f9de21e445a2885b02ae12443aa86b90d52040c035802e90b70f446ae47918f22216c8d186d30ede0f446af85451a3d216e1e88cf48f2308c473883d11c2e3754529810686630cc41e885019b6635c41188cde8663315c634823118710a5e15f8206829b103433e83a5081e014c0a685151081053633e8401229e0e9428d85010cfa457c81b8791081e014c60a8297183e0534021885a852f0e9428d85010cfa1d64304860b22be103c14b8f750662003c00e885a865f245412c4297874a28dc20786350406146c27f850109e619f43ac86090c9e40dc60a820104b208dc2558a6d032a2454393832f003a10b414b8ba91bba28ec11883c71a5128ee1e38e9c852f231c385809514760a5c6294a3ba37228ec0f086d90d9a0f1c6768d1d083e354a51dc3c71a0128de4fb83a50cfa18b47c3860704e219f48a74297987a312c6278c4d1eaa315211ec297047a2b3c1498bf2847b0a5411e45d998d2176462949f78cfa18b43058635182a0dba4f6cda505de00743ad49158aaa2d5a093c915024e2472058c0b1162d0fee05883fa822f02c408b49eb81623dc24d6c0b1158d0ff605883fc8f7302c43dc49178162245a393c0b10e4d0536058814c82bb02c40ae423b816208ea171c0b105c524860588e02815302c4054432d81620cb2442c0b1110912f605884bc82a302c40a8432f81620cba48cc0b11cc10b5e05882d691bf02c45d048a38162346244ac0b11c5914960588524818f02c4063488181622202448c0b11145222e058889490af02c444548558162215a28cc0b10a311f0605887c0909f02c442745438162150a027c0b1009d140e05885028ee302c43b8476581621d923adc0b10eb51d6605887588e9702c43a5457b816215ea2bcc0b10af11cd605887348dd302c437446bd81621af234bc0b10d2d03c605880f0898302c4260468d81621a32334c0b10cd10e6e058839a8cc302c433040e78162039a325c0b10c9506a605881a8856b04e415a482d86e60e023a8d02f08421d423d6c0b104ae014c7988669194d07ce06a906b127d034605881f30dd2034449f46f9949a29641a08a6e82c3122c0d98ffb1e9a0582378d0951cbd1a76143829f1b1236141e08d868cb70a8456740d3a17e034a326c5511b850e2e185838a8bb702c449044a78bea145c2d1443d8b8e40ba1ecc6790b5202c42e389210be10bc6008827505e10e1618987ba87070e0c1e383bf195d0e0e75483cd19610e066b48d9d07060e041f58d98870708c466e4381879a31841e582031b350d8e7f489be80e702c4039435599ba33a414f8d248537101442a429985320a6c6fc82311d810a6e11682331c310a6667c8d61045e3502142c299050a0a6c6b241a592820d74485419f833e06944f6835d13ed06961b183551475067e4d4899706ae26b20cbc4890bf61c4c3bc8535094d02c61ec843d070a02c456b81d9034a0e043268197033e0e0c32d84ab147e03d48b68455146e081c217843105962bdc41a80cd23ee0dbc3d643d9870a10f484243858bb610f41ec8c2b087a0e041c28231044a2c6c84a8b9687b3) (q (ReplayFast.packedGroup 6 0x814179840b0a1107b62d981ec84e30d4c15741ed875e19ec36281ed23a62d420f6c3af0cf61b14170924303aa28ac1cb86690b52305413887a51ee607b21d7c5a9075e05e477d84331e42305407a43af87d6096404f809b145607541f483d5048a090c1d781691df603ac0b184c1097a30c21d7c25907d20f542bf81d507ae08441908c150b6a105478683af096d0f5e8e987a508710f5612c84930afe075480982e110c2245446643ad84ae014c20543458816096200dc2370036133a1a1c3b1079a166a004c0090d850b9e00486c6840b18ac314864a83fb19e42f7418d8c1618c20c1c057204d05561f581ff0221033e2758579064102f60b383fc805313fc40e922a801300a41e68009017a2b12004c183017a05540048029040a126424a84e9019e2b940c68acb025e15ac02f85d7184e148c237418d819e060c05e820115c9060e1e58028817b02f403e8155831a033c56c80290796080c5ff40cf879a00a60c680bd00520fac5e9402983fa02f40148ad300fb033c094402983fa002405e820500520f445f284ff16be05542f58bb9053e03541fd805317d62e4c8d186cd0e82149403e4155840a15ac02f4009817a00240aa8009017a08140c18083068605bc21a82e6868702f40418205127210d416282e797262d7c1108bc8830708141738435040a10cc1a18bdb057a060a1a1c0bd00820814219874d17b6060e5d2818306850b9e17380bd02de002c25e42e7831a1c841024009840a002421980bd01aa0b9c05e818d02522cfa004c18d017a002459f834502520024173c3cd157d04a602d88da80bf13ac27f851a80130f341e58129068a00e40c680bd00122b9456c805f05ce0eb202fc01700bd00260c6902700b600245fa43ad95b6137c575405f80c6017c050400980a602f40208f29031a02f424d849709320fa43e6871f0e821cf420d800901ba0f5c012805b17e10e4606c8c0a825304a41e68ac48253063405e80cf02522d8a0c6c1fd077e0d0c396872903190d1606a80bc868702f41f48beb24362f5a0fec3eb017906361d68b85078e0f1456981fd17c905561f58b3a817b0d0c05e83dd02aa0f2c1df83cd168e2cfc3798abe82ab06341a2824f017a06341a2872b081a10041ee83d50c82126c24c89bd14ce05545434345831a1034200834506860f741ea86410936125c4e98a69151e0e440aac155080d0e461ee83d507221c8c3a98497092a123c561436385fe1bd21a2c5a3068629bc1ee434387aa0d0c90c87410e3e02f41ee87cd0e7e2caa1a1c0bd07ba0f5424b849518122d0c0ab848f0ea61c8c3e68b66831b125c24a8343031a271424d8a8d07aa101404a88fc86870d0c12b818d07aa126c24a840306c50d0e1ee83a1068a06341ea849b092a26fc549834304562934535849b092a06344df863f20e2342c52b434587be0fb21a1c0bd07aa2d340ab8c22831b063405e83dd0742125c24a90e507da0fdc1ef83e323e62b1a0c6c497092a126c5468a85017a0f741d084210871060e7848576817b08147ce8205092e125421980bd068606340c183f724621144229864f033611fc5634183840a10cc05e8343031a126c24a8a931e4228f41ee8a6b093612544b882ff0c82060c1e58702831b126c24b8ad707ee093c547840f11e20634255819312de45fc2368a90831b190424d8497031a1a0454886b112dd093e12786470e5d0d0e1f183dd0c82126c24b849908022a0c5438a6720e229541a28f95137a0d0c203c3cb1e850d1624c849b092e2a0c8388a550c82191433e868121d62a2c54489bd068a20121f1c4970932125454283df153902f605e8407081a0f7c54240bd881a095c02982050866126c24b849508062a341f080bd09d610ac27f8916817b125424d8403040a10cc24b8a8d20e2295c1f183e11e4228f412b88f300a60f542d1822b017a1b7c4b8803d00d63dd456440bd840a126c24a913b0b5a16cc5078a95017a2a5a203c49b092e126424a8a9d080e2a0a2d1c3dd079630b21eec3d507ba081421a83e7085e29642d18231147d296624b849518122d0c8668c06947f4864398868f165628fc90a8c128e7f2dc451f8b668b47308c5a68a3f181d14962b5820509d6146c2f585e70bc614942d1472f8c8a1d42395c1450fd50f761ee83d48e4310d45e943dd94b22faa1eac20507ba2bc41ea843516050f561df8b0707960f3458e8abb15720f522bbc57701ca2f1a1eec3dd16060f2c58e83dd160600dc1e683bf15760f5458343dd840a126c2178b151622485439f872f07ce2c347d28b2287ab1bcc58684df164508161ee8721164608141ea8b1524220f9c586472187d6081639083cd04091c861ea8beb17be48445eb83dd07d22c0a102c3dd07aa08145818beb17be48441f48bd6840b1cac1028c2316e200e426f83e9181108161ea872115d62df41e58c2d040a2f0c3a7c2a117211c861ea921f0e420f2c3a780390e82486c1df8b77158a2d9c3798b628e570f743958ab980722bd2390c4e50e411cae1ea84e507ba2c8c58a87218e42487a26fd21b0e560e8a1eecac107aa0f7401984df1e5a2ae43914ac384562e52560c3dd15822b0c1f3823116cd2b5e2298f9908a12b1e555846d13052b0e52c83dc95830f541ee849b16261cc455cc753243e08c45b843ad893612641d64a3f80ea126c24b9213147d) (ReplayFast.packedGroup 6 0x3b61f583e90ad615a427882550cfe17b491288c101061f7c21b857b01d907be5da8766831b017467740618ad615a42b683e904ae09542f985190b62014c00b801900c207ac02e81ef127e206c3b388950a562ed20bac2f1004904a62b4864a80f3100c03c856b170d01e612b81290806482c4a685eb0b52179433f8709062a095412b812908060fac2b4864b0fc205d404f809b10ee01e47ac889480f305d48c689f91a0e01e20bac56706ee463205ec0bd079a0f2c66840bd9d9a0f4466040a9843e3db2044c0a90f6e0222054c0bd011215ac0ba80bf03fe1c2471e8d11129202a20bac56b011219fc0ba85ed244a171420183b482eb15ac05e825715ee022433f817509de014c20582550e1242bc10388570b5210d404583311b8a26ec50d861502f22f7412541758af215f42a68b8c817f221c6a783c718a102f62b58089188e207c91c81ff1765022612b80f50ad6095453c8089017a311c0fb81ff227202fc4fa887f07c611a4233835b068226544ad8359123a19ec2da818c817f349c1e58d30817b022405f8a7904aa15ac07a825700a6027c04d8333017a07dc0ff82e911b644e402d885b121e3724360917706a62e4411789f510fe28ac765913d04f902f604d825700a6027c199811102ea12f42b68569017a10e422483430b0e192a05fc08914f209542b58257095a071c49f8c1f06b2236c088918d0ada3c3c201850b0a062dec10384b107f2024e5c1831681130fac12a856b04ae022457b8dc5011a024c00b800f01ea014c04580bf1e423d5c36d8207062e08647e185b517da280c31a4219a33e044c160843a817f005c12b8af704aa15ac22584310f72071c0bc80bf09863c1205fc219229a0d9c03280bf040d024e1d380928497314c61d822f1889024e12b808915ee09541f580930ad603d4029833322da022c205817506420f846e282170ada100c498920b0892081c7b98bcb1f86063e1b3919e82eb141c1d984c50049024e2b584bb247e3712045cc4f07a23562044c0f504ae014c045919908a210c404490e50126010c360408981ea022c228842f20a6095c12a83fd14f215ac256835919160fac0448fc30cf618b45018dc4812703d422884312332026c872408b8ad6095c1fe810b231603d402986470c9e024c007801704960c5c1418175084210c4217844d0c5a022c273818f01363bc40bc81d705661b4c367876f0d122004085855b05ca44cc273861b0a8a136468f42e5802e095c6a2889501063c2c645418f802e071c7e1874b1a8905d68c58317002e003c07a864f0c8e2af453c856b04ae014c22981750876044c15f88330c5a12b47e1835913b905d60c9819b086a16d46a882c102ea0cdc4da8c8a81270e9c07a864f0c8e095c12a83fd157a462c2b58053004a0ccc4118093086210bc0c781f500ce06740ca862d0c8646141fd418f80a6009407a85cb0b9e195c323820705ca0174167818f05fa071c0e843fd81ea2af48c58053220e07fc01f802506661b04411916d0c8e195c218842f05ca063c167868d05fa071a1fdcfc301110fe61a182c123850f8e53c887f118e11a433b84671fa224b21eec05507fd0f5e8838183204e0154050427d88d2119c13e42e5906a27d417243d59ea222f423188fa875f39ac2c042af855e0f341e38da0868b04bc44642fd85960d9c3b242eb806a20a436a86b70d9a1cf415582fd1e3e122479142e9a20e00ec46d911901961a32172c81b04790ade14f865a855f318c1df8c6484fb26344ca87f7090a27644c3427589ca3cb20f6c0832061057615b82e3180904c606a82b70b520c5c09880db01920b8a098c227018f18a4600857f0576057413e80192206447431586291a0e04c412b8891062e031c1298a5a82bb16cc0f6820505d20bac172857f057644740ae8275026105760f6857f0576081417482eb05ca44740ae827584ae2244063c0c7040d05760f6820505764674191862b0c520ba417582e502ba09d410390a91f7907b62d982af0afe07540f642af8c560abc170c1c501e90abe15d857f0c5618a481085030ba608140ea911d0b6615243d6854f0a86036c12c427b9e060a6a13ac6550eb107b6267834482630aec09880b706dd04c615d81ed04ea16a418b81ed04ea04c43158629003215ac5b7824b840e095452d413183da0c8c27781d5002200bc1f384150262284414d41ed89de15fc0ea824b148615fc15d827d064613bc0ea81ec849715fc15d827d064613bc0ea840b03db08141f38a2682bb05742bf82bb016e307c13e81ed0646096431586290ba20754653854907d214ba0f6c15d0c5607540f682050cb2152c65341ed816e057460f81d50afe0aec13e832307d20eba0aec57f057602dc60f827e816f02dc1f481ed06d602dc7ba857f06da09fc00e827b05c23c5c3158629179a06541fc820502ba0ba4128825916de253205bc1ed0afe0db41b5827f04f6006400e862b0c52092c172815d0e4e02dc15785b30b490abe2bf81d51a1902de12680b6849715fc0f6836d06d609ec13f811f00320074157889507aa0814179824b016f367c20180b687ab07b41b5857f06da09fc00e827b023e0abc44a839703aa0ebe2d98a26872f091410b42af83da15fc1b6836b04fe09ec08f801d0c5618a42d481d507da13bc15782e9144e2dbc10b82550eb2081a157c57f03aa))) (q (ReplayFast.packedGroup 6 0x1052134c2d304d1141e28382031dda0f1476e850b81b22bda283c2031dda0f2c76844e189c6138227dc86910cd12760b2849c85c313ec32382e089f7174c7c385b513e912d612b8a22851708047c6423d847a12d4150828a89d310bc40544e592fa14d44c044df974e2642198c331132111e67b3874708f1137619d85211025136643e846d041912f649d890b091625020b1c1f501aa05bc005816302d2010408984bd20d612ac341864904b20b3426c44bd822603540b7816302d212f412c84dd1e06105225ec061062e05bc00584bd2315136618b833509b112f604d84bc89bb01041f4808301ce0914747804f07fe105226cc6c90351133e214831687231ffc1c882250462343a1fbc3f707d913264c182ff148111be4488058883711bc8db4393839a0e4a09fc19b027d0b3600782cc83e313240f843978cea106a043c087072d13160638b72871706dc1c5444f8322113a196c19d0659109e26984268977064c45244b9907638e20b8cb3102e10f8e1f18acc827f050409f432d83220cb225bc26d05d90c0e18182a685170a2c1518d64896b2b3c5f98289047910466e391c883670d940d9848b0a6a175431e8f38873315040db83990e061c641e28410896304b413144af93da2e2224dcb89078a201a205c4d1110604ac205449981064612125c24b0a2608c41168cb6859b007404187c8848316d4089836d0599007e01d81ed18ba007c07340a5814a06ec33a91e30c221c442878f4f0482081a24ac1bb036a259a247ceff1f5a106a1c8cd5b0446394a0f8c4b9098607c42e6402d805a28e463b802719d502be02980af08290d56655822f0b76328c1c883eb06a90e461418011192e0a4c4d6826286ab2e4465240cb8c963dac16b85f081631724300406f802e003406580cd22321a3202cd0371f2501560ff80d9040601542f9843505d60e04097805915ee415c5f08b6f232627741f5817906aa0c240ab890a80b3126c10180550be610bc7b583e708f610d41f5817905d60e042d48415176648e409782031312277202ac3b9007e02c421a8431040621cc005801700ae016c02c805500de208c24783d70721123e08988d71dea03d47ca81c30c8e1a544a24391801600fc058843100b6005c411806f024e123c1ea40b1807e0e441f58179007e126c101849909de10bc0588381024e125425a40b18016208c00b80b0892b0e041aa8179024e055c24a43b981b24492058c00b15a20ee422889170326193c51590cb01620b1a24dc3e7093605d420291248937155c2a680d904b1039e0058f810106058c0b48851004a1f8c12280e689330b3c43985f319a5125e8e287d8892b0f14758448f812a0d561018d3d1a4a33a426e848f086a10bc1c083551a7604bc7a9448f9a7a34942ef8d410be61d2469e848f09270f44622448f8b1a0b3c01e8d3d078a0e4469c430987020c2414f82891ba111fe72c846f1cb63852237c22f1d650f761c085bf1b6505d602d83dc815f02bc0ba43a3825e217a01cc039074509fe00e8cb304fd11566568c7282cb05940b581a8889b130c25d90ac8887185c35e44419e5e24ac308898a886f260422d898e885731bc0bc441b8ce219ac55a440b8d52189c6b982231afd101e4c8806b12090ff633e8d7687f7420c41443f993be47221f1c2a115590f8637189da87670654178c25903f21fd2137c2f104dd02666bd8d6f044a36c203fc099010601fc197437d864e0dd21bdcf110b7109a6377826886f30df41bc837b14590d460ce88e886731154228812516a50cde2de89510b8225fa198c995125a3e7c4ad42eb86720bac1f58ce685d70fac1a88263006a0ce406c82031a66212c6978d2d05d60cc41f38d2b066e1b340eb859711060a4c68b8b6f09f10cde239833686a3098c19c8203085e0cc4155835107661b4c3b783eb1a5e186c32984ae87670aac01a810686a334cc75283c516fe3a7219cc33901b2080c1188ea5078a2bdc74e4339840603646f28af710910cde3a088251f4a110422183ef183a34a2198c3311bd1020606a808086630fac69a82311d4d0c2e71b82251d4d098e1318cdb1ace08c46ca42638616364c1f582630406317a185c3eb07963642181c3230479098e1e68d9080230c8c85f808315aa132c1cb827f223a2464008811f109e098a17ec5e5040a167c2d384ce805b00cc01680391875085610a82b716c9085663990e918ad052e4da8567029630941908215200902c6265819b03460ccc058821506710bc64a1830b060509be5178a50821f0d6c1a0830b14c901e603c85a90cf20bdc7c385f080f30bc417b807906da043c51590dd04de026c8cf407985e2305417b80791ef60bf203cc2f1182a0bdc3f783310c160dac51590dd00f23be41798cc303c90cc617b8c1505e20bf68ea80f483d707ac1a842f185ee16bc4fa42e590f6248c4eb427d8c263daa10fc53519e107ee29f90c483df081450d885682eb0f9c1ff40ed880a095c29380ed02ab035411340ed8402035406484fb04ae195c129815514fe10147a385b101d905561298257080a1972076d06f1f3a1fe441d4079813e026c0ba406180f2018410f40798ad601e40aa406181da07ec03040ed83fe0fac03c856b01da15a413e87d907d2095c02981ee84fb19fc12b808304aa48fc37887df11b6196400c85c707ae3f3a10fc0611299) (q (ReplayFast.packedGroup 6 0x7e489c8253074e143c1f3825716ba0adc172831b018215843bd8f4f201246cc104826f02aa26bc1b4813f0351040679984d0812f0fac1f380d904d6040410083eb01b2025c6ae83d118a5025e1f5843501b23bc410083e7017209e46688c810bb231a4665822300ea325404b80c901b61a9c0ae86d52182327a13cc3eb086a0364778820107ce1014248820104f201d41e88ede84f3080405c812d04f21a6c351809702ae2d1213cc06d009601341e88e2524163b62080c435017232ac7508d331d46098c03a802702ae025c35286a10d6a1a641a2810100d909ae06c807319560fac69983d11d4a379c1118e351476066e1f5840524562d4c27f918304a6049406d88810b2d05661f08a6a828f15c455b412f870204b412540f98b6210aa075cee707923b5a072cf5708a23c8422985cf03361ba2066c0e504d5007e066801e819713b4856408781d63c64191816b010e0b8c13c40a5857e030a04ec5970bbe11fa04cc56d0d09017e1188575053e0a1c6c540598a5a1fd2023c0471336242c17f8996808f011c48882f91219011e18282fb1351008e04e856b0046080c02f8047014a026402c89f50b6a032c21a84d90705032e04c802304060804065809d013201644fa85b5008e029443e8047014a026404e80590e1615ac011820300be03e41c040598132011c052809d0ad613ac85684fd0046080c02f81f9040244e4177882b024e064c7f58059057a224c7af838109f603e61c183eb085e0564633849f078e138c42f80e11d5d0296011809d0ad6017c60a81c300b2044c8cf9243246a0fac80890771f9d0266100820306aa02742b5805f099a0f1c1f58be71d39011e04e84eb215a13f422680230016080c2b5805f040203d48cc8917086610bc92184cd231621fc4fa838308d2119c2da8f3c804702742b5805f09d607e4100850f067a011c5ae844d215a457c44880a509fa1a14162864b14f203d48cc8a370326068c22180230656197c7e18251013211040978c18808f011c16280a58ad602742374047808e0804275809d0ad607e40529139098a0cf4101805f0a1e2d7422690ad1122245c51b8a6d06ea10bc0cd8193034612ac322833b13a618bc26680c10e160c6c7638535107e21aa023c4eb013a15ac0fc80a500be30540e18b5d089a42b48af8059122e29b41b3842f034605c402391dc814b02742758147215a15ac4488e2705060e9c21784fd040207e42628fa3081e457c5ae83e707d60cf4101805f0b1a143c84c813f01f21fac23e8375024e32cc3938663014a0abc5ea88b112ce1c344b142af866e14ac0d6848f0e2a1e4c2f0894b08c21ae44268980814b080c04e820111361ae40524147813a13ac100856b098a080c02f91171d8e133415783af09c6037c1d1413f833606740a34047840615ac04e84eb01aa011c856889106ea04fc3f5416582ca018c7d440cb8f4613ea04ec56b0bce027402982010bc6145425380cb21320bc400181951385029610084b0813b027410182010b62032c0528155135a0b5e26881331105032e28a85e30bce08040e988df094d029604e85150406080406a80ed05ae102a04ec5150bc60804275850f014a032c12983b3013a41bc1cdc4a50cbe21f42a785850736047a2a7c96b0366244204ec4eb0402178c28a80a50196143c12983b30b5202744b587db124a3e7c4aa861301da198204ec5a9037e027408f8353125102760df81c1080a02740e28413867a3ddc6e943b38fda259c1d9891b0b52264c1ad8f2f090a116c4c289d912f90ece3eb848b20de264a065c0a5094a10540659098873706cc48440cb8a2a178c2f382010006155c06540cf8efa1de440440a5819e0ecc4c587e9067a145410185e3040213ac2878965014a094c076892b0cc217e413e903b12ad02964c589650cea1fa445c80a523c624ac38b839b0efe3a144c743b3a0d620ea0e2c66b1dfe1c5c3bf86110e6614fc493411f9326184449740cf823e071446f80cf01720ecc83141c58016080428a85e30bce129a067c54f0402002c28a81f90bc6179c27585b1038a1dac06780ed082507162d8854f03f2179c2a881c50825154646f820109d620ac6c1819b200a21122a7c2010a2a178c2f3854e823f14542f185e70402047c2a7cb610b2e3a6c065411f8a2a07e42f1820109d6153c4158d830ed6066c08f88df200a16c45cc454f9316143c2a785a9131e259425185510f0222e22a8c5150016099446f809d044d153e4c5850f0a9e094c4b284a30cbe24ac2d5854110fa157c4c7454f9316178c100850f1172153c837898e8a9f1e044b244b189620d5218ec31d08d226c22a6c44d0c0e198215ec2bd1e390e6e2cf801b0735152e63b822f198112864b884a11319111e83d844710d5128629f84a08a9328ac33444a18cda15921aacc7306aa2ea20a8c9c108b611a42508978803300640a845458a2e48ea2a1c6390c7a159223cc479232e11cc5ec452b9ede24744b4898721f6265221bc43708d21da2293c93f11b5030e0b180c28a4b0ddc0e18172878726643058566856f13b45db42a385ee085415b89f7054635b41e18d6a8a4716a477485a900a6145c28a884282e71f9c0b941ed819a07b2290cc3907a2337a28dc1631f0114662a88a7f0aaa1d9a289c5c30b15069e0708473034e1d120bac0e3046233da038c07102ea) (ReplayFast.packedGroup 6 0x94c01089e5156227245498a771ece072438c871114be1ce47a783f320120f4c11590fb0c762aa2064c40f04ae21f448d898b1fae259a010c02101b204fc16080728173103c12b80b901ae0552010c01300f20084097813f06ce001c12b80c908ce036c26f412f825e04fe06a919e825f035400380d906ce094c37882d681b7044c71d40d786b6298a05cc13f14ed0086009802101b2044c450402181aa004c03c81c101ae050406d80b90192094c01040db802601e406a81c1025e036c1b39050825f004c03c840f04ae262c4c789650192094c1ad892b082215043ce81810ab21dec2fc8f4f1f82412a06dc2571ba63cbc12981a112cd035e009807901aa070420980b90192094c01082171e5e394c492820b12a9032620782571316263c4b2895704a6476449540b986ce3dda010c0d5002601e412b8021132612144c281131c0d00860e0801300f203542098021124a25ac7cf839f12a900860df8325107a1014493401380260354441401384a603540038e5e80172a4c29a8a96800f004c1f580d90042002c0458073086a0b040038f491f89022e01180728043004c100802101b20fac04580c90042001c00983eb07ce036409780b9040216c42d480d70c760d241b984931a79035e1f5840f01b226242908469025a350c1bb8c448193004c06c80db0026036403983eb0382001c2d881568043004c06c80db00420324003801305ee0fac20790e50ff605e4423833d0172163410085e90b52316c68884370f2e1f52010c013019207041f59025000e008420780d7025e1fec423815b0b6208648a8842d086e132c118822b0c3605c46e6415b87d6032409781c1000e02e40abc5a902e504be00980d901b5035e00980d901ae036e21a807281af001c00980d901920fac87280d722fd032600383a700260fac1f38405081e036405c8435040217942f4842f0b6216a406d80c918b648c48ab8d09135e140c2748a1b13120f0c09740c9938203240ad81570c7620b206dc007017216a42d085b1085e004c2f485e5040216341d283a705ee00841f583e7080a103c12b815d01b634444e0866b06ba44bc3e987130ef23e5c31285f910ae11ec00d8a8d13062aa41cc89e282bb001c05c85a90b6210bc00985e90bca08041d3802107d60f9c202840f086e036e62d923122ae26bc2818a1b078608c46f940b98bb6004a003c01301b600841f5840f01b202e425a8f730506086403984ad086a0b042da8c6705b214cc097849f000e0e0206dc0d901af10bc039401381b20fac0098ba9110600841e383d11356066c5f3401381b6008c06b82530a1e071442c91f90042103c00980ed8a5214d4523401381b6008c06b82530a1e071442c80ed07ce101412b815d13e611a422d897d0fda171c00981d50671057606d802301ae094c28781c510b247e4076802107ce10142078535086e11a42e38013067205743f981d5802a10c4571852e838b0084202840f04ae0b9418d80c110fe150405586730aca1dec7a7823f0452161453c40db84a6035c010840f01b627d417280e590fe095c07a8a7908ce11a426f82e123a60da43da8b2f04dd036e06c80d7080a103c103920b20ae38f45c740d781ca03b412980d70b92458427680db0a1e10143dd8021081e095c21b81c508d2118c29a8aa0838b103c6888021080a103c12b80f9125625c44c5897b04723d2c7dd40f984ae116c27240e581ae17248b084051e2203648fe90dd0be610d41d39057100620ec6c040d7881e025e20280e480431014207809705ee035c01080e5081e101412b870b0636030429f8fcd14f1008606b809705ee10142078021022603ae4fa80e59e22462a010c09705ee008407280d907d6094c82e807901ae095c45088470661039604b81c101ae008417b840f01b210bc129820701ca03d206bc021012e0bdc1f5840501b217cc21a80d701f2025c17b80210be610d406c840507d6035c7b583e7081e10d4450842f08f626245a240d785ee47147b580790cf22fa406b89d50e6a03ac02341a1924a25ac7cf895482ab04fc0a881b7069d054619283f8827f29ec4ed8f9f149d03ae89985d901d6055c6d540db8a2a07f42a688548193270421b8989091612242318a9c8043103c0aa80f50046025c17b813f019207f43d5867906fe008426988210972424465e40c9827e0e9c01180db0192025c17b840f01b205441bb85670ee20aa427d84bd1d7505460aa813f074e14540fc80230192101491584ed012e0bdc1f3840f01b207140a8837b1b062a8c240826d05720c7475d81a1196d054606c840f07ce0fac04b82f701da055409f802310b2101491581c503aa197c12980db110a44ac31d80fb1a2210dc05687190e1e19ac4e0836502a211e426441d58a5e005421382d713120e420e2c3eb01b2074c79987ce827f008c04b82f700f2216409f81d51992076a09fc0d907d610140aa922b01b607e4461833d012e01e41d3825309da143c17b83e7081e04fc8fb878d0226088c25184690389088e62483231b050716202840f04ae27cc2518a33199a06fc0e2415582aa025c207825704a60a2c4fa89f3094611a40aec5c70a1e0fac202825707b20e6c19c84310855055627680ed012e0bdc1f3840503f244e401181550a2a171c8ab885908622b8c29791530595055606d80c9012e0bdc06c840507d6)))) (q (q (ReplayFast.packedGroup 6 0x92c1f580f9231905760038bd081f331d40ae80f9195d05760118cb918ea1d3c1008ca282b7001c12c40f987d631141188cb681c7038c0ba82da80fb15ac201825507d6056c66186350fc2057490580f900fa081a07cc56b01f207fc2cd83b1079e00e431b83dd1c2a05c61528b9082bb330c12a856b0fc228ac2a4863504ae014c0b981f70a1a329a0adc56b07d6056c798813b02ba131c2b5815b04ae0fac0ae84032416081c56e843e82b7056c1f5867b0806095412b862902e2057c04d816d02ce085c0bd8173030307fc044417b8e6a3d6408b41738ad6131a0b8c62904ae15ac33d893f111604440aec25705d1056e12b80530bfd05668c680a9045e02f20abc09b038e1d2a0aac56b0112081a0a8c0230425051e79d836b016e18d20a0c1430fd5048e011820681c308bc1168d4881873dcc18b879b01e900a66fb805518ea030c6f883c707a20fac6f6803919d20adc1f385d7005237bc6f983ef16261cc4011876f028e37e2061c0c308620e02061c05518ea03ec096842f1bf237cc31a861b07d605e424f891e80bb18ec3ef89bb202d00e601c809108fd00e669e803907d63aaa01cc05d1bea3af401c8b90816306ec04b40a180ea03843458b9e80bb18dc75e40398836020c6fa8283007201040618e8b050e0a847328ebf10a20cb477d8123109e3e0405080b71f1e017405890ca80730a0c20d8df507020a3414f82ab065a3a2c75f857f007244144274039853e3a2c0fa8e1f05563afc14183eb1d563ae401c871f0db21cf40a8823707d23ad40a08cb5009607840ef84b305a210740bd8eb682a33a6c04187e10436096442b8cc32195039e02080e6828307fc2cc8e8a827f391c44141319baa347c1188e7c825f337c1188db28117119c46b4089881a095c2b5808b025e060c81383d700b603d48c584530862372412b89f50112044c35c412f8116095c12a81f7081a01a40978131027e0cf417288c710fe218c3568717206629e2098c13104ae04bc174808b04aa441c20688351106085c046844f10621a3489283ec8263095c09782e9011609540fb840d0262220c04682eb07d904c6141813f13e904be045825703ee2dbc206812f02620a0c1539193027f44e407a41318116095c12a81f7081a01a441a813101ea29e489c91cb05ca231c43f886308d2119c35689950e2e0e32098c40d011620d4167808b081a03d412b856b16de441c0298b610b2e47ac01d8823085e3722097c08b081a0b1c0478834811701842b58255081a0a44384812f20ae2e3c045412f8ad61c242f98291081a415c21a8b8f05d5047e09580df10bd03e616180c281db007c7c08163040d03ae15d90b081cb13bc26240d9828a10f480c81931fc1035e02980f5220e0ccc22b40d58376204437087a881930b7c76483cf1d85024e47088ef05fe22fa032c0650779023e184828504c60a941478dce80e70f44834401389ce1382004c25d05f20cfc81a907e800f004c06c8073002610140038009081e04c404985a9000d004e0038013080a00242078e4101d5022e1f6808d1105001e0048007081e036412b808b05ee023c06a80c9094629dc2028f1101ad032620280d504ae032400380d90a6a11a44af853f04a64314492878301561ce41fa83a91d8d035620780b9817229ea047c08b0012103c0728305011e11a4512408f81ca06dc045835b01da0354202808e81db11a4072c009081e095c20280e512821f7449d893d126a0d6c41e40e5880a022c004840f04ae0be41a980e513e6128c4a98837128d0396202808b05ee103c78887bb086e039400380d901f23b1a072c00701b2035406bc5351d8d0356004840f04ae154a064c46912cd023e29a80d68117035400383ed0026035400380d90116094c04740b988d225aa010c567028627e2005c20f0e4d00260048021000e103c0058209017229e425a84ad01ea19d41ac8faf0b6a1c6438887170ebe1c143bf80c9080a03942368511094103962da911b0c6a2aac1b48fc714c10326234915d08ce446c4c340b9862a002c00481d30b5607f204bd1a70ac1002e004800b0b560c547c3880e8017002c12980d50042103c32f80d904ae025c441887f01821c2c1728541165a0d6407291c8812f01cc1608226801700248b1840f061e025c410831080130354064840f04ae002455880210cbe29dc2028a93015a1c447a7800b04124024076400b881e008432f800b0192282400482571562272453b80ad0e321c3c23c8aa90e221c144c580d90172297c83080ed84a6279205ccbf908b22eec2054009880a103c01080c91412002c32f80d7136e29ec53589650cce14fc2b187830f0a1ce412980b913b6056405583f31f7607641e98a7116da28d400481390c7629d206bc40f04a60542064c00b0042103c32f80c901da101408f80d706b620f42348912823f047c234887c823f20f4234897681af122c1ae841081930084064400b8042002c06b80c9823e11a4064411f84ae11a44c940d780160084076853504ae002c1298021081e197c234887d023e3cbc28880d70fed03b6234854e81af143c130400b81ae095c207840500422824129800701b203b41878f11001614d429f89cd13d229ec7a18fb90a1e1c6437f873906ea3eec8a18aa481db103c07680d704ae1014129800b0a6a27a44c7839914f5035e12b840f080a) (q (ReplayFast.packedGroup 6 0x37f41178225007239240ff82551d360fe409d9095197e2ebc6d18319064639b406f82ad1d9e0b0415842eb815208c405e408d87da095404642b190ae432a156c41f052a2cd2046c08d03d906ae63f823118a104b60d58231025e04b462841ed8ad62e220bec47f14062e22081c12b020505ee1108e5481e306b41de83310182111c18d406fa416460c128401f803e080c1aa401f82f60d546ed8ae11d2e1e545fb822f0076007c04181ed1d06098c0a9808902da01bc0ad8025048a03c44518e931cba0a4c783417b87ce0d54101817b03ee0bac15682b11bca37a46f18db91bbe073427a817d1bc10ac61aa82eb055a0fac101817b03ee072c1588d3119f634d46958d2f09ea05f42188d2c856308c4156c35504063a9428583c51d390a6e8e7869d11c50666100811081fb0ac41568a070a7e0bc405380fd141624cc1f082fa81fb06644cd82f1055a281c07e82b083330bf48358a05053624cc17f819901b2117c50042ff85fa41ac502829b14160bc449981b505620ab44368a0685fb24cc15882ad140e14fc17880a705f71ac446b429b982a0a6a158c9ff126611a42008a0484ef0b6c13b837a855b1034502846912650a6e50283e101150a2e18583e71e1909c6124832e810b00ec87e8b1f0109097e45681d484bb2c246bc40f3818e03ca105c50719a9065e1ae819683df17940f7414b867a052a0cec2ab07f5053e4d98454829b0acc0a64129833a0e6a08ec56d025103f6053853f1ddd03ee24b8336800f12ec003405d85ae071482182e080a71554029400981fa00240e4825705de01742c7828d0cfe15ac8fd84630515017607e80090392017414682ef04ae100c157825503aa0b5c82787111e9e4024104806101c501762368256801303f412b805d0012008c044825516c2165c14d909501f6432a004c25503aa06e416b825d01fa072417780fb06260b84130820b001103ee07e81c905de095c0ea904f0e223d3c12f820100ba16340ff81d5037203f40e482ef04ae413c3888f4f0e2a1bdc2eb836105fe0bec12a81f50626053c13081c5023a03ea12fc0fd04ae017417781c906c23a3412f8dd884bb095c236828c81fb0ab40ea82ef06a606e41c387150dfa057c170827104ae0bbc05b85a901fa0a34232828b1e56098412e914484e3057c17081d505de0d4c0dc83870e221c147988609038a411413842ad83aa0bbc1a9821306720e1c3888f4f0e321ce403e856b04aa100c16b82af20123f5410483a909350a6e5b085970eae081a13cc0291bd50176177805d060a075202ec27903920bbc0ea904f0e223d3c38a86fd0dee0dc41bb81b906c2163402e828d062e1194205828b04b60c9c87682ad038a04762fd825f0f410176189826100ba096c2bf8e3f023a0a2a13cc1c905de075482787111e9e101c13c80230112095410382d703b23d8c14d82ae84e3095416b40fd85ee095c177858d03aa06e41a983870e2a1bdc2d4828d062e11940fa828b223e096c05b827101fa084a02ec1ff04021634130831703ea175c2f285e900ba167c2d382fd040a0eb40ad405d83720754177835304ae0c141c387111e9e1c5437b82ff05f607241bb83710286017412f80fa80bb1e3c2fc85fb06760714005808d00b9097e29a822504f2095420182d720120aba07dc2ad0562097c07d812d0356320463685350a6214dc573440b84ae0a340fa8465223e0a2a203c1c90a6a0bbc19e858d03aa095c1828504880b22541a241578a7e3fda029c0530c99001e0038156828f001c0a343f9800e146a073c00701cd036602980d8865f001c1974093800e024a06bc00701ad03b600380ec82cb014c0b243f380a614621f7c0070a4d0f86003852280e3001c03843dd800e12621ecc007106102be00380ae84fb014c13e435180a60d421ebc00721310f5600384068787001c1ea43bf800e0f5a17ec05305f90ba600382e8831b001c0c6414b80a6052a05bc007016d0ef600386b88767001c28443af80a621ba1cfc0071eb506b600381ac8737014c5fe41e5800e07921ccc007204d0e4602986128493001c12441e7800e079a1c7c00710290e3602988408373001c0dc438180a63ea21bdc0530b990436029810c86e7001c60f434f80a6329a1a4c0530c1d078e00381e2868b001c49f433f800e21c2132c05304c90ce600387d0802b014c00a433780a61d9a0c3c007030d0cd602986be8667014c3484307800e0c1a198c007118d0cae029855c864b014c260432180a60e3a18ec05306690c4602983328617001c20a41c7800e071a184c00711750bfe00387c685f7001c3e142f9800e2362178c007119d0bbe00388d285cb001c455402580a60092171c00711cd0b8600388e485bf001c45742db80a60c8216cc00711950b5e00388c88587001c47b42bd800e23d2157c00711e50aa600388b2851f001c45f428d800e2402145c00711f10a1600388fa84f3001c47f426f800e2342135c00711a9098600388dc84b3001c4544257800e22e2129c007116908e600388bc8447001c4834219800e229a109c007118907f6003890483b7001c45841d5800e23aa0e9c00711d907260038902838b001c47e41c1800e22da029c00700a5068616090ca83370c2c6f44183a26a075a0a8c11b097d04de0a8813682f710d417541758f220efc1e58da882e725a42318a7281f3) (ReplayFast.packedGroup 6 0x132004c18100e600240dd8403002215ac905894d05ee014403a833d070e1c6435783d10176371203ac3d107610146201920b04aa15b42b580510fc203b41f5811d113e1cd2028c40304aa0e7c0c0920b129a01442b6801100c2280c5bd811d0e6a222c0c984490b8e005c10d806d034210ea036c2bf093901861e8824a80a301f4201856b2416253417b8dc500120f8403981bb080609542b4801104122ce42fb840d14560cf41c387111e9e018423389e100a1018685a89e707a21fc202ec2eb188d00262068008809b02fc1e883c50462331a004c04d00c201cc2018255055e0b5c10980ab00ba4024104806d039201ec17b81ff001201d41878bbb04ae09840a881c480f7018420182af04aa0b5c026807300ba3d8c0ec815480db018420182af04aa0b5c039804d00ba3d8c0ec9009041246cc170807d044e0da400482f702a9017610983590cbe3d3c3888f671dfe0e1c0e4867105ee3904146404d80c201cc2018255009a057c60a82e1055e0b5c1a091df23660f4c3728fef0e0e0172026c40d00f60604026806d00ea1c447a7806104aa0b5c8d98f6305c207641b3894d05ee002203dc061080615b47ca82ae80eb004402683d101f101b62018073011a095403d81810ad215b42b5807501420a3c0db838b070e01b411180930dce3712050c073015a10340c3408d858602b40db82a880f70b6405681b704b101d600880f9079201cc0558fd500ea1cec10486eb044e3d8c0ec894d05ee0e24646866b00d90136039840304aa00441ad82c305b202ac02683c500e901361148221009901862348569002215ac0c083d108b6119c1298239244a01841f082910f6e215c2688a1b049501ce206807303aa11a40ed407380f6060420682550ad601cc4ed81b904be3c043558f4f0e6e40247ea82090752131c1f584d080e701ec12a801100e611a44924089898e0fac74c407b881a100c535846912bd01d62a38fd51f9608fa039c1bd00e60f443d440738d561cdc1e28fd480db01f4030822280cb038467540518cee01ca026c3d1190100d662a820b0462320a009cc71193e08c462040118806004c0aa920b03ee00442b5810a8023004c044856b00223344009894d0806482c771402797223b32008c0130ad6138c117803900220894013803502a6022404d809f02de059c0b6894d04aa1f0401280dd00a201347194051813e026c3ab84c303a2100c0c6404d992635f40958f1a806b004c0448027002208942b58013006a38cc1ee8b911d2900d62b58013045e00e4008802700fa013401a837506ee09544a68345044a0144714826d06fa15b452d405186ea0f741918b911cd9013630683dd172232fa01ac25b004e15ac009822f0072004412a894d044a138c08f803505ba100c03283c71c9900d66be83dd1722368a013c55b004e147c008856b002608bc01c823109c60e540e581ed163234c412a807519be00d461386cd0daa1b4437686b70d3e1dd429c8619011a20e41bb837505760c6409880df04ce0b4416982d51a0607dc8578c511a9e04ac026805101fe1a1c03681af00f60b9a046c4e30ad608c40098d3100ea337c61386d50d6e00440a980890206314203ac56b004e147c2ad8231045e00e403a82c51abe138c04686d10eea14e430d8d58811b08c42b58013045e00e403a82c51abe34c46508089035501d62ad80270a3e00442b58013045e00e40f682311a6200c409882551406138c1e980750c3201e429c836f0ee61ddc18c86ed0dae03345d18d570862393a03acd3106ee02242068fb718a23564099908880633c6419182b900f20dc2008c56b002600c41508287053e0a0c1178039046208940088e2903da35f472b80c716810046008812f1abe30cc68f401185ba00446c44031850608bc01c82311a620894719801105ba37ea013c56b004e00e4117856b004e00e476f856b17c605ea013c56b004e00c476f4027804e00c65f183e903d9009e27180130ad63a7c11882251aaa394412a807d212a0b7444b8baf06320c8c6d684c31b2e39d461386cd0dda099c16882d31c4603440b686e8802702341f5808d0ad6009c0628105080608c477381ed08fe07d40ff82550ada15a47128cd102fa192c025814d0262004c28e821b002e222c771401380ea0e5401881cb0142004c77690bb0ae61b3436b86cb0726073c2798ed91dca11241da40a1872a10d46d9842f01423b92082c027018a15ac0f6823117c63b7a062c0270ad607fc628802b1ab2357404681ed08fe09542b6856902fa053409880c5086a10c46af8d57052a209a062c56b03fe31440138d5d04aa05f42b481ed08fe15b40a681310056212c66f80df0526075c36a86b7025a0412013c56b19ea009c2b58216804f009c034808d0ad6156c70a8e1108060f9c705839500ea147c15680c51ce2385c30d85390ee61d047188b9f08e2383c0fa82550ada15a46de857b039a1a1c06e842d021611240be811c855b01340258e05241636f2062c56b018a07d46de40c58ad6023421a8d711c2a0f9c705851f072a384401381cd014210bc707404f809e0092046c1ff0ad60234062421783fe31fa046c2ad0ad602340ff83cd18fd023615684090ad608bc01c82ad04aa02340ff83cd0c190236046813b01060294156807d0ad62ebc8c0821706460ac45808b90855b023403e856b1d9a))) (q (q (ReplayFast.packedGroup 6 0x24405687130ef21c44382835b0bf62f643b6822b005e3f1c0c7815e81e7034406c80dd820641ac230815081b3004405d8047012a0d94244813908021ef40a940a3857e3312050d19f005d011e050828f0022095c0ed80a3008e1f5c10c40a182f6076c02380a1038208640cb8f66814702840e080470432121c244825700220a3a050c17b01421004154853f008e0864008828f06ca084c0ed81ad23910286050828f04ae206405140a1808e086412b81b302f5011e0ed80a1008e0a3a050c0a104ae0f84051c4670471011e0508257008e00bc1ab84671e5e08e422d848504a603640e040a180220a3c023802f02f6076c1ab906b04720c1c7b087170efe055c20082a8808f05ec0ed86bb051e084c1ad80470bf217ec2fe81c105be3f941b382a9107a044c91a8256808f076c35d828f06b6084c0bd804704ae06e441e821f055212140e081451f7e108422d8252808f011c83582f702b608e4198885308c2094a023c17b08020aa429f81db0d760a3c1ad8213021100be07e812511ae00bc83580dd0cea0284079812900d6011c8f08f5d1339011e09480f30146049446b80a101ba0d744ce86fb08c6011c1c28120825303cc06e80a1005e004449a81a523c1028e01780110146100450940a38142037409288d7005e00444a080a300d619d40dd80a723c2118c689836314320ea4810819e824b03cc2eb80a101ba11b449a86fb08c20bdc4fa87bb126d04860508a0d0f66267a06ec0dd11ae11b409240f3880200ba06ec02f0022037433580a1024a01ac0518f5d02cd028e835802e8143028c017906b0141028e01780fd05ca06dc00881e302560be43338eff0e2e1dfc017812b00220be420081fb04dd0286172846d11ad022e7b5802310b100be017808b014603f4079846b11ae475c06e8ff906b6059c7978187090a036405040f3824a028e04580a323ae20d2051c0a301e600ba051c02f0c32028c23482e48147028c29a802f024205240948fab045a384a094c129005d052601781291ab50486051802f01220fac090812988d24222090c53506962d241e78eca814705f4090808b07be028c7f28651028a3efc1ef90491f620524210812907fe2f1485f827a814705140518178824300bc0908185134e159c7d54121805e02547ec8121143e0ad407e4121824200bc7ec83df031218ec4fe4189805e0d347d3818588d212f2090c02f1fb202543398a13014e27ec4d2411d8b520772051c47d08620fb2045c0a3005e12e404540a3814607d4100833d005e03f40ad8f2f0242235c7a48371030a11a408e41859d0e00ba090c02f0bae0c5c5bc84cf0f4e0c8c80988d7005e11ac5bc811da452421a051c83507c2028c19e80fd06e2047401790330e321d7c0df80dd04fa061c83290ed0141047619e802f01fa40cc38b877f0e261de407981850b1a1d6c2f940f388d22502051c07906e20cf401780fd02b63cbc13e80a30396360c1ce832303460fcc12840a3805e2e3c23485c70ea24222017c0a305ee00ba051c02f03fe00bc0fa80f3023a0bbc07e815b0cea1d843e590690122082450780a3049624ec236846311ae28541f0812106e103ce177806b127500be49d80fd023a0bbc0da846d11ae0f8451287810a6a0d6c28791c90c7a1e842c685f2802300440ad832b005e008c33e8c151fd606440c9819501e6090c0c48755201e181c06941898b6616a42da862906de0844432834f13ea0c5c2818dc881e700442d985b5182a245480d832101e613743aa4115905e10ea008c67d182a00bc2008011003a0dcc1dd4011805e10fc08a8635045230540c4802f0cfa18b400884f1075e181c069838d03ee079a08ac635045207e408a4229982a0afc1fe4115982a00bc33e8229089a42f41fe8011022a034c3e483d684530dfc83641898c6a1004905802f182a0624007801722162d4c21f829719b10626200802f0cfa305421f81890775006628180190475088643583011495086e11e828306062d3a05fc0bf012a03fa041c6210c3e082a03dc15b0106026c03f837506ee0d241938273003601ea0cecc6d18b2321c644819d1909085e1098095123e14d40814213851e14d40bd420993420bba0fec0c110fe1c2c7d383308127186c04982311c1e0f4463d41ed861e44e2090c557024209440598cb3040208441c0802507b60cdc1d3843e81e311a45594009801203c20aec00902b9079e004827083cb002414541d9801213920ebc00909bd01c6004807083ab002424a40af801202ba0e8c009072d01fe004807e839f00241ea41cd80120eca0e5c00903c90726004862e838b002412441af8012079a0d0c009071d06360049036830f002450b40c1801203020c0c009154d056e004815a82fb0024185417b80120c220b3c0091345057e004895882ab002454c4153801225ca0a8c009132104b6004898a825700241354125801224f208fc00914f904760048a20821700244be41058012253a081c009123503fe00481fc81bb002451440d180122612066c009149103160048966817f00244e740bb8012264a055c009156902860048a1c812715c428f8473173e1cc43b7868f0ea6164c20c845d091902363ae822280fb0c8403dc52f05b501d618e82ec80e700140124051824a1012026ced31995004680783691aed002600480110ad6060463c811107d6) (ReplayFast.packedGroup 6 0x25a40dd83870df61c5c4ba877f080226341e880c30162150c16080751f0e10ec1b687b5082e12b423b898680e7074c0238469051a004403a81090a7e100415e406d802601b4039806b051a116c142407392fe116c4c6406d8026073c19e801100ea0f0c1e8806b016225a2009c01301ea1004009803f00e603d400883c302b601ec12283b721ce0ed40b984c303a23d7456f812700da1faa039c07b0276004c07a80110802225c3c484a90e69004e0ad807b048a091c01f8201001a0094009805d00e601f405080990c5610fa050c13b029a045c2678bbd112d01f60b681c680e701740088049887e10e4447844b1129004e01f807b004a01cc1f580110a4a0b041d38012804b056c15f8087099d004e0068201012e135c01a801102b608dc003852508760a0c159844b084a01f40128049002642042b9878721b60672039c15b00f600fc100800d000e030c15f82c1074a0e9c0be843b07b602cc211842500e5025e0d58cd080fb004410780c50f7101ee01f8201001a01ec03e808d8c1a02a405e83cb191d01f601f800d0402056c0038f0302fa01ec00881cf00ea02f203dc3eb1b8901d629a81d700d6088a01fc00d02b6001c103803f00ea01de00382dd03163c0c5b44075801a001c10382b7024610fa01fc15b001a001c103844d002e0adc287803f00bf0d541e6879480af0fdc0be4017800e44e44f782f5002e2cdc0f5403f87520304198803d00d606d4689831b080211a443f403d866203044fa833d02b6001c4b481bb012e47840eb831b06d2034c781400d807e100403e8057001a00f41ba832902b60914174910b040607fc0e380990d1a06a439383b90ffa372440f918b077900f601f815b00ae0914123807d05d2003410181ff000e00440e3803d1eea068428583ec807b442c30e832906460da43468325035200bc1dc80d9040a1ff401e403f807e0166008817c807f056c02b807d05d2442c006833d040607fc003837706ea0c8c108805900ea07c413b803f2279016610181ff00d2002400f405780fa0ba4006833d040607fc0ad80071e062e24441817d00220ddc1ba807b100e0f0438083b900ae12dc004c0090662029c18d403d9b92243c14f8174801b01f410181ff02b6001c1748077007a00fc02c8367005e00340468f0306460a6c02f890e811b05040be400d80fa01dc006803d007e01641b3802f06d60ba4885861d03fe056c1fb910121c201ec713821b027d0166174910b040607fc0348059011a007e00f83cb1355023603c83f700f70ea478880c104420cc405d831a80b3056c00381a102fa1cac1f68a3100b20f9203bc07d05d2442c19e820303fe01a400390a300b627ac03b80d900ea163424d8c99011a0db41b381a11eea3edc05080c104420c6c29f807a8143007c1d083ec811b00bc4fa801f074219bc02f888880ef428c03e82e903fe01dc0468367064627d4441408d80b601f4174910b0c3a0cf40ff80070502068407b84cb0b06448c10e81731106030419891e1063501de851805700fa056c30e807700b607fc00382f30c8e195c128832303423e540be407d83fe056c003808d077e00ec056807d07de3c9c02d805701420bcc6dd918a8143187405b857f23260a040a18e45246602642db80d6811b0284077808c80ab0154068408d805e474c106805501a22e446fb808d19d1028605080ef844e07fc2cb8007050603bc77e913901ea070c0bb832d1f4503be101847f019e01541e580d184f234dc1188eac819f0d4c1af89b8811b02fc29a808c818b070c1ba408fa1623272040cf0302f901ee52e807a800f020400381f903ee3712032c0651a6d0206121815a80f7033c8624007800e008c0fb81f502ba07dc0fa8007004603140408bb500f6079c132407b800e008c03d81f703ea02047b58817038a034487a408181020fac0fb81f5039627d42dd83cd17ed02060fb800700f607d40e582c507d6008c0548283017a089412e80950a6a16d45c8822117ed01f6163808f005d01ee0ad824303ee010e1f58342800f0fac003815b048607dc1a1400783ee07e40fa81af038a001c0b7889501b203bc21f804301360092003c3eb01fa010404081f90316056c12181e9039606bc0e680c509e201ec03e83210b1200447c3800681fb056c12181e903f207d40e581cd018a03f406c913b022a10ec8a983270a5d03f606c81cb1f210366165823d005d034606381cb06ee05b460240c58f8a0fa40fc83e703ee30fa05dc6670a6a2262056c2a7059e00ba04ac0ad01b20344023812d037a025405d90650ec61c6c40880c4812b02b406c80d1012a040c03c814702be03cc07e815b06da04f4301812d018a1c743888705063e096c0178f3f020a06c4214818081fb02b409691d708ce0542079c33d068e03768e9802e812b04b40238095056a031206cc0ad025a011c062867701b2040c04a835923c61c6435789a502a63ec40af816108ce02ec40c815081b302b4096814502fa3efc210845b021502b60628047015a10040a980a7049e042c00880bb0cd6203406e40ad808e075400880bb018a02b438c86af0802054c3d483c7002202ec06880d9020641ac0a8804703aa0314332835b0802054c053900b01fa056c0488351015a1c4438287190e72070c1f883f50a7603cc0858475088a046434a907702be482c3028fc681fb)) (q (ReplayFast.packedGroup 6 0x1c191827f04390056160812280271f9470b400d804e3852005c007040e004400285d7000e00a41b680c2800b0034009815b000a0044340801b06ee0dd418a80150a8a002a00ac007002a003400280110026006c1bb8315040e04dc1ba868102b627bc2a2805304fa17d424d80850665006e002906b00190056002800d20d600140068201026e145c10180230d0200440ad801306ee0dd41c8800b13de00947da803f07d20364139801b0a5e0052012c3eb0201002e0058211066500661e58131135614047968f650755001600680190b62004c0038005005a081c012800d003216a40ad8371042200ac28580fa805700b40098007000a081c17480250032187427c802f00ae00aa016c01902b6004c0068315004a091c0f74019800a004c00685f30f6207fc0178025007200dc64d89ad00ba056c122804501d23d241bb837102d61a5c107804e800b00940118201001a145428b808b005a0f34002804707d6004c02083230572056c00381e500960064872804c808f004c02083230046080400685150a2e022c01683cd000a056c003817d1e263bcc00c40418046080400685150a2e022c01683cd000a0a0c2878013067a001c6c180d905ba00040208aaf0f2a04cc023809507c2016418680b10f0208c44a98cff05a6346a02cc00d07c233ac6ff80db042d00160ad8245005e00e411e800500ab25741f189f0800b056c009800d000e10c40f28513097200140b2402d84060804011802d005e00e40a7402d82b6003410085150046004c003802d00820ae40f2804b23ea01361ce8ae28097008c21d4041801a008c100808b02b6036421881130a26079400c8211002900b61018023008200d4100835502b60914006808b0a2e1454009802d00963dd43a1852d1f060f6419483330ade162c0d491f5222e3b1c2ca82310c36313a025c3ed0083080c100800d0046056c009803f042a00bc1f58e3a807f001c0c58a7f059900e6009800d07c242c200cc00d062a004c1ba81c70cf2047454f801880573724487881f050e08c409883c51ce5004e0098203005611fc00691d7079601540ff85f3007e415c21a87ae8057004c00683e90076080c0ff91c500e207cc7934013802600ac01c824b079a00fe0708065046637fa01cc02b002600348eb8039068a2ccc0178e3b021a01fc0a583150a8900e60158013001a475c83580db005e0d4c1b080b880570fac009800d23ae0184125847f0046080405682990b2e0a74099803f10f9004e00380f9002600a401583eb00c2335c01c804b0046080414c859709ce0a84650813317f60c3436980950f02272a009c0f9001a001c8c683830046080427f8a7f015a056c009803d1e0601ba01ec2450082305a012c02502b500de5ac83d116010096003808080430b2477a802e80270f34068400d801a0084009802500d6074c1ad8222804b25a41ad8994802700340e7802100ea004c0ad8237000e388402580250072008c1008df71d823a3465086cd0db2077c0f082d109ee0cc403591e712d100961e8800c804300840068013004a18d401183d1007100967c2806b01e60b8a010c013006e004407a800d039e004c0ad8007007a3c0c108863500460f6c1a7400d80420094009800d01f200de0a380cf01b90086012815b000e00847818013001a03e47bf807906aa18d45158201016e092c076924304822742012c00d0026056c0108557016a03e4106802506aa00dc00381d7009a0d6c0878dcb11260882026c11f0a6a2a02020c1690f7e018c26a403f822600ba01bc35501f2056c003824b02460b3405687bf0082333c18e80830441009601084010026003407c820d0496058c10083eb0a96009464081711139009611781d718fa188407840218026003407c815b000e0164106817d004a0ec4125824507f2024404f9233248604d4010833502860c3c03386f91f0a0cfc1bc83a9036a029c31182e702360332012c013001a0164125835501f208340ad80070136027c1d88123048a02b43df8311063a05cc1ad8220802700fc02c803f004a056c009833d001a08dc0038073198e321c5d586dd0db21a4c366806d02e6074401b81ad06ee0a0c026809107d608d45d18cc0809b314c03e80bf10ea33448e483e7009a14f429f90d8806f001c643815b046e331c5d586d90d9a1b74392803710ba008c03e84d10506023a036c17d000e321c0ad8237198e2eac36c86cd0dba1c9403d81c300da0dc4141803700fa0f14668407d8046320410584e7030500de0b783eb18d2330443a803704ea008c105406d86ce00bc036808909a2008c10089ad042901b60ad8007048a0c8c490806c80f7001c643815b046e331c5d586d90d9a0cf41bb828303da00241aa8201058221d464083eb226a041a039c07300f603fc08f80d5015501ee29a8a8123c2088a039c1550a6a2a6a01fc02500260cf4006815b000e155c05a8f031e260ffc191803f223e10041f383df00da0d9c1b489c703fa32a410080c880db133c4fa8354804b0cf40e7803d004a00fe20080f4807b00f40e98047057a06dc29f91c900ea11a4008828c807b01ac4b491e112e900960ad8013001a001c2ab80b51e063c4c1ff83230422447c012806b07ce0f341e383d1033200f47484025808e11a4146824f13a5004e01f807b00da009400981cf05ee0cf4003807300d6) (ReplayFast.packedGroup 5 0xad8009000600340028467001e07fc0088097079a000472780070026002c14182b3057e04c4280857301be1e7c35a86b70da61e2c85d87991c29002e002846703fe025c1e68e4f000e004c6e2802f00160aac14a812f010e04c2005c00508ce07fc04b83cd1c9e001c009802f0b22371419e8e1519ea0f9c70580152162002c8594015805e2c0421880931cf1001e0ff80050bae001c00a843501ca10bc0178daf0a0204c41498cf514a6383c1f381a71b2d0046002846d0a220252007c0090006001c1038069003e00140018009095e1184236800d0bbe1774009800f1c9e005c00880c701d5005e2418599026200c40974011800a177c72784db000e081c2368cf5121e00cc02d83990031003e00285df0bba004c2eb8007086a0394217850102620a240078dbd04d2383a007c0df05120e8c5df84e30d6605fc77240098006001410080230012038c2ee88828013008c00285d7089a0634101820100060034122800f002e006c004805f0bba00d41e68d4b1da208c47004009800a175c2268201000e13b41bd8113000a175c15b84ed04060804006833d07ce07940e4801100120d541e3846d1a52085c74e401b801a00142eb818d089a003c00b82450046080c100850f000e00bc0a783cd08da118402a84ed056e032c21883e703920dec27e8451078625b44b089f51fe6025200bc2b90035003e00680050bae113456f824700460634101820100060364191821d001e00741408017087e00142eb818d0402008c06c8281089a001c2768a4503261e3400880ae8007003400285d700420804226802300060b7485f832301b1000e1f58021004600340038003059a062c21f40038042000c0118203040200341268029004a009c5a9805113dd009e324833d099a05f47ca90bd004d00a632886490cae080c100800d067a00142eb8007135a01dc0b780a3211600242664021801a0ba41f580bd01520894010808d079a3d02010c007040e0fac05e8111000a1184233846d048a003405285d7000e025429a80210802030c2ce898e804302940be801100920762006c005004200a40ff809d07d60014010802903fe027401d90a300b60efc487817510f208bc152802b0a220032015c00508da0252014c02102b200841f5806108fd00860028201004600842cb85dd053100860028201040600a41228023015a00842eb818d182e039c01e85b922220fac77940298086089a013c0050bae2a8c0044025804600142eb844d031a080c100802f01b202b488e801b000605f40088377038618cc151819b04c60aac88a401b848e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25261 : (runProg 6 (evenMask 217) (s25261,get4 s25261 0) p25261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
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
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h82 h84 h86 h88 h96 h102 h104 h106 h110 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25261 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4168,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z5536 u96 96),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6592,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u63 Z3139 63),(R Z7256 u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4682,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1287,(R Z5752 u96 96),Z1287,Z1287⟩,⟨(R Z2345 u110 110),(R (R Z6762 u82 82) u118 118),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3296 127),(R Z7632 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4899,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1401,Z6062,Z1401,Z1401⟩,⟨(R u113 Z2624 113),Z6923,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3579⟩,⟨⟨(R u15 Z728 15),(R Z5046 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6231 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2952 113),Z7095,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4358,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1081 22),Z5581,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u106 Z2110 106),(R (R Z6694 u110 110) u118 118),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3197,(R Z7351 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R Z294 u86 86),Z4726,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1303,Z5857,Z1303,Z1303⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6817,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3373,(R Z7665 u118 118),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z551 79),(R Z4952 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1471,(R Z6094 u118 118),Z1471,Z1471⟩,⟨(R u49 Z2707 49),(R Z6969 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3635⟩,⟨⟨(R u79 Z750 79),Z5111,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1712,Z6406,Z1712,Z1712⟩,⟨(R u106 Z2994 106),Z7128,(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4466,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1154 u24 24),Z5643,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2189,Z6718,Z2189,Z2189⟩,⟨(R u63 Z3244 63),Z7441,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4754,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1327,Z5960,Z1327,Z1327⟩,⟨(R u113 Z2529 113),(R Z6846 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3458,(R Z7732 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z646 79),(R Z4978 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u22 Z1502 22),Z6136,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u63 Z2815 63),Z6991,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3703⟩,⟨⟨(R u79 Z786 79),Z5179,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1821 36),(R Z6486 u118 118),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u63 Z3037 63),(R Z7191 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4542 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1241,Z5703,Z1241,Z1241⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6737,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u127 Z3263 127),(R Z7576 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4837,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1366,(R Z6016 u110 110),Z1366,Z1366⟩,⟨(R u49 Z2547 49),(R Z6899 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3531,(R Z7817 u118 118),Z3531,Z3531⟩⟩,⟨⟨Z695,(R (R Z5006 u76 76) u96 96),Z695,Z695⟩,⟨(R u22 Z1518 22),(R Z6196 u82 82),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7036 u118 118),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3763⟩,⟨⟨(R Z940 u20 20),Z5486,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1905 102),(R Z6556 u110 110),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z3093,(R Z7232 u82 82),Z3093,Z3093⟩,(R Z4092 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4176,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R Z5540 u96 96),Z1023,Z1023⟩,⟨(R u104 Z2065 104),(R Z6615 u110 110),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z3153 127),(R Z7264 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4694,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1291,Z5826,Z1291,Z1291⟩,⟨Z2358,Z6778,Z2358,Z2358⟩,⟨Z3320,(R Z7639 u110 110),Z3320,Z3320⟩⟩,⟨⟨(R Z485 u42 42),(R Z4906 u76 76),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1410,Z6068,Z1410,Z1410⟩,⟨(R u113 Z2635 113),Z6935,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3593⟩,⟨⟨(R u15 Z735 15),(R Z5050 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1628 u24 24),Z6284,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2958 113),Z7104,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4374,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1085 22),Z5585,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u106 Z2116 106),(R Z6699 u110 110),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3210,Z7420,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z314 15),(R Z4736 u76 76),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1307,Z5863,Z1307,Z1307⟩,⟨(R u104 Z2500 104),(R Z6825 u110 110),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3380,Z7688,Z3380,Z3380⟩⟩,⟨⟨(R Z562 u76 76),(R Z4960 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1481,(R Z6102 u82 82),Z1481,Z1481⟩,⟨(R u113 Z2743 113),Z6973,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3644⟩,⟨⟨(R u79 Z757 79),(R Z5116 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1765,Z6416,Z1765,Z1765⟩,⟨(R u106 Z3003 106),Z7142,(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3886⟩⟩,⟨⟨⟨Z88,Z4500,Z88,Z88⟩,⟨(R u88 Z1161 88),Z5650,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2229,Z6722,Z2229,Z2229⟩,⟨(R u127 Z3250 127),Z7450,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4809,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1336 u82 82),Z5971,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u113 Z2533 113),Z6855,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3465,(R Z7763 u110 110),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z657 79),(R Z4985 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1506,Z6160,Z1506,Z1506⟩,⟨(R u127 Z2834 127),(R Z6999 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3737⟩,⟨⟨Z811,Z5187,Z811,Z811⟩,⟨(R u36 Z1828 36),Z6495,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z3051 127),(R Z7199 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4038⟩⟩,⟨⟨⟨Z141,(R Z4550 u96 96),Z141,Z141⟩,⟨Z1259,(R Z5727 u96 96),Z1259,Z1259⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z6746 u118 118),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u63 Z3267 63),Z7587,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4848,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1382,(R Z6022 u118 118),Z1382,Z1382⟩,⟨(R u49 Z2551 49),(R Z6906 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3542,(R Z7850 u110 110),Z3542,Z3542⟩⟩,⟨⟨Z708,(R (R Z5010 u76 76) u96 96),Z708,Z708⟩,⟨Z1533,(R Z6204 u82 82),Z1533,Z1533⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7042 u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3769⟩,⟨⟨(R u84 Z950 84),Z5505,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6562 u118 118),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z3110,(R Z7237 u82 82),Z3110,Z3110⟩,(R Z4106 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4314,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1064,Z5564,Z1064,Z1064⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6627,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u127 Z3164 127),(R (R Z7287 u82 82) u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z247,Z4706,Z247,Z247⟩,⟨Z1295,Z5830,Z1295,Z1295⟩,⟨(R (R Z2374 u38 38) u42 42),Z6784,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3325,Z7643,Z3325,Z3325⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4910 u76 76) u96 96),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1424,Z6079,Z1424,Z1424⟩,⟨(R u36 Z2664 36),Z6943,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3614⟩,⟨⟨(R u79 Z742 79),(R Z5054 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6310,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2980,Z7108,Z2980,Z2980⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4408,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 Z1095 22),(R Z5600 u96 96),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u106 Z2171 106),Z6706,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3226 u110 110),(R Z7430 u110 110),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4740 u76 76) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1314,Z5870,Z1314,Z1314⟩,⟨(R u49 Z2514 49),Z6830,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3399,(R Z7701 u110 110),Z3399,Z3399⟩⟩,⟨⟨(R u44 Z584 44),(R Z4966 u76 76),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1493,Z6118,Z1493,Z1493⟩,⟨(R u22 Z2762 22),Z6979,(R u22 Z2762 22),(R u22 Z2762 22)⟩,Z3666⟩,⟨⟨(R u15 Z761 15),Z5134,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1809,(R Z6442 u118 118),Z1809,Z1809⟩,⟨(R u106 Z3007 106),(R (R Z7168 u110 110) u118 118),(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z3978⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4510,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1181,(R Z5661 u96 96),Z1181,Z1181⟩,⟨(R Z2236 u108 108),Z6728,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3254 127),Z7465,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4818,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1341,Z5990,Z1341,Z1341⟩,⟨(R u113 Z2537 113),(R Z6881 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3491,(R Z7768 u118 118),Z3491,Z3491⟩⟩,⟨⟨Z669,(R Z4989 u76 76),Z669,Z669⟩,⟨Z1510,(R Z6170 u82 82),Z1510,Z1510⟩,⟨(R u127 Z2847 127),(R Z7007 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3745⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5192,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6530,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u127 Z3062 127),(R Z7216 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4634,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1265,(R Z5739 u96 96),Z1265,Z1265⟩,⟨Z2295,(R Z6751 u82 82),Z2295,Z2295⟩,⟨(R u63 Z3271 63),Z7602,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4878,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1390,Z6031,Z1390,Z1390⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6911 u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3561⟩,⟨⟨Z718,(R Z5032 u76 76),Z718,Z718⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z6219 u82 82) u110 110),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2920 49),(R Z7050 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3794⟩,⟨⟨Z961,Z5517,Z961,Z961⟩,⟨(R Z1999 u40 40),Z6571,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z3120 u108 108),(R Z7242 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R Z4116 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4338,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1071 u86 86),Z5576,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2104 u42 42),(R Z6666 u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3177,(R (R Z7292 u82 82) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u102 Z277 102),Z4716,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1299,Z5835,Z1299,Z1299⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6808,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3352,Z7651,Z3352,Z3352⟩⟩,⟨⟨Z512,(R Z4917 u76 76),Z512,Z512⟩,⟨Z1447,Z6089,Z1447,Z1447⟩,⟨(R u84 Z2691 84),Z6960,(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3618⟩,⟨⟨(R u79 Z746 79),Z5103,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6340,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2989 u42 42),Z7118,(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4438,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1141,(R Z5606 u96 96),Z1141,Z1141⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z6713,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u63 Z3232 63),Z7434,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z353,(R Z4747 u76 76),Z353,Z353⟩,⟨Z1320,Z5954,Z1320,Z1320⟩,⟨(R u113 Z2525 113),Z6838,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3420,(R Z7727 u110 110),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z622 15),(R Z4974 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1497,Z6130,Z1497,Z1497⟩,⟨(R Z2774 u38 38),Z6983,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3686⟩,⟨⟨(R u15 Z765 15),(R Z5146 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1814 u100 100),Z6455,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z3013,(R Z7176 u82 82),Z3013,Z3013⟩,(R Z4006 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4532 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z5686,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2241,Z6732,Z2241,Z2241⟩,⟨(R u127 Z3258 127),(R Z7488 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4825,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1356,Z5995,Z1356,Z1356⟩,⟨(R u49 Z2543 49),Z6886,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3498,(R Z7794 u118 118),Z3498,Z3498⟩⟩,⟨⟨Z690,(R Z4999 u76 76),Z690,Z690⟩,⟨(R u22 Z1514 22),(R Z6186 u82 82),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2855,(R Z7031 u110 110),Z2855,Z2855⟩,Z3758⟩,⟨⟨Z917,Z5441,Z917,Z917⟩,⟨(R Z1894 u38 38),Z6546,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u44 Z3085 44),(R Z7227 u82 82),(R u44 Z3085 44),(R u44 Z3085 44)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4646,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1282,(R Z5748 u96 96),Z1282,Z1282⟩,⟨Z2319,(R Z6755 u82 82),Z2319,Z2319⟩,⟨(R u127 Z3291 127),(R Z7627 u110 110),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z455,Z4890,Z455,Z455⟩,⟨Z1395,Z6042,Z1395,Z1395⟩,⟨(R u49 Z2610 49),(R Z6916 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3572⟩,⟨⟨(R Z722 u110 110),(R Z5042 u76 76),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6224 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2940 113),Z7070,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3823⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R Z5521 u96 96),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z2006 104),(R Z6586 u110 110),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3124,(R Z7247 u82 82),Z3124,Z3124⟩,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4170,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5537 u96 96),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6595 u118 118),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u63 Z3140 63),(R (R Z7261 u82 82) u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4686,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1288,Z5823,Z1288,Z1288⟩,⟨Z2347,(R Z6763 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3298 127),Z7633,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4900,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1404,Z6063,Z1404,Z1404⟩,⟨(R u113 Z2632 113),Z6929,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3582⟩,⟨⟨(R u15 Z730 15),(R Z5047 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6234,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2953 113),Z7096,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4362,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1082 22),Z5582,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u106 Z2112 106),(R (R Z6695 u110 110) u118 118),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3199,Z7374,Z3199,Z3199⟩⟩,⟨⟨Z300,Z4730,Z300,Z300⟩,⟨Z1304,Z5858,Z1304,Z1304⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6818,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3375,(R (R Z7683 u110 110) u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z555 79),(R Z4953 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1478,(R Z6095 u118 118),Z1478,Z1478⟩,⟨(R u49 Z2719 49),Z6970,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3637⟩,⟨⟨(R u79 Z751 79),Z5112,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6410,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2995,Z7134,Z2995,Z2995⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4470 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1156 88),Z5647,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u44 Z2191 44),Z6719,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3247 63),(R Z7442 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4757 u96 96),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1330,(R Z5962 u82 82),Z1330,Z1330⟩,⟨(R u113 Z2530 113),(R Z6852 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,(R Z7737 u110 110),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z647 79),(R Z4979 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1503,Z6139,Z1503,Z1503⟩,⟨(R u63 Z2821 63),Z6992,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3704⟩,⟨⟨(R u79 Z788 79),Z5181,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u36 Z1822 36),(R Z6487 u118 118),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z3045 127),(R Z7192 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4033⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4544 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1242,Z5704,Z1242,Z1242⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6738,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3264,Z7577,Z3264,Z3264⟩⟩,⟨⟨(R u1 Z423 1),(R Z4838 u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1370,Z6018,Z1370,Z1370⟩,⟨(R u49 Z2548 49),Z6900,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3536,(R (R Z7838 u110 110) u118 118),Z3536,Z3536⟩⟩,⟨⟨Z702,(R (R Z5007 u76 76) u96 96),Z702,Z702⟩,⟨Z1519,(R Z6199 u82 82),Z1519,Z1519⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7038 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3764⟩,⟨⟨(R Z941 u20 20),Z5499,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1906 102),Z6558,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z3099,(R (R Z7234 u82 82) u110 110),Z3099,Z3099⟩,(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4178,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1025 22),(R Z5541 u96 96),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u104 Z2066 104),Z6620,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3154 127),(R Z7269 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4696,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1292,Z5827,Z1292,Z1292⟩,⟨Z2364,Z6781,Z2364,Z2364⟩,⟨Z3321,Z7640,Z3321,Z3321⟩⟩,⟨⟨(R u106 Z492 106),(R Z4907 u76 76),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1413,Z6070,Z1413,Z1413⟩,⟨(R u113 Z2636 113),Z6936,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3594⟩,⟨⟨(R u15 Z737 15),(R Z5051 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1629,(R Z6286 u118 118),Z1629,Z1629⟩,⟨Z2961,(R Z7105 u118 118),Z2961,Z2961⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4378 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1086 22),Z5586,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2121,(R Z6702 u118 118),Z2121,Z2121⟩,⟨Z3216,Z7422,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z320 15),(R Z4737 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1308,Z5864,Z1308,Z1308⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6827 u118 118),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3392,Z7694,Z3392,Z3392⟩⟩,⟨⟨Z579,(R Z4962 u76 76),Z579,Z579⟩,⟨Z1482,(R Z6103 u82 82),Z1482,Z1482⟩,⟨(R u113 Z2744 113),Z6974,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3661⟩,⟨⟨Z758,Z5125,Z758,Z758⟩,⟨(R u36 Z1770 36),(R Z6434 u110 110),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z3004,(R Z7143 u118 118),Z3004,Z3004⟩,Z3903⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4502,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1162 88),Z5652,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2230,Z6723,Z2230,Z2230⟩,⟨(R u127 Z3251 127),(R Z7451 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z390,Z4812,Z390,Z390⟩,⟨(R Z1338 u82 82),Z5983,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u113 Z2534 113),(R Z6861 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3467,(R (R Z7764 u110 110) u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z658 79),(R Z4986 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1507,(R Z6162 u118 118),Z1507,Z1507⟩,⟨(R u127 Z2837 127),Z7000,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3739⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5188,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z6522,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u127 Z3056 127),(R (R Z7200 u82 82) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4042⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4626,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1260,(R Z5728 u96 96),Z1260,Z1260⟩,⟨(R u44 Z2261 44),Z6747,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3268 63),Z7588,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4855 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1383,(R Z6023 u118 118),Z1383,Z1383⟩,⟨(R u113 Z2569 113),(R Z6907 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3543,(R (R Z7851 u110 110) u118 118),Z3543,Z3543⟩⟩,⟨⟨Z709,(R (R Z5011 u76 76) u96 96),Z709,Z709⟩,⟨Z1536,(R Z6210 u82 82),Z1536,Z1536⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7043 u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3771⟩,⟨⟨(R u84 Z951 84),Z5509,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6563 u118 118),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3112,(R Z7238 u82 82),Z3112,Z3112⟩,(R Z4108 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4318,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1065,Z5565,Z1065,Z1065⟩,⟨(R u104 Z2076 104),(R Z6659 u110 110),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z3165 127),(R (R (R Z7288 u82 82) u110 110) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u22 Z250 22),Z4708,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1296,Z5832,Z1296,Z1296⟩,⟨Z2401,Z6790,Z2401,Z2401⟩,⟨Z3326,Z7646,Z3326,Z3326⟩⟩,⟨⟨(R u106 Z504 106),(R Z4913 u76 76),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u84 Z1429 84),(R Z6086 u110 110),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2669 u20 20),(R Z6944 u118 118),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3615⟩,⟨⟨(R u79 Z743 79),(R Z5055 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6311,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2986 u42 42),Z7115,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4418,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1096 22),(R Z5603 u96 96),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u106 Z2172 106),Z6708,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R Z3227 u110 110) u118 118),Z7431,(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4743 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1315,Z5871,Z1315,Z1315⟩,⟨(R u49 Z2515 49),(R Z6835 u110 110),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3412,Z7702,Z3412,Z3412⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4968 u76 76) u96 96),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1494,Z6120,Z1494,Z1494⟩,⟨(R u22 Z2766 22),(R Z6980 u118 118),(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3668⟩,⟨⟨(R u15 Z762 15),Z5136,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1811,Z6446,Z1811,Z1811⟩,⟨(R u106 Z3008 106),(R Z7170 u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3990⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4522 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5662 u96 96),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2237 u108 108),(R Z6729 u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3255 127),(R (R Z7484 u110 110) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u104 Z394 104),Z4822,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1343,Z5991,Z1343,Z1343⟩,⟨(R u113 Z2538 113),Z6882,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3493,(R Z7774 u118 118),Z3493,Z3493⟩⟩,⟨⟨Z671,(R Z4990 u76 76),Z671,Z671⟩,⟨(R u22 Z1511 22),(R Z6174 u82 82),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u127 Z2849 127),Z7008,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3746⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5427,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,Z6535,Z1871,Z1871⟩,⟨(R u127 Z3063 127),(R Z7217 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4068 u76 76)⟩⟩,⟨⟨⟨Z194,Z4636,Z194,Z194⟩,⟨Z1268,(R Z5741 u96 96),Z1268,Z1268⟩,⟨Z2300,(R Z6752 u82 82),Z2300,Z2300⟩,⟨(R u63 Z3272 63),(R Z7603 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4879,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1392,(R Z6034 u82 82),Z1392,Z1392⟩,⟨Z2594,(R (R Z6913 u82 82) u110 110),Z2594,Z2594⟩,Z3563⟩,⟨⟨(R Z719 u110 110),(R Z5033 u76 76),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1549 u96 96),(R (R Z6220 u82 82) u110 110),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2921 49),(R (R Z7051 u82 82) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3810⟩,⟨⟨Z969,Z5518,Z969,Z969⟩,⟨(R Z2001 u40 40),Z6572,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3121 u108 108),(R (R Z7244 u82 82) u110 110),(R Z3121 u108 108),(R Z3121 u108 108)⟩,(R Z4118 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4346,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1072 u86 86),Z5577,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2105 u42 42),(R Z6667 u118 118),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3194,Z7296,Z3194,Z3194⟩⟩,⟨⟨(R u102 Z282 102),Z4718,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1300,Z5837,Z1300,Z1300⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6809,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3353,Z7657,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z518 15),(R Z4918 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1452,Z6090,Z1452,Z1452⟩,⟨(R Z2694 u100 100),Z6961,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3619⟩,⟨⟨(R u79 Z747 79),(R Z5104 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6342 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2990 u42 42),Z7125,(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4454,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1142,(R Z5607 u96 96),Z1142,Z1142⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R Z6714 u82 82),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u63 Z3234 63),Z7435,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4748 u76 76),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1321,Z5955,Z1321,Z1321⟩,⟨(R u113 Z2526 113),Z6839,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3452,(R (R Z7728 u110 110) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z632 15),(R Z4975 u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1499,Z6131,Z1499,Z1499⟩,⟨Z2806,Z6986,Z2806,Z2806⟩,Z3688⟩,⟨⟨(R u15 Z766 15),(R Z5147 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1815 u100 100),Z6460,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z3018,(R Z7177 u82 82),Z3018,Z3018⟩,(R Z4008 u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4534 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1235,Z5698,Z1235,Z1235⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6733,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u127 Z3259 127),Z7567,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4827 u96 96),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1361,Z5999,Z1361,Z1361⟩,⟨(R u49 Z2544 49),Z6889,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3500,Z7795,Z3500,Z3500⟩⟩,⟨⟨Z691,(R Z5000 u76 76),Z691,Z691⟩,⟨(R u22 Z1515 22),(R Z6190 u82 82),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2859,(R (R Z7032 u110 110) u118 118),Z2859,Z2859⟩,Z3759⟩,⟨⟨Z934,(R Z5460 u96 96),Z934,Z934⟩,⟨(R Z1896 u38 38),Z6547,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z3086,(R Z7228 u82 82),Z3086,Z3086⟩,(R (R Z4078 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4676,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1283,(R Z5749 u96 96),Z1283,Z1283⟩,⟨(R Z2342 u110 110),(R Z6758 u82 82),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3292 127),(R (R Z7628 u110 110) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z459,Z4892,Z459,Z459⟩,⟨Z1397,Z6050,Z1397,Z1397⟩,⟨(R u113 Z2621 113),Z6920,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3574⟩,⟨⟨(R Z723 u110 110),(R Z5043 u76 76),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6226 u82 82) u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2943 113),(R Z7078 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3826⟩,⟨⟨(R u84 Z1004 84),Z5530,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z2009 104),(R Z6588 u110 110),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3127 63),(R Z7248 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4172,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1016 84),(R Z5538 u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6596 u118 118),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z3151 127),(R Z7262 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4688,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1289,Z5824,Z1289,Z1289⟩,⟨Z2351,(R Z6775 u110 110),Z2351,Z2351⟩,⟨(R Z3316 u96 96),Z7635,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R Z483 u42 42),Z4901,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1406,Z6066,Z1406,Z1406⟩,⟨(R u113 Z2633 113),(R Z6930 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3589⟩,⟨⟨(R u15 Z731 15),(R Z5048 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6255,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2955 113),Z7097,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4364,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1083 22),Z5583,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u106 Z2113 106),(R (R Z6696 u110 110) u118 118),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3200,(R Z7395 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z308 15),Z4732,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1305,Z5859,Z1305,Z1305⟩,⟨Z2454,Z6819,Z2454,Z2454⟩,⟨Z3376,(R Z7685 u118 118),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4955 u76 76) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1479,Z6098,Z1479,Z1479⟩,⟨(R u113 Z2738 113),Z6971,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3639⟩,⟨⟨(R u79 Z752 79),Z5113,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6411,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u106 Z2997 106),(R Z7135 u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4482,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1158 88),Z5648,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u44 Z2197 44),Z6720,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3248 127),Z7443,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u104 Z383 104),Z4764,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1333,(R Z5963 u82 82),Z1333,Z1333⟩,⟨(R u113 Z2531 113),Z6853,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3462,Z7738,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4980 u76 76) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1504,Z6158,Z1504,Z1504⟩,⟨(R u63 Z2824 63),(R Z6997 u110 110),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3732⟩,⟨⟨(R u79 Z793 79),Z5183,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6490,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u127 Z3049 127),(R Z7193 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4034⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4546 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1247,Z5707,Z1247,Z1247⟩,⟨(R u44 Z2252 44),Z6739,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3265 63),Z7585,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4845,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1371,Z6019,Z1371,Z1371⟩,⟨(R u49 Z2549 49),(R Z6902 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3538,(R Z7840 u118 118),Z3538,Z3538⟩⟩,⟨⟨Z703,(R (R Z5008 u76 76) u96 96),Z703,Z703⟩,⟨(R u22 Z1520 22),(R Z6200 u82 82),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7040 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3765⟩,⟨⟨(R u84 Z948 84),Z5503,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1923,Z6559,Z1923,Z1923⟩,⟨Z3101,(R Z7235 u82 82),Z3101,Z3101⟩,(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4186,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1027 22),Z5560,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z6622 u118 118),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u127 Z3162 127),(R (R Z7270 u82 82) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4698,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1293,Z5828,Z1293,Z1293⟩,⟨(R (R Z2369 u38 38) u42 42),Z6782,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3323,(R Z7641 u118 118),Z3323,Z3323⟩⟩,⟨⟨(R u106 Z495 106),(R Z4908 u76 76),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1420 u20 20),Z6071,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2645,Z6937,Z2645,Z2645⟩,Z3596⟩,⟨⟨(R u15 Z739 15),(R Z5052 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1630 u24 24),Z6298,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2965,Z7106,Z2965,Z2965⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4390,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1093 22),(R Z5587 u96 96),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2135,(R Z6703 u118 118),Z2135,Z2135⟩,⟨(R (R Z3224 u110 110) u118 118),Z7423,(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4738 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1310,Z5868,Z1310,Z1310⟩,⟨(R u49 Z2510 49),Z6828,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3395,(R Z7695 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u44 Z580 44),(R Z4964 u76 76),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1490,(R Z6104 u82 82),Z1490,Z1490⟩,⟨(R u113 Z2745 113),Z6976,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3663⟩,⟨⟨(R u15 Z759 15),Z5126,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1791,Z6438,Z1791,Z1791⟩,⟨(R u106 Z3005 106),Z7149,(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3943⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4506,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1165 88),(R Z5655 u96 96),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2231,Z6725,Z2231,Z2231⟩,⟨(R u127 Z3252 127),Z7458,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4813,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1339 u82 82),Z5984,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u113 Z2535 113),(R Z6878 u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3488,(R Z7766 u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z659 79),(R Z4987 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u22 Z1508 22),(R Z6163 u118 118),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u127 Z2840 127),(R Z7005 u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3741⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5189,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6524,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u127 Z3057 127),(R Z7201 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4046⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4628,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1262,(R Z5730 u96 96),Z1262,Z1262⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z6748 u82 82),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R u63 Z3269 63),Z7594,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4857 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1388,Z6027,Z1388,Z1388⟩,⟨(R u113 Z2570 113),(R Z6908 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3553,(R Z7852 u118 118),Z3553,Z3553⟩⟩,⟨⟨Z711,(R Z5030 u76 76),Z711,Z711⟩,⟨Z1545,(R Z6212 u82 82),Z1545,Z1545⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7044 u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3773⟩,⟨⟨(R u84 Z952 84),(R Z5510 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z6566,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R Z3118 u108 108),(R Z7239 u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩,(R Z4110 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4322,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1069,Z5573,Z1069,Z1069⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6662,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u127 Z3166 127),(R (R Z7290 u82 82) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u22 Z261 22),Z4710,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1297,Z5833,Z1297,Z1297⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6791 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3327,Z7649,Z3327,Z3327⟩⟩,⟨⟨(R u106 Z505 106),(R Z4915 u76 76),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u84 Z1435 84),(R Z6087 u110 110),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u84 Z2682 84),Z6945,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3616⟩,⟨⟨(R u79 Z744 79),(R Z5056 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6335 u110 110),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2987,(R Z7116 u118 118),Z2987,Z2987⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4426 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u22 Z1102 22) u24 24),(R Z5604 u96 96),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R u106 Z2182 106),(R Z6710 u118 118),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z3228 u110 110) u118 118),(R Z7432 u118 118),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4745 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1317,Z5872,Z1317,Z1317⟩,⟨(R u49 Z2518 49),Z6836,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3417,Z7709,Z3417,Z3417⟩⟩,⟨⟨Z618,(R Z4971 u76 76),Z618,Z618⟩,⟨Z1495,Z6122,Z1495,Z1495⟩,⟨(R u22 Z2768 22),Z6981,(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3670⟩,⟨⟨(R u15 Z763 15),Z5137,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1812 u100 100),Z6450,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u106 Z3010 106),Z7171,(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4524 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5681,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2238 u108 108),Z6730,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3256 127),(R Z7486 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4823,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1344,Z5992,Z1344,Z1344⟩,⟨(R u113 Z2540 113),(R Z6883 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3495,(R Z7791 u110 110),Z3495,Z3495⟩⟩,⟨⟨Z688,(R (R Z4991 u76 76) u96 96),Z688,Z688⟩,⟨Z1512,(R Z6182 u82 82),Z1512,Z1512⟩,⟨(R u127 Z2850 127),Z7013,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3749⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5429,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1892 u38 38),Z6536,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z3068,(R Z7224 u82 82),Z3068,Z3068⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4638,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1273,(R Z5743 u96 96),Z1273,Z1273⟩,⟨Z2304,(R Z6753 u82 82),Z2304,Z2304⟩,⟨(R u63 Z3273 63),Z7609,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4881,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1393,(R Z6035 u82 82),Z1393,Z1393⟩,⟨(R u49 Z2598 49),(R Z6914 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3564⟩,⟨⟨(R Z720 u110 110),(R Z5034 u76 76),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z6222 u82 82),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2930 49),(R Z7052 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3813⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),Z5519,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2002 u40 40),Z6579,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z3122 u108 108),(R Z7245 u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩,(R Z4120 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4350,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1074 u86 86),Z5578,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2107 u42 42),Z6670,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3195,Z7332,Z3195,Z3195⟩⟩,⟨⟨(R u102 Z288 102),Z4720,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1301,Z5853,Z1301,Z1301⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6815,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3355,(R Z7658 u118 118),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z531 15),(R Z4919 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1469,Z6091,Z1469,Z1469⟩,⟨Z2700,Z6962,Z2700,Z2700⟩,Z3620⟩,⟨⟨(R u79 Z748 79),Z5107,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6347,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2991 u42 42),(R Z7126 u118 118),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4456,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1150 u24 24),Z5628,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6715,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u63 Z3238 63),Z7436,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4749 u76 76),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1324,Z5956,Z1324,Z1324⟩,⟨(R u113 Z2527 113),(R Z6844 u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3455,(R Z7730 u118 118),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z634 15),(R Z4976 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1500,Z6134,Z1500,Z1500⟩,⟨(R u63 Z2808 63),Z6989,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3697⟩,⟨⟨(R u15 Z767 15),Z5166,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1817,Z6482,Z1817,Z1817⟩,⟨(R u63 Z3024 63),(R Z7185 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4538 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1236,Z5700,Z1236,Z1236⟩,⟨(R u44 Z2248 44),Z6735,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3260 127),Z7568,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z406,Z4834,Z406,Z406⟩,⟨Z1363,Z6000,Z1363,Z1363⟩,⟨(R u49 Z2545 49),Z6890,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3505,(R Z7796 u118 118),Z3505,Z3505⟩⟩,⟨⟨Z692,(R Z5001 u76 76),Z692,Z692⟩,⟨Z1516,(R Z6194 u82 82),Z1516,Z1516⟩,⟨Z2860,(R Z7034 u118 118),Z2860,Z2860⟩,Z3761⟩,⟨⟨Z935,(R Z5462 u96 96),Z935,Z935⟩,⟨Z1897,Z6548,Z1897,Z1897⟩,⟨(R u44 Z3087 44),(R Z7229 u82 82),(R u44 Z3087 44),(R u44 Z3087 44)⟩,(R (R Z4080 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4678,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1285,(R Z5750 u96 96),Z1285,Z1285⟩,⟨(R Z2343 u110 110),(R (R Z6760 u82 82) u110 110),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3293 127),(R Z7630 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z471,Z4894,Z471,Z471⟩,⟨Z1398,Z6054,Z1398,Z1398⟩,⟨(R u113 Z2622 113),Z6921,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3575⟩,⟨⟨(R u15 Z726 15),(R Z5044 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6227 u82 82) u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2946 113),Z7079,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3827⟩,⟨⟨(R u84 Z1006 84),Z5531,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 Z2010 104),Z6590,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3128 63),(R Z7254 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4146 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4174,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z5539 u96 96),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u104 Z2064 104),Z6607,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z3152 127),(R (R Z7263 u82 82) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4692,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1290,Z5825,Z1290,Z1290⟩,⟨Z2352,(R Z6777 u118 118),Z2352,Z2352⟩,⟨Z3317,Z7637,Z3317,Z3317⟩⟩,⟨⟨(R Z484 u42 42),Z4903,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1407,Z6067,Z1407,Z1407⟩,⟨(R u113 Z2634 113),Z6934,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3591⟩,⟨⟨(R u15 Z732 15),(R Z5049 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1627 u24 24),Z6256,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2956 113),Z7098,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4366,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1084 22),Z5584,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u106 Z2115 106),(R Z6698 u110 110),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3201,Z7412,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z309 15),(R Z4733 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1306,Z5860,Z1306,Z1306⟩,⟨(R Z2478 u40 40),Z6820,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3378,(R Z7687 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z557 79),(R Z4958 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1480,Z6099,Z1480,Z1480⟩,⟨(R u113 Z2739 113),Z6972,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3641⟩,⟨⟨(R u79 Z753 79),Z5114,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6412,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z3002,Z7136,Z3002,Z3002⟩,Z3883⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4498,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u88 Z1159 88),Z5649,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u44 Z2198 44),Z6721,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3249 127),Z7444,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4767,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1335 u82 82),(R Z5964 u82 82),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u113 Z2532 113),(R Z6854 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3464,(R Z7739 u118 118),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z656 79),(R Z4983 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u22 Z1505 22),Z6159,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u63 Z2826 63),Z6998,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3735⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5185,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6494,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u127 Z3050 127),(R (R Z7198 u82 82) u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4035⟩⟩,⟨⟨⟨Z139,(R Z4548 u96 96),Z139,Z139⟩,⟨Z1256,(R Z5726 u96 96),Z1256,Z1256⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z6744 u110 110),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u63 Z3266 63),(R Z7586 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4847,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1376,Z6020,Z1376,Z1376⟩,⟨(R u49 Z2550 49),(R Z6905 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3540,(R (R Z7849 u110 110) u118 118),Z3540,Z3540⟩⟩,⟨⟨Z705,(R (R Z5009 u76 76) u96 96),Z705,Z705⟩,⟨Z1532,(R Z6203 u82 82),Z1532,Z1532⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7041 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3767⟩,⟨⟨(R u84 Z949 84),Z5504,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6560,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z3108,(R (R Z7236 u82 82) u118 118),Z3108,Z3108⟩,(R Z4104 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4188,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1063,Z5562,Z1063,Z1063⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z6623 u118 118),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u127 Z3163 127),(R Z7280 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z244,Z4704,Z244,Z244⟩,⟨Z1294,Z5829,Z1294,Z1294⟩,⟨(R (R Z2370 u38 38) u42 42),Z6783,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3324,Z7642,Z3324,Z3324⟩⟩,⟨⟨Z502,(R Z4909 u76 76),Z502,Z502⟩,⟨(R u84 Z1422 84),Z6078,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2647,(R Z6942 u110 110),Z2647,Z2647⟩,Z3613⟩,⟨⟨(R u15 Z741 15),(R Z5053 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1631 u24 24),Z6302,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2978,Z7107,Z2978,Z2978⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4400,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1094 22),Z5596,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u106 Z2170 106),(R Z6704 u118 118),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3225 u118 118),Z7424,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4739 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1311,Z5869,Z1311,Z1311⟩,⟨(R u49 Z2511 49),Z6829,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3397,Z7699,Z3397,Z3397⟩⟩,⟨⟨(R u44 Z581 44),(R Z4965 u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1491,Z6110,Z1491,Z1491⟩,⟨(R Z2750 u118 118),(R Z6978 u110 110),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3665⟩,⟨⟨(R u15 Z760 15),(R Z5127 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1808,Z6440,Z1808,Z1808⟩,⟨Z3006,(R Z7167 u110 110),Z3006,Z3006⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4508,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1168,(R Z5659 u96 96),Z1168,Z1168⟩,⟨Z2235,(R Z6727 u110 110),Z2235,Z2235⟩,⟨(R u127 Z3253 127),(R Z7459 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4815 u96 96),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1340 u82 82),Z5986,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u113 Z2536 113),(R (R Z6879 u110 110) u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3489,Z7767,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z660 79),(R Z4988 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u22 Z1509 22),Z6166,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u127 Z2846 127),Z7006,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3742⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5190,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1834 36),(R Z6526 u118 118),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z3061 127),(R Z7215 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4630,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1264,(R Z5731 u96 96),Z1264,Z1264⟩,⟨(R u44 (R Z2265 u42 42) 44),(R Z6749 u82 82),(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,⟨(R u63 Z3270 63),Z7596,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4858 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1389,Z6030,Z1389,Z1389⟩,⟨(R u113 Z2575 113),(R Z6909 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3560⟩,⟨⟨Z714,(R Z5031 u76 76),Z714,Z714⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z6218 u82 82) u110 110),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨Z2912,(R (R Z7049 u82 82) u110 110),Z2912,Z2912⟩,Z3774⟩,⟨⟨(R u84 Z953 84),Z5515,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1977,Z6567,Z1977,Z1977⟩,⟨Z3119,(R Z7240 u82 82),Z3119,Z3119⟩,(R Z4114 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4326 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1070 u86 86),Z5574,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2083,Z6664,Z2083,Z2083⟩,⟨Z3175,(R Z7291 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R Z269 u38 38),Z4714,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1298,Z5834,Z1298,Z1298⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6806,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3328,(R Z7650 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R Z506 u76 76),(R Z4916 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z6088 u110 110),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u84 Z2688 84),Z6959,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3617⟩,⟨⟨(R u79 Z745 79),Z5102,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6338,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2988 u42 42),Z7117,(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4428 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1129,(R Z5605 u96 96),Z1129,Z1129⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z6711 u118 118),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R (R Z3229 u110 110) u118 118),Z7433,(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨Z349,(R Z4746 u76 76),Z349,Z349⟩,⟨Z1318,Z5942,Z1318,Z1318⟩,⟨(R u49 Z2524 49),(R Z6837 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3418,Z7720,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z621 15),(R Z4973 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1496,Z6126,Z1496,Z1496⟩,⟨(R u22 Z2771 22),Z6982,(R u22 Z2771 22),(R u22 Z2771 22)⟩,Z3680⟩,⟨⟨(R u15 Z764 15),(R Z5144 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1813 u100 100),Z6454,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u106 Z3011 106),(R Z7172 u118 118),(R u106 Z3011 106),(R u106 Z3011 106)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4530 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5683,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2240 u108 108),(R Z6731 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3257 127),Z7487,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u104 Z397 104),Z4824,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1355,Z5994,Z1355,Z1355⟩,⟨(R u49 Z2542 49),(R Z6884 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3496,(R (R Z7792 u110 110) u118 118),Z3496,Z3496⟩⟩,⟨⟨Z689,(R Z4998 u76 76),Z689,Z689⟩,⟨Z1513,(R Z6184 u82 82),Z1513,Z1513⟩,⟨(R u127 Z2852 127),Z7024,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3756⟩,⟨⟨(R Z888 u20 20),(R Z5432 u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1893 u38 38),Z6539,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3071,(R Z7226 u82 82),Z3071,Z3071⟩,(R Z4074 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4644,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1274,(R Z5747 u96 96),Z1274,Z1274⟩,⟨Z2318,(R Z6754 u82 82),Z2318,Z2318⟩,⟨(R u63 Z3274 63),(R Z7610 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4882,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1394,Z6038,Z1394,Z1394⟩,⟨(R u49 Z2607 49),(R (R Z6915 u82 82) u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3566⟩,⟨⟨(R Z721 u110 110),(R Z5035 u76 76),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z6223 u82 82),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2932 49),Z7057,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3817⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),Z5520,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z2004 104),Z6580,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z3123 u108 108),(R (R Z7246 u82 82) u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4354,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1075,Z5580,Z1075,Z1075⟩,⟨(R Z2108 u42 42),(R Z6692 u110 110),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3196,Z7350,Z3196,Z3196⟩⟩,⟨⟨(R u102 Z291 102),Z4722,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1302,Z5855,Z1302,Z1302⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6816 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3357,Z7664,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z550 79),(R Z4920 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1470,Z6092,Z1470,Z1470⟩,⟨(R u49 Z2706 49),Z6968,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3632⟩,⟨⟨(R u79 Z749 79),Z5109,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6402,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2992,Z7127,Z2992,Z2992⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4464,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1153 u24 24),Z5630,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z6716,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u63 Z3239 63),(R Z7440 u110 110),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4750 u76 76),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1326,Z5959,Z1326,Z1326⟩,⟨(R u113 Z2528 113),Z6845,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3456,Z7731,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z645 79),(R Z4977 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1501,Z6135,Z1501,Z1501⟩,⟨(R u63 Z2814 63),(R Z6990 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3701⟩,⟨⟨(R u15 Z768 15),Z5168,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6484,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u63 Z3025 63),(R Z7190 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4026⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4540 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1239,Z5702,Z1239,Z1239⟩,⟨(R u44 Z2249 44),Z6736,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3261 127),Z7575,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4836,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1364,Z6008,Z1364,Z1364⟩,⟨(R u49 Z2546 49),Z6898,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3506,(R Z7815 u118 118),Z3506,Z3506⟩⟩,⟨⟨Z694,(R (R Z5004 u76 76) u96 96),Z694,Z694⟩,⟨(R u22 Z1517 22),(R Z6195 u82 82),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R Z2881 u24 24),Z7035,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3762⟩,⟨⟨(R Z938 u20 20),Z5484,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1899 102),(R Z6555 u110 110),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u44 Z3091 44),(R Z7230 u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩,(R Z4090 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4680,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1286,(R Z5751 u96 96),Z1286,Z1286⟩,⟨(R Z2344 u110 110),(R Z6761 u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3295 127),Z7631,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z480,Z4898,Z480,Z480⟩,⟨Z1400,Z6058,Z1400,Z1400⟩,⟨(R u113 Z2623 113),Z6922,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3578⟩,⟨⟨(R u15 Z727 15),(R Z5045 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6230 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2947 113),(R Z7080 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3829⟩,⟨⟨(R u88 (R u84 Z1013 84) 88),(R Z5534 u96 96),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2029,Z6591,Z2029,Z2029⟩,⟨(R u63 Z3137 63),(R (R Z7255 u82 82) u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩,Z4158⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25261 ok25261)
