import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s24274 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 8191210140627507527822) (lf 972882532268441612) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12322920488879339945998) (lf 8560117993903508357140) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 139104933028083)) (node (node (lf 2885804043) (lf 9150593950447406153752) (lf 2885804043) (lf 2885804043)) (node (lf 59926403964941) (lf 1044940128856637490) (lf 59926403964941) (lf 59926403964941)) (node (lf 67626072694859) (lf 7969822200036403380274) (lf 67626072694859) (lf 67626072694859)) (lf 16846250203)) (node (node (lf 3422724115) (lf 105564793733166) (lf 3422724115) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 1099005865245966440) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7852630117) (lf 3162371)) (node (node (lf 119307280490633) (lf 8265105228598277226574) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564859) (lf 9003056017858387312648) (lf 1564859) (lf 1564859)) (lf 13429734148749317144620) (lf 3473729))) (node (node (node (lf 4630585349) (lf 94567664025616) (lf 4630585349) (lf 4630585349)) (node (lf 12953329817) (lf 972882532805312532) (lf 12953329817) (lf 12953329817)) (node (lf 1522279352254513235) (lf 7453250308979743342630) (lf 1522279352254513235) (lf 1522279352254513235)) (lf 16577880279)) (node (node (lf 9887580933094851559428) (lf 131951865233436) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11745419407) (lf 1004411581708681284) (lf 11745419407) (lf 11745419407)) (node (lf 68725718605853) (lf 8560280143281303289912) (lf 68725718605853) (lf 68725718605853)) (lf 141304224719085)) (node (node (lf 10182728842672787832836) (lf 138550679928886) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12953526455) (lf 7305577260705321746440) (lf 12953526455) (lf 12953526455)) (lf 7047274567) (lf 3326221)) (node (node (lf 10537361555) (lf 9298240000213807661152) (lf 10537361555) (lf 10537361555)) (node (lf 178127595151364) (lf 7969741114352389636108) (lf 178127595151364) (lf 178127595151364)) (lf 16175194319) (lf 3359055))) (node (node (node (lf 4764803079) (lf 138548129792016) (lf 4764803079) (lf 4764803079)) (node (lf 126456052433063) (lf 1004411579695415334) (lf 126456052433063) (lf 126456052433063)) (node (lf 119311441748167) (lf 8560262118987189125158) (lf 119311441748167) (lf 119311441748167)) (lf 136905775554777)) (node (node (lf 5301739535) (lf 7895990184446622285868) (lf 5301739535) (lf 5301739535)) (node (lf 131954281660560) (lf 1004423676470984774) (lf 131954281660560) (lf 131954281660560)) (lf 1827035) (lf 2105567)) (node (node (lf 5838921751) (lf 119859653066816) (lf 5838921751) (lf 5838921751)) (node (lf 12550824091) (lf 7231889363602151653384) (lf 12550824091) (lf 12550824091)) (lf 8121098345) (lf 3359007)) (node (node (lf 86322065875085) (lf 1004400582565707784) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663051) (lf 7748461250260765179916) (lf 1663051) (lf 1663051)) (lf 16175194345) (lf 3440993))) (node (node (node (lf 1122313) (lf 105563317338136) (lf 1122313) (lf 1122313)) (node (lf 32438747504683) (lf 1004410480452206634) (lf 32438747504683) (lf 32438747504683)) (node (lf 66526963769369) (lf 7453367404769078444074) (lf 66526963769369) (lf 66526963769369)) (lf 9445854497302812360888)) (node (node (lf 1224996691971784716) (lf 119858310889516) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1466517) (lf 1044957723190165586) (lf 1466517) (lf 1466517)) (lf 876647) (lf 8658034801)) (node (node (lf 48932092846101) (lf 1966192) (lf 48932092846101) (lf 48932092846101)) (node (lf 1581213) (lf 8707691939896383438856) (lf 1581213) (lf 1581213)) (lf 7181262891) (lf 3408175)) (node (node (lf 516119) (lf 1098983321566609416) (lf 516119) (lf 516119)) (node (lf 14832722117) (lf 8707908114877520871436) (lf 14832722117) (lf 14832722117)) (lf 16577896691) (lf 3482023)))) (node (node (node (node (lf 155659) (lf 3441023) (lf 155659) (lf 155659)) (node (lf 6509830173) (lf 1044957718492545036) (lf 6509830173) (lf 6509830173)) (node (lf 16040714383) (lf 9002893894868871446548) (lf 16040714383) (lf 16040714383)) (lf 16712114405)) (node (node (lf 10403029131) (lf 95667980976156) (lf 10403029131) (lf 10403029131)) (node (lf 15906218155) (lf 882810542673657912) (lf 15906218155) (lf 15906218155)) (node (lf 121510733439131) (lf 8117450199120411656248) (lf 121510733439131) (lf 121510733439131)) (lf 2072701)) (node (node (lf 10403094675) (lf 123156980039726) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 6124949611188743929864) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 958565) (lf 3260675)) (node (node (lf 119309428072601) (lf 136353804124246) (lf 119309428072601) (lf 119309428072601)) (node (lf 1441187619047669792) (lf 6789068428839538032652) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 139104396091621) (lf 3178821))) (node (node (node (lf 172037) (lf 105562780467216) (lf 172037) (lf 172037)) (node (lf 8265006124671490523280) (lf 1044957719029415956) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 133605361377491) (lf 7231952430489609371686) (lf 133605361377491) (lf 133605361377491)) (lf 16577650871)) (node (node (lf 95117487743115) (lf 7896134290838605381660) (lf 95117487743115) (lf 95117487743115)) (node (lf 12953444525) (lf 1004418178778546244) (lf 12953444525) (lf 12953444525)) (node (lf 16980353243) (lf 9003074058645175894072) (lf 16980353243) (lf 16980353243)) (lf 17249050845)) (node (node (lf 1243008891927830532) (lf 136351925076026) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 136902151184567) (lf 8559955857719852957704) (lf 136902151184567) (lf 136902151184567)) (lf 16577798375) (lf 3490065)) (node (node (lf 12550627475) (lf 122608700391487) (lf 12550627475) (lf 12550627475)) (node (lf 56630687948871) (lf 6789167508031340363788) (lf 56630687948871) (lf 56630687948871)) (lf 16040911055) (lf 3277139))) (node (node (node (lf 4765048839) (lf 8264843990133075312664) (lf 4765048839) (lf 4765048839)) (node (lf 466983) (lf 1004418176765280294) (lf 466983) (lf 466983)) (node (lf 119311441649815) (lf 9003056034351061729318) (lf 119311441649815) (lf 119311441649815)) (lf 136905775325369)) (node (node (lf 5301985295) (lf 100067101294636) (lf 5301985295) (lf 5301985295)) (node (lf 63225878470707) (lf 1099000917913403462) (lf 63225878470707) (lf 63225878470707)) (lf 12987084341976450695256) (lf 2056383)) (node (node (lf 14429659287) (lf 138551351017536) (lf 14429659287) (lf 14429659287)) (node (lf 16845856923) (lf 8707628889501600137224) (lf 16845856923) (lf 16845856923)) (lf 1117024664621465828) (lf 3178789)) (node (node (lf 88521223348365) (lf 882810539452432392) (lf 88521223348365) (lf 88521223348365)) (node (lf 1486246157188947978) (lf 8707691942095406694412) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 16175177961) (lf 3539297))) (node (node (node (lf 84122371432583) (lf 117657945423896) (lf 84122371432583) (lf 84122371432583)) (node (lf 10994736881380318609451) (lf 1004421475568648234) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 136903762043033) (lf 8560199070791429079082) (lf 136903762043033) (lf 136903762043033)) (lf 9445854496202495295672)) (node (node (lf 9731956877) (lf 138550008840236) (lf 9731956877) (lf 9731956877)) (node (lf 2007225) (lf 1004423677678944344) (lf 2007225) (lf 2007225)) (lf 1892581) (lf 8657969217)) (node (node (lf 84628054252200188107210760) (lf 123159664394326) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980123805) (lf 8707754990291166740488) (lf 16980123805) (lf 16980123805)) (lf 15906726059) (lf 3277107)) (node (node (lf 1319055) (lf 860278797688422412) (lf 1319055) (lf 1319055)) (node (lf 1941701) (lf 6789149498030877360148) (lf 1941701) (lf 1941701)) (lf 16577880275) (lf 3277173)))) (node (node (node (node (lf 1204357) (lf 7084234350616960499728) (lf 1204357) (lf 1204357)) (node (lf 4362346513) (lf 1004396185324437524) (lf 4362346513) (lf 4362346513)) (node (lf 1695889) (lf 8707836061681529323540) (lf 1695889) (lf 1695889)) (lf 8121147447)) (node (node (lf 11476885643) (lf 105563585773596) (lf 11476885643) (lf 11476885643)) (node (lf 1941677) (lf 1004418177973239864) (lf 1941677) (lf 1941677)) (node (lf 9224371956933029675210) (lf 7969903268128231079992) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 68727329366109)) (node (node (lf 12013756563) (lf 105565330604086) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023607) (lf 7748263089678137262088) (lf 66524816023607) (lf 66524816023607)) (lf 15638241477) (lf 3326211)) (node (node (lf 7969822190145161576596) (lf 138553095848026) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1581241) (lf 8559955859918876213260) (lf 1581241) (lf 1581241)) (lf 9298240007368016167084) (lf 3293509))) (node (node (node (lf 10000343173) (lf 117657408552976) (lf 10000343173) (lf 10000343173)) (node (lf 3154436103) (lf 860280998456541222) (lf 3154436103) (lf 3154436103)) (node (lf 133055269986450) (lf 8117396146029278461990) (lf 133055269986450) (lf 133055269986450)) (lf 70926621122665)) (node (node (lf 10537279629) (lf 138548935098396) (lf 10537279629) (lf 10537279629)) (node (lf 16174817455) (lf 1044942878508122180) (lf 16174817455) (lf 16174817455)) (node (lf 16980353181) (lf 9003074065242245660740) (lf 16980353181) (lf 16980353181)) (lf 9445872513900345131228)) (node (node (lf 10537345173) (lf 113262583201856) (lf 10537345173) (lf 10537345173)) (node (lf 16711622809) (lf 6789149491433807593480) (lf 16711622809) (lf 16711622809)) (lf 16040911015) (lf 3293461)) (node (node (lf 14698373275) (lf 860264503768612872) (lf 14698373275) (lf 14698373275)) (node (lf 1468229558850871302) (lf 7969759128750899150860) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 1974385) (lf 3211609))) (node (node (node (lf 11208302727) (lf 94568200896536) (lf 11208302727) (lf 11208302727)) (node (lf 7046897703) (lf 1004423674323501094) (lf 7046897703) (lf 7046897703)) (node (lf 8191327264458147414166) (lf 7305739408983605051434) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 136905641238745)) (node (node (lf 11745222795) (lf 102266124582956) (lf 11745222795) (lf 11745222795)) (node (lf 12550856883) (lf 1004423676739420234) (lf 12550856883) (lf 12550856883)) (lf 12987084341976450662432) (lf 1958111)) (node (node (lf 14429642887) (lf 117661569302606) (lf 14429642887) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 9002812823478508863496) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 136355549880550) (lf 3309861)) (node (node (lf 10537312397) (lf 945860934235734024) (lf 10537312397) (lf 10537312397)) (node (lf 13893197963) (lf 8707754992490189996044) (lf 13893197963) (lf 13893197963)) (lf 17248952553) (lf 3211625))) (node (node (node (lf 83572078723204) (lf 138548666662936) (lf 83572078723204) (lf 83572078723204)) (node (lf 837765199746654346) (lf 1062972119015325738) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1117015867454570648) (lf 8560235099588448108586) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 8255332411)) (node (node (lf 9731940489) (lf 119858310889516) (lf 9731940489) (lf 9731940489)) (node (lf 31339772796967) (lf 1098997069152944216) (lf 31339772796967) (lf 31339772796967)) (lf 1990887) (lf 17249050849)) (node (node (lf 119307280507029) (lf 131956025983066) (lf 119307280507029) (lf 119307280507029)) (node (lf 16979959965) (lf 8117540244724680163336) (lf 16979959965) (lf 16979959965)) (lf 16846250155) (lf 3391803)) (node (node (lf 1269903) (lf 1004403881369075724) (lf 1269903) (lf 1269903)) (node (lf 1941645) (lf 8560054943508725055508) (lf 1941645) (lf 1941645)) (lf 16309182643) (lf 3375481)))) (node (node (node (node (lf 80273610948740) (lf 85771570872336) (lf 80273610948740) (lf 80273610948740)) (node (lf 10805813393) (lf 1004410478975811604) (lf 10805813393) (lf 10805813393)) (node (lf 16175079569) (lf 9003074038853966594068) (lf 16175079569) (lf 16175079569)) (lf 16712130803)) (node (node (lf 1155085) (lf 9298023790048298139676) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594819598) (lf 1044940129259290680) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9224371956382669815962) (lf 8117540271112959230008) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 139105067245789)) (node (node (lf 1220629) (lf 123157516910646) (lf 1220629) (lf 1220629)) (node (lf 4362543129) (lf 6124985639985762959368) (lf 4362543129) (lf 4362543129)) (lf 1099008067021611204) (lf 3178765)) (node (node (lf 1269787) (lf 136355548954736) (lf 1269787) (lf 1269787)) (node (lf 21744091205) (lf 6567788564747913576460) (lf 21744091205) (lf 21744091205)) (lf 7449927727) (lf 3244363))) (node (node (node (lf 13221666949) (lf 117657408552976) (lf 13221666949) (lf 13221666949)) (node (lf 56628540137479) (lf 860288695038050342) (lf 56628540137479) (lf 56628540137479)) (node (lf 48934106587207) (lf 8560172046994641551398) (lf 48934106587207) (lf 48934106587207)) (lf 66527500640313)) (node (node (lf 6346382602072256233604) (lf 6715398563727063498796) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105564794618000) (lf 1098986074036666436) (lf 105564794618000) (lf 105564794618000)) (node (lf 778331) (lf 8707908156658962727000) (lf 778331) (lf 778331)) (lf 115457138689183988937637950)) (node (node (lf 3691192343) (lf 131954281152576) (lf 3691192343) (lf 3691192343)) (node (lf 32439015923739) (lf 8560036922513145774088) (lf 32439015923739) (lf 32439015923739)) (lf 9076870068535266164902) (lf 3490073)) (node (node (lf 18143888187405) (lf 860278797419986952) (lf 18143888187405) (lf 18143888187405)) (node (lf 117661570228358) (lf 6789203536828359393292) (lf 117661570228358) (lf 117661570228358)) (lf 1657395039200723052) (lf 3539291))) (node (node (node (lf 11208417415) (lf 100065759117336) (lf 11208417415) (lf 11208417415)) (node (lf 860169) (lf 1098983323579875366) (lf 860169) (lf 860169)) (node (lf 1777753) (lf 8117396148228301717546) (lf 1777753) (lf 1777753)) (lf 141303956185273)) (node (node (lf 13892968591) (lf 9150449846254446313516) (lf 13892968591) (lf 13892968591)) (node (lf 1089973376620322962) (lf 1099000918181838922) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 15101272225) (lf 8658067577)) (node (node (lf 13745439023113) (lf 138552290541646) (lf 13745439023113) (lf 13745439023113)) (node (lf 1532077) (lf 7748461248061741924360) (lf 1532077) (lf 1532077)) (lf 8255283307) (lf 3244331)) (node (node (lf 270351) (lf 1004423672310235144) (lf 270351) (lf 270351)) (node (lf 1663173) (lf 8560262104693537964044) (lf 1663173) (lf 1663173)) (lf 7852679251) (lf 3342701))) (node (node (node (lf 1006739467) (lf 123155503644696) (lf 1006739467) (lf 1006739467)) (node (lf 1053944579064422538) (lf 1004418177570586674) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1794139) (lf 8707854088174666743850) (lf 1794139) (lf 1794139)) (lf 16980599003)) (node (node (lf 1187977) (lf 100067235512366) (lf 1187977) (lf 1187977)) (node (lf 135802102669479) (lf 1062972122370768988) (lf 135802102669479) (lf 135802102669479)) (lf 7315726437) (lf 17249018049)) (node (node (lf 88520954912905) (lf 136355548954736) (lf 88520954912905) (lf 88520954912905)) (node (lf 516155) (lf 8560280116893024223240) (lf 516155) (lf 516155)) (lf 68727060930667) (lf 3350935)) (node (node (lf 1564823) (lf 1004411577950584844) (lf 1564823) (lf 1564823)) (node (lf 1062970471896088716) (lf 7231952420594004721684) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 1675407239156768882) (lf 3539321))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 155653) (lf 155653)) (node (lf 2214830105) (lf 1004421473555382284) (lf 2214830105) (lf 2214830105)) (node (lf 12322920488879339913230) (lf 8707691946493453205524) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16712114419)) (node (node (lf 5033287691) (lf 94568469331996) (lf 5033287691) (lf 5033287691)) (node (lf 7315234829) (lf 1044957721042681906) (lf 7315234829) (lf 7315234829)) (node (lf 104576584825608357357961242) (lf 7453367412465659838520) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16846250171)) (node (node (lf 5570207763) (lf 9298023799943902789678) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 1099005867393450088) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7315693637) (lf 3187075)) (node (node (lf 119309428007061) (lf 119861129461846) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564855) (lf 9003074032256896827400) (lf 1564855) (lf 1564855)) (lf 13429788191944845590572) (lf 3506497))) (node (node (node (lf 1409392645) (lf 94567664025616) (lf 1409392645) (lf 1409392645)) (node (lf 15100813465) (lf 1004421474092253204) (lf 15100813465) (lf 15100813465)) (node (lf 1522266157846519826) (lf 7969759143044550311974) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 16577880247)) (node (node (lf 9887652990688889487364) (lf 136349911810076) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040452263) (lf 909834889686761540) (lf 16040452263) (lf 16040452263)) (node (lf 68725987057693) (lf 9003002001051137835064) (lf 68725987057693) (lf 68725987057693)) (lf 141304224719069)) (node (node (lf 1243008891927830546) (lf 105565599039546) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 12416639129) (lf 7453151213295266594824) (lf 12416639129) (lf 12416639129)) (lf 7047274535) (lf 3375377)) (node (node (lf 10537361547) (lf 9298276037806919712880) (lf 10537361547) (lf 10537361547)) (node (lf 15369543813) (lf 8560036924712169029644) (lf 15369543813) (lf 15369543813)) (lf 16175194287) (lf 3490127))) (node (node (node (lf 2617368583) (lf 7084252369413516525592) (lf 2617368583) (lf 2617368583)) (node (lf 126455515504774) (lf 909832139229970470) (lf 126455515504774) (lf 126455515504774)) (node (lf 135804250415315) (lf 8560280133385698639910) (lf 135804250415315) (lf 135804250415315)) (lf 136905775554745)) (node (node (lf 5301723147) (lf 8264925065921484406828) (lf 5301723147) (lf 5301723147)) (node (lf 131954281644176) (lf 1044943978019749958) (lf 131954281644176) (lf 131954281644176)) (lf 1827031) (lf 2056439)) (node (node (lf 10268893331) (lf 123158187999296) (lf 10268893331) (lf 10268893331)) (node (lf 16845856947) (lf 7453250292487068925960) (lf 16845856947) (lf 16845856947)) (lf 13282196226605860044900) (lf 3408159)) (node (node (lf 10537361557) (lf 828737102455177224) (lf 10537361557) (lf 10537361557)) (node (lf 58829979639883) (lf 7969822179145682452492) (lf 58829979639883) (lf 58829979639883)) (lf 16175194345) (lf 3473761))) (node (node (node (lf 1677795333) (lf 8265006119719660945432) (lf 1677795333) (lf 1677795333)) (node (lf 32438613270539) (lf 1004411579963850794) (lf 32438613270539) (lf 32438613270539)) (node (lf 1549304248956297302) (lf 8560172049193664806954) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 9445854497302812229816)) (node (node (lf 1224996691971784712) (lf 123156845821996) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 2007219) (lf 1062972121699680338) (lf 2007219) (lf 2007219)) (lf 942183) (lf 8658034785)) (node (node (lf 48932092846089) (lf 2031736) (lf 48932092846089) (lf 48932092846089)) (node (lf 2072769) (lf 9002839845076273135624) (lf 2072769) (lf 2072769)) (lf 16040960235) (lf 3506479)) (node (node (lf 86441664369572614215221262) (lf 1099000913752653832) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15906463941) (lf 9003056020057410568204) (lf 15906463941) (lf 15906463941)) (lf 16846332147) (lf 3506545)))) (node (node (node (node (lf 1161938600137375748) (lf 3506559) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 2214797329) (lf 1099000914021089292) (lf 2214797329) (lf 2214797329)) (node (lf 8781650092016033906830) (lf 9002902902068126203924) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1135043461982863588)) (node (node (lf 11476770955) (lf 100066027552796) (lf 11476770955) (lf 11476770955)) (node (lf 11611234445) (lf 1004410481391730744) (lf 11611234445) (lf 11611234445)) (node (lf 138003407855819) (lf 8560172056890246201400) (lf 138003407855819) (lf 138003407855819)) (lf 68727732084829)) (node (node (lf 14161191059) (lf 8265069182209072152622) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 6272523563778688778248) (lf 1515577) (lf 1515577)) (lf 827461) (lf 3285391)) (node (node (lf 119309428007049) (lf 138552827412566) (lf 119309428007049) (lf 119309428007049)) (node (lf 1441222253865320504) (lf 7231790286609372577804) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 16175177901) (lf 3195205))) (node (node (node (lf 4630683653) (lf 8265006115321614434320) (lf 4630683653) (lf 4630683653)) (node (lf 160535408902148) (lf 1062972117538930708) (lf 160535408902148) (lf 160535408902148)) (node (lf 120410953375891) (lf 7305739406784581795878) (lf 120410953375891) (lf 120410953375891)) (lf 9150697582724241866934)) (node (node (lf 10537246859) (lf 117658213859356) (lf 10537246859) (lf 10537246859)) (node (lf 11745468561) (lf 972885284470063172) (lf 11745468561) (lf 11745468561)) (node (lf 14832853149) (lf 8560262135479863541828) (lf 14832853149) (lf 14832853149)) (lf 16980549869)) (node (node (lf 86321931657363) (lf 138550948364346) (lf 86321931657363) (lf 86321931657363)) (node (lf 136901614297241) (lf 8707529810309797806088) (lf 136901614297241) (lf 136901614297241)) (lf 15638257863) (lf 3522833)) (node (node (lf 14698111123) (lf 122610042732607) (lf 14698111123) (lf 14698111123)) (node (lf 47834057990151) (lf 7231889365801174908940) (lf 47834057990151) (lf 47834057990151)) (lf 16040911023) (lf 3342675))) (node (node (node (lf 79187223900077411688054791) (lf 6715389545532692463640) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 319497) (lf 972882534013272102) (lf 319497) (lf 319497)) (node (lf 135804116164807) (lf 6789203553321033809962) (lf 135804116164807) (lf 135804116164807)) (lf 141303956283625)) (node (node (lf 9731956875) (lf 100067101294636) (lf 9731956875) (lf 9731956875)) (node (lf 63225878437907) (lf 1004418179181199434) (lf 63225878437907) (lf 63225878437907)) (lf 12986944728738600517664) (lf 2023663)) (node (node (lf 12282159251) (lf 9298140903429819285568) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 9002776794681489833992) (lf 102816351084699) (lf 102816351084699)) (lf 1117024664621465828) (lf 3195173)) (node (node (lf 10805813397) (lf 1004410478170505224) (lf 10805813397) (lf 10805813397)) (node (lf 12175328519692063694858) (lf 9002839847275296391180) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 17248952557) (lf 3162467))) (node (node (node (lf 684626317392527492) (lf 123155503644696) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10994736874783114616842) (lf 1004423674591936554) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 136904298930329) (lf 8707773023381373927466) (lf 136904298930329) (lf 136904298930329)) (lf 2056315)) (node (node (lf 1187983) (lf 113261241024556) (lf 1187983) (lf 1187983)) (node (lf 2007189) (lf 1044957723592818776) (lf 2007189) (lf 2007189)) (lf 1925349) (lf 8657838145)) (node (node (lf 84628054252200188107194376) (lf 131955757547606) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1417373) (lf 8560199052099731406856) (lf 1417373) (lf 1417373)) (lf 16040943819) (lf 3309875)) (node (node (lf 1564833) (lf 1004393985764278284) (lf 1564833) (lf 1564833)) (node (lf 1613965) (lf 9002758786880050085908) (lf 1613965) (lf 1613965)) (lf 16577880243) (lf 3309941)))) (node (node (node (node (lf 1138823) (lf 83572547584016) (lf 1138823) (lf 1138823)) (node (lf 6509830161) (lf 1004400583371014164) (lf 6509830161) (lf 6509830161)) (node (lf 1974497) (lf 9002983966861419020308) (lf 1974497) (lf 1974497)) (lf 7986896983)) (node (node (lf 13624369291) (lf 105563585773596) (lf 13624369291) (lf 13624369291)) (node (lf 15906218125) (lf 972882535221231672) (lf 15906218125) (lf 15906218125)) (node (lf 8191345281055680184474) (lf 8560199078488010473528) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 14020102025499227619420)) (node (node (lf 14161240211) (lf 105565330604086) (lf 14161240211) (lf 14161240211)) (node (lf 3825655833) (lf 7969624018563054534664) (lf 3825655833) (lf 3825655833)) (lf 16443613413) (lf 3408135)) (node (node (lf 7969822186296669536392) (lf 131956428636256) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1581217) (lf 8707529812508821061644) (lf 1581217) (lf 1581217)) (lf 1957999) (lf 3342661))) (node (node (node (lf 13221568645) (lf 123154966773776) (lf 13221568645) (lf 13221568645)) (node (lf 3691307015) (lf 1004396186532397094) (lf 3691307015) (lf 3691307015)) (node (lf 133055538421906) (lf 8560118003799113007142) (lf 133055538421906) (lf 133055538421906)) (lf 66528306077785)) (node (node (lf 11611021453) (lf 8855419025868775440412) (lf 11611021453) (lf 11611021453)) (node (lf 16174669969) (lf 1044957722250641476) (lf 16174669969) (lf 16174669969)) (node (lf 1135030266232520860) (lf 8560262138778398425162) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 1056879)) (node (node (lf 10268876933) (lf 1572928) (lf 10268876933) (lf 10268876933)) (node (lf 136902151184537) (lf 7231871349203642138632) (lf 136902151184537) (lf 136902151184537)) (lf 16577781959) (lf 3326229)) (node (node (lf 8043618171440365453450) (lf 1004379691844468744) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1468229559387742214) (lf 8117333081340843999244) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 70926084186217) (lf 3391835))) (node (node (node (lf 13355786375) (lf 9150359763266782461976) (lf 13355786375) (lf 13355786375)) (node (lf 7046750217) (lf 1044940128051331110) (lf 7046750217) (lf 7046750217)) (node (lf 9076798002144061571222) (lf 7453313361573549899818) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136905641238713)) (node (node (lf 13892706443) (lf 102266124582956) (lf 13892706443) (lf 13892706443)) (node (lf 12282388627) (lf 1044946177043005514) (lf 12282388627) (lf 12282388627)) (lf 15101305049) (lf 1958079)) (node (node (lf 14429905047) (lf 119860592590926) (lf 14429905047) (lf 14429905047)) (node (lf 1581243) (lf 7231952413996934955016) (lf 1581243) (lf 1581243)) (lf 136355549880548) (lf 3326245)) (node (node (lf 14832345237) (lf 1004418174752014344) (lf 14832345237) (lf 14832345237)) (node (lf 15772377291) (lf 8117477196528920117260) (lf 15772377291) (lf 15772377291)) (lf 1974505) (lf 3178861))) (node (node (node (lf 83572548509830) (lf 113259898847256) (lf 83572548509830) (lf 83572548509830)) (node (lf 1053944579064430763) (lf 882810542271004722) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 136354006220952) (lf 8560262121186212380714) (lf 136354006220952) (lf 136354006220952)) (lf 8255135803)) (node (node (lf 10805715085) (lf 123156845821996) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407757334) (lf 1099000919121363032) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1990891) (lf 17249050817)) (node (node (lf 101715094462601) (lf 131956428636256) (lf 101715094462601) (lf 101715094462601)) (node (lf 1135012671697289372) (lf 8560262102494514708488) (lf 1135012671697289372) (lf 1135012671697289372)) (lf 15772246187) (lf 3473723)) (node (node (lf 1564827) (lf 882810539720867852) (lf 1564827) (lf 1564827)) (node (lf 15906611397) (lf 8707628896098669903892) (lf 15906611397) (lf 15906611397)) (lf 2007157) (lf 3424633)))) (node (node (node (node (lf 1089541) (lf 85771570872336) (lf 1089541) (lf 1089541)) (node (lf 12953329821) (lf 1004411578487455764) (lf 12953329821) (lf 12953329821)) (node (lf 131956429406352) (lf 6567806593440074252326) (lf 131956429406352) (lf 131956429406352)) (lf 16712130791)) (node (node (lf 24740152582149) (lf 113260167282716) (lf 24740152582149) (lf 24740152582149)) (node (lf 11745452199) (lf 1044957721445335096) (lf 11745452199) (lf 11745452199)) (node (lf 1810525) (lf 8560262128882793775160) (lf 1810525) (lf 1810525)) (lf 16980599029)) (node (node (lf 15944596496403) (lf 136351656640566) (lf 15944596496403) (lf 15944596496403)) (node (lf 8120705081) (lf 6272559592575707807752) (lf 8120705081) (lf 8120705081)) (lf 1892455) (lf 3244301)) (node (node (lf 3959660571) (lf 138555109113976) (lf 3959660571) (lf 3959660571)) (node (lf 21743837188) (lf 6789149493632830849036) (lf 21743837188) (lf 21743837188)) (lf 7449731119) (lf 3260747))) (node (node (node (lf 882786900221427845) (lf 119856431841296) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 100617059360903) (lf 1004403883113906214) (lf 100617059360903) (lf 100617059360903)) (node (lf 103367511432038939215151174) (lf 8707745999584586399782) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 113643749955258445950943288)) (node (node (lf 1140973579) (lf 6862972516317008347180) (lf 1140973579) (lf 1140973579)) (node (lf 131954281660588) (lf 1099000917779185732) (lf 131954281660588) (lf 131954281660588)) (node (lf 778327) (lf 8707908158857985982556) (lf 778327) (lf 778327)) (lf 2105595)) (node (node (lf 5838675991) (lf 136352327729216) (lf 5838675991) (lf 5838675991)) (node (lf 11585104751532957909018) (lf 8707610875103090622472) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1908841) (lf 3391773)) (node (node (lf 51129237020685) (lf 1004393985495842824) (lf 51129237020685) (lf 51129237020685)) (node (lf 126457663250566) (lf 8560090967907697573900) (lf 126457663250566) (lf 126457663250566)) (lf 1657395039200723048) (lf 3318163))) (node (node (node (lf 13355901063) (lf 100065759117336) (lf 13355901063) (lf 13355901063)) (node (lf 7046897673) (lf 1099000915765919782) (lf 7046897673) (lf 7046897673)) (node (lf 66526963769431) (lf 8560118005998136262698) (lf 66526963769431) (lf 66526963769431)) (lf 141303956054201)) (node (node (lf 7600842263877932630150) (lf 113261241024556) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1515699) (lf 1004421478253002834) (lf 1515699) (lf 1515699)) (lf 9445746397716005191840) (lf 8658067569)) (node (node (lf 48929945346069) (lf 1753174) (lf 48929945346069) (lf 48929945346069)) (node (lf 1532061) (lf 7969822176946659196936) (lf 1532061) (lf 1532061)) (lf 7315742795) (lf 3309867)) (node (node (lf 221207) (lf 1044940126038065160) (lf 221207) (lf 221207)) (node (lf 1810635) (lf 8707836057283482812428) (lf 1810635) (lf 1810635)) (lf 7852679219) (lf 3285391))) (node (node (node (lf 1812045835) (lf 131951596797976) (lf 1812045835) (lf 1812045835)) (node (lf 1417261) (lf 972882534818578482) (lf 1417261) (lf 1417261)) (node (lf 51133398278219) (lf 8707908131370195288106) (lf 51133398278219) (lf 51133398278219)) (lf 16980598971)) (node (node (lf 1319057) (lf 7084387489496965791790) (lf 1319057) (lf 1319057)) (node (lf 100617327796375) (lf 1099000919389798492) (lf 100617327796375) (lf 100617327796375)) (lf 7852597349) (lf 17248952513)) (node (node (lf 101715631349909) (lf 138554572243056) (lf 101715631349909) (lf 101715631349909)) (node (lf 516151) (lf 8707854069482969071624) (lf 516151) (lf 516151)) (lf 68727060930661) (lf 3375425)) (node (node (lf 1826967) (lf 1004413776973873164) (lf 1826967) (lf 1826967)) (node (lf 1695823) (lf 7305739396888977145876) (lf 1695823) (lf 1695823)) (lf 1675405039932162148) (lf 3187075))))) (node (node (node (node (node (lf 90119) (lf 3359103) (lf 90119) (lf 90119)) (node (lf 2214830097) (lf 1004423672578670604) (lf 2214830097) (lf 2214830097)) (node (lf 13893198023) (lf 9002839851673342902292) (lf 13893198023) (lf 13893198023)) (lf 139104933028069)) (node (node (lf 5033517067) (lf 7084333436405832597532) (lf 5033517067) (lf 5033517067)) (node (lf 1417387) (lf 1062972119552196658) (lf 1417387) (lf 1417387)) (node (lf 104576584825608357357895706) (lf 7748515317645549535288) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16846119099)) (node (node (lf 5570453523) (lf 113261375242286) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 1099008066416705644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 893029) (lf 3219847)) (node (node (lf 101715631349897) (lf 123159664394326) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564847) (lf 6124985642184786214924) (lf 1564847) (lf 1564847)) (lf 139104396091627) (lf 3522881))) (node (node (node (lf 106501) (lf 100065222246416) (lf 106501) (lf 106501)) (node (lf 15100813457) (lf 1004423673115541524) (lf 15100813457) (lf 15100813457)) (node (lf 1522279351986053138) (lf 8560054953404329705510) (lf 1522279351986053138) (lf 1522279351986053138)) (lf 16577781975)) (node (node (lf 9887652997285959254020) (lf 138548935098396) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 96218744414351) (lf 1004413780731969604) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101305051) (lf 8707908139066776682552) (lf 15101305051) (lf 15101305051)) (lf 17249050869)) (node (node (lf 1243006692703223812) (lf 1523770) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16711622839) (lf 7969660047360073564168) (lf 16711622839) (lf 16711622839)) (lf 6912794663) (lf 3440913)) (node (node (lf 12550643867) (lf 105012488036360) (lf 12550643867) (lf 12550643867)) (node (lf 15302434948) (lf 8707610877302113878028) (lf 15302434948) (lf 15302434948)) (lf 16040943823) (lf 3162451))) (node (node (node (lf 4764852231) (lf 85772107743256) (lf 4764852231) (lf 4764852231)) (node (lf 126456052375686) (lf 1004413778718703654) (lf 126456052375686) (lf 126456052375686)) (node (lf 119311441748119) (lf 8707854085975643488294) (lf 119311441748119) (lf 119311441748119)) (lf 136905775456473)) (node (node (lf 3154239495) (lf 6863008545114027376684) (lf 3154239495) (lf 3154239495)) (node (lf 1466419) (lf 1044957722384859206) (lf 1466419) (lf 1466419)) (lf 1827023) (lf 2056431)) (node (node (lf 10268893319) (lf 131954281152576) (lf 10268893319) (lf 10268893319)) (node (lf 12550758555) (lf 7969759126551875895304) (lf 12550758555) (lf 12550758555)) (lf 136905372803303) (lf 3490079)) (node (node (lf 10537361549) (lf 860288693024784392) (lf 10537361549) (lf 10537361549)) (node (lf 50033081278475) (lf 8117396131735627300876) (lf 50033081278475) (lf 50033081278475)) (lf 1974511) (lf 3490145))) (node (node (node (lf 1677860873) (lf 113259898847256) (lf 1677860873) (lf 1677860873)) (node (lf 58827831877675) (lf 909832139498405930) (lf 58827831877675) (lf 58827831877675)) (node (lf 136904298930391) (lf 8707746001783609655338) (lf 136904298930391) (lf 136904298930391)) (lf 9187586568371679461560)) (node (node (lf 1224996691971768328) (lf 131952938975276) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 16443138197) (lf 1099000918718709842) (lf 16443138197) (lf 16443138197)) (lf 942187) (lf 8658034753)) (node (node (lf 84628054144109948558278664) (lf 2064508) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12953428125) (lf 8560172030501967134728) (lf 12953428125) (lf 12953428125)) (lf 16846266603) (lf 3522863)) (node (node (lf 1319067) (lf 860268902083624972) (lf 1319067) (lf 1319067)) (node (lf 15906463885) (lf 9003074034455920082956) (lf 15906463885) (lf 15906463885)) (lf 16443662547) (lf 3539313)))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (node (lf 4362346521) (lf 860278798225293332) (lf 4362346521) (lf 4362346521)) (node (lf 1843407) (lf 9002920916466635718676) (lf 1843407) (lf 1843407)) (lf 2023543)) (node (node (lf 13624254603) (lf 100066027552796) (lf 13624254603) (lf 13624254603)) (node (lf 15906218155) (lf 1004411580903374904) (lf 15906218155) (lf 15906218155)) (node (lf 138003407855771) (lf 8707746009480191049784) (lf 138003407855771) (lf 138003407855771)) (lf 70926889558125)) (node (node (lf 12013723795) (lf 138550143057966) (lf 12013723795) (lf 12013723795)) (node (lf 4362543159) (lf 6789032397843495747592) (lf 4362543159) (lf 4362543159)) (lf 15906709733) (lf 3293443)) (node (node (lf 6789122479188201341064) (lf 123159932829786) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11806492703664705568800) (lf 7969660049559096819724) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16980484325) (lf 3227973))) (node (node (node (lf 565253) (lf 113259361976336) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 1098983322371915796) (lf 1368103) (lf 1368103)) (node (lf 133055538446547) (lf 7453313359374526644262) (lf 133055538446547) (lf 133055538446547)) (lf 2039929)) (node (node (lf 86321394720901) (lf 119857237147676) (lf 86321394720901) (lf 86321394720901)) (node (lf 16174669997) (lf 1004421477313478724) (lf 16174669997) (lf 16174669997)) (node (lf 16980386013) (lf 8560280149878373056580) (lf 16980386013) (lf 16980386013)) (lf 16980549853)) (node (node (lf 10268876947) (lf 117660227125306) (lf 10268876947) (lf 10268876947)) (node (lf 12953526425) (lf 9002677715489687502856) (lf 12953526425) (lf 12953526425)) (lf 15638257831) (lf 3178773)) (node (node (lf 12550627467) (lf 122610311200831) (lf 12550627467) (lf 12550627467)) (node (lf 56630687883271) (lf 7305676342096147333132) (lf 56630687883271) (lf 56630687883271)) (lf 16040714415) (lf 3424599))) (node (node (node (lf 9597689991) (lf 7084324427007554584600) (lf 9597689991) (lf 9597689991)) (node (lf 860199) (lf 1004421475300212774) (lf 860199) (lf 860199)) (node (lf 135804116066455) (lf 7453286339975785627690) (lf 135804116066455) (lf 135804116066455)) (lf 141303956283609)) (node (node (lf 9731956871) (lf 7896026213243641315372) (lf 9731956871) (lf 9731956871)) (node (lf 1378164161762451474) (lf 972888583004946506) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 106390194929471084095537184) (lf 2023647)) (node (node (lf 14429642899) (lf 9150593972437638709312) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109995) (lf 6789203534629336137736) (lf 138001260109995) (lf 138001260109995)) (lf 131957033582820) (lf 3227941)) (node (node (lf 10805813389) (lf 1004411577682149384) (lf 10805813389) (lf 10805813389)) (node (lf 14698537163) (lf 8560172032700990390284) (lf 14698537163) (lf 14698537163)) (lf 1974509) (lf 3309923))) (node (node (node (lf 684626317392527492) (lf 131951596797976) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10994736881380184383498) (lf 1044940128319766570) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 136354476007638) (lf 9002920928561263624234) (lf 136354476007638) (lf 136354476007638)) (lf 8389615707)) (node (node (lf 88520417976457) (lf 8265069181109560524844) (lf 88520417976457) (lf 88520417976457)) (node (lf 134152768077972) (lf 1062968272133914712) (lf 134152768077972) (lf 134152768077972)) (lf 1990885) (lf 17249050873)) (node (node (lf 84122774184073) (lf 136353804124246) (lf 84122774184073) (lf 84122774184073)) (node (lf 2072749) (lf 8707773004689676255240) (lf 2072749) (lf 2072749)) (lf 16040943787) (lf 3424567)) (node (node (lf 1826977) (lf 1004400582834143244) (lf 1826977) (lf 1826977)) (node (lf 1941725) (lf 6789167512429386874900) (lf 1941725) (lf 1941725)) (lf 16846315731) (lf 3342709)))) (node (node (node (node (lf 1204359) (lf 8264825971336519286800) (lf 1204359) (lf 1204359)) (node (lf 6510092321) (lf 1004403881905946644) (lf 6510092321) (lf 6510092321)) (node (lf 1843345) (lf 8707908119275567382548) (lf 1843345) (lf 1843345)) (lf 7986798647)) (node (node (lf 13624500363) (lf 8043645193033766928412) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 1004421476508172344) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029675162) (lf 9002920936257845018680) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 14020102025499227553884)) (node (node (lf 14161436819) (lf 1490998) (lf 14161436819) (lf 14161436819)) (node (lf 8120639543) (lf 8559919828922833928200) (lf 8120639543) (lf 8120639543)) (lf 15906676933) (lf 3211529)) (node (node (lf 7969822190145161576584) (lf 136354475212896) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 2105537) (lf 9002677717688710758412) (lf 2105537) (lf 2105537)) (lf 7584211023) (lf 3162439))) (node (node (node (lf 10000375941) (lf 136349106503696) (lf 10000375941) (lf 10000375941)) (node (lf 6912663591) (lf 860285396503117862) (lf 6912663591) (lf 6912663591)) (node (lf 1089990970954113170) (lf 8707691956389057855526) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 66528306077753)) (node (node (lf 10537246853) (lf 8855446047466539712540) (lf 10537246853) (lf 10537246853)) (node (lf 12953428113) (lf 1062957277017636932) (lf 12953428113) (lf 12953428113)) (node (lf 1826911) (lf 8560280153176907939914) (lf 1826911) (lf 1826911)) (lf 1007727)) (node (node (lf 702645114753925252) (lf 117660629778496) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1116998273120780440) (lf 7969741112153366380552) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 16577781927) (lf 3375385)) (node (node (lf 1286173) (lf 860268901815189512) (lf 1286173) (lf 1286173)) (node (lf 127008023044231) (lf 8560054939110678544396) (lf 127008023044231) (lf 127008023044231)) (lf 13577380161132323242088) (lf 3440987))) (node (node (node (lf 11208351879) (lf 7084333434206809341976) (lf 11208351879) (lf 11208351879)) (node (lf 466953) (lf 1062954526560845862) (lf 466953) (lf 466953)) (node (lf 9076798002144061472918) (lf 7748461266753439596586) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 136905641107641)) (node (node (lf 11745222791) (lf 105564659515436) (lf 11745222791) (lf 11745222791)) (node (lf 16308953267) (lf 1044957722653294666) (lf 16308953267) (lf 16308953267)) (lf 123709890961569) (lf 9445859000902036996286)) (node (node (lf 7896026202252887867526) (lf 123159127523406) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953542813) (lf 7305739390291907379208) (lf 12953542813) (lf 12953542813)) (lf 1925227) (lf 3424553)) (node (node (lf 14832345229) (lf 972852292208812040) (lf 14832345229) (lf 14832345229)) (node (lf 14698504331) (lf 8560199054298754662412) (lf 14698504331) (lf 14698504331)) (lf 2105585) (lf 3244397))) (node (node (node (lf 83572548509828) (lf 117657945423896) (lf 83572548509828) (lf 83572548509828)) (node (lf 1053937981860438154) (lf 1004410480989077554) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1117015867454570648) (lf 8707836073776157229098) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 16980599027)) (node (node (lf 1187981) (lf 136350985551916) (lf 1187981) (lf 1187981)) (node (lf 101717107957927) (lf 1044956072647655516) (lf 101717107957927) (lf 101717107957927)) (lf 133056612319460) (lf 17249018097)) (node (node (lf 119307280507017) (lf 136354475212896) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564735) (lf 8707836055084459556872) (lf 1564735) (lf 1564735)) (lf 9224444023324234301610) (lf 3506491)) (node (node (lf 1826971) (lf 1004410478438940684) (lf 1826971) (lf 1826971)) (node (lf 14832672909) (lf 9002776801278559600660) (lf 14832672909) (lf 14832672909)) (lf 13724936103172250681444) (lf 3449251)))) (node (node (node (node (lf 1409359877) (lf 8264843985735028801552) (lf 1409359877) (lf 1409359877)) (node (lf 15100813469) (lf 1004413777510744084) (lf 15100813469) (lf 15100813469)) (node (lf 1728595) (lf 6789167522324991524902) (lf 1728595) (lf 1728595)) (lf 16712130775)) (node (node (lf 24740957921293) (lf 1277980) (lf 24740957921293) (lf 24740957921293)) (node (lf 11745452175) (lf 1062972119954849848) (lf 11745452175) (lf 11745452175)) (node (lf 68725987057755) (lf 8707836081472738623544) (lf 68725987057755) (lf 68725987057755)) (lf 16980599021)) (node (node (lf 15944596496389) (lf 123157516910646) (lf 15944596496389) (lf 15944596496389)) (node (lf 66524816023577) (lf 6789068426640514777096) (lf 66524816023577) (lf 66524816023577)) (lf 7449944167) (lf 3260685)) (node (node (lf 6107144219) (lf 8855446081551400173658) (lf 6107144219) (lf 6107144219)) (node (lf 178127595151364) (lf 7305658327697637818380) (lf 178127595151364) (lf 178127595151364)) (lf 16175194347) (lf 3293515))) (node (node (node (lf 1105927) (lf 123154966773776) (lf 1105927) (lf 1105927)) (node (lf 127005875364007) (lf 882810541465698342) (lf 127005875364007) (lf 127005875364007)) (node (lf 103367511432038939215151126) (lf 7969885243834116915238) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 113643749955258445145505848)) (node (node (lf 1140973575) (lf 95669054717996) (lf 1140973575) (lf 1140973575)) (node (lf 131953073684624) (lf 1004413780866187334) (lf 131953073684624) (lf 131953073684624)) (node (lf 778319) (lf 9003074085033454960744) (lf 778319) (lf 778319)) (lf 2105591)) (node (node (lf 5838659603) (lf 138551351017536) (lf 5838659603) (lf 5838659603)) (node (lf 11585104751532957843482) (lf 9002758780282980319240) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 7584161895) (lf 3490077)) (node (node (lf 10478164982626875818004) (lf 860280996443275272) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 126458200121478) (lf 7231952416195958210572) (lf 126458200121478) (lf 126458200121478)) (lf 1657395039200706664) (lf 3375457))) (node (node (node (lf 13356032135) (lf 102264782405656) (lf 13356032135) (lf 13356032135)) (node (lf 1333122668064718856) (lf 1004403883382341674) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 53332287348761) (lf 8707691958588081111082) (lf 53332287348761) (lf 53332287348761)) (lf 136904835801273)) (node (node (lf 1187857) (lf 1409068) (lf 1187857) (lf 1187857)) (node (lf 12416606357) (lf 1004423677276291154) (lf 12416606357) (lf 12416606357)) (lf 843877) (lf 8658067553)) (node (node (lf 31337759285257) (lf 1785946) (lf 31337759285257) (lf 31337759285257)) (node (lf 2072763) (lf 8117396129536604045320) (lf 2072763) (lf 2072763)) (lf 7315742763) (lf 3326251)) (node (node (lf 221199) (lf 1062954524547579912) (lf 221199) (lf 221199)) (node (lf 1941707) (lf 8560280119092047478796) (lf 1941707) (lf 1941707)) (lf 8255332403) (lf 3375473))) (node (node (node (lf 2885787659) (lf 136349643374616) (lf 2885787659) (lf 2885787659)) (node (lf 3020251149) (lf 1004421476105519154) (lf 3020251149) (lf 3020251149)) (node (lf 51133398278171) (lf 9003056036550084984874) (lf 51133398278171) (lf 51133398278171)) (lf 16846315739)) (node (node (lf 1204243) (lf 102266258800686) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 1062977068226936936) (lf 135801968418983) (lf 135801968418983)) (lf 7047258181) (lf 17248821441)) (node (node (lf 119307817394325) (lf 117661569302606) (lf 119307817394325) (lf 119307817394325)) (node (lf 516143) (lf 9003001974662858768392) (lf 516143) (lf 516143)) (lf 68727060930605) (lf 3408193)) (node (node (lf 1564815) (lf 945860934504169484) (lf 1564815) (lf 1564815)) (node (lf 61028197556295) (lf 7969822183543728963604) (lf 61028197556295) (lf 61028197556295)) (lf 1675407238955417700) (lf 3219847))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 4362346525) (lf 1044940126306500620) (lf 4362346525) (lf 4362346525)) (node (lf 16040714439) (lf 7969876226739257507860) (lf 16040714439) (lf 16040714439)) (lf 16980582645)) (node (node (lf 9597722763) (lf 95667980976156) (lf 9597722763) (lf 9597722763)) (node (lf 11611234445) (lf 1099000916571226162) (lf 11611234445) (lf 11611234445)) (node (lf 138003542139091) (lf 7969876246530466807864) (lf 138003542139091) (lf 138003542139091)) (lf 9298289549712696230074)) (node (node (lf 10134659219) (lf 1425454) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 5460866824533992112136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7852564549) (lf 3227907)) (node (node (lf 119307817394313) (lf 131955757547606) (lf 119307817394313) (lf 119307817394313)) (node (lf 1581121) (lf 6272559594774731063308) (lf 1581121) (lf 1581121)) (lf 16980484331) (lf 3547567))) (node (node (node (lf 4630618117) (lf 102264245534736) (lf 4630618117) (lf 4630618117)) (node (lf 15101075617) (lf 1044940126843371540) (lf 15101075617) (lf 15101075617)) (node (lf 1522279352254488594) (lf 8707628905994274553894) (lf 1522279352254488594) (lf 1522279352254488594)) (lf 16577781943)) (node (node (lf 86321394720907) (lf 113260167282716) (lf 86321394720907) (lf 86321394720907)) (node (lf 8781505959233624260750) (lf 945863686705791044) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 139103322218715) (lf 9003056044246666379320) (lf 139103322218715) (lf 139103322218715)) (lf 17249050861)) (node (node (lf 1243008891726479364) (lf 123157785346106) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 106115288719513) (lf 8117233999950018412552) (lf 106115288719513) (lf 106115288719513)) (lf 16040927463) (lf 3457297)) (node (node (lf 14698127515) (lf 122605479125012) (lf 14698127515) (lf 14698127515)) (node (lf 1630279) (lf 9002758782482003574796) (lf 1630279) (lf 1630279)) (lf 16040943791) (lf 3227987))) (node (node (node (lf 4764917767) (lf 85772107743256) (lf 4764917767) (lf 4764917767)) (node (lf 1035927981531652230) (lf 945860936248999974) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 135804250415303) (lf 8707908129171172032550) (lf 135804250415303) (lf 135804250415303)) (lf 136905775456441)) (node (node (lf 5301723143) (lf 7084369473998944649260) (lf 5301723143) (lf 5301723143)) (node (lf 32439284424723) (lf 1062972120894373958) (lf 32439284424723) (lf 32439284424723)) (lf 1843297) (lf 2056415)) (node (node (lf 12282175639) (lf 136352327729216) (lf 12282175639) (lf 12282175639)) (node (lf 16845856939) (lf 8560054936911655288840) (lf 16845856939) (lf 16845856939)) (lf 136905372803301) (lf 3522847)) (node (node (lf 14832345243) (lf 1004403881100640264) (lf 14832345243) (lf 14832345243)) (node (lf 1486246156383641610) (lf 8560117989505461846028) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 16175177961) (lf 3514795))) (node (node (node (lf 9739988966106397196292) (lf 1245208) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 32438747488267) (lf 972882534281707562) (lf 32438747488267) (lf 32438747488267)) (node (lf 123709622509721) (lf 8707755008982864412714) (lf 123709622509721) (lf 123709622509721)) (lf 9445854497302006923448)) (node (node (lf 79724190736521) (lf 136350985551916) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515669) (lf 990910678095855704) (lf 1515669) (lf 1515669)) (lf 1594336947366314084) (lf 8657969249)) (node (node (lf 84628054252200188107210772) (lf 119861129461846) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980123821) (lf 8707745983091911983112) (lf 16980123821) (lf 16980123821)) (lf 15906726091) (lf 3162419)) (node (node (lf 1319063) (lf 1004384090159480844) (lf 1319063) (lf 1319063)) (node (lf 1810629) (lf 6272640663966070390804) (lf 1810629) (lf 1810629)) (lf 16443662515) (lf 3178869)))) (node (node (node (node (lf 1138821) (lf 5756068777307456864272) (lf 1138821) (lf 1138821)) (node (lf 6509830169) (lf 1004393986301149204) (lf 6509830169) (lf 6509830169)) (node (lf 1974479) (lf 9002956945263654748180) (lf 1974479) (lf 1974479)) (lf 8121147479)) (node (node (lf 11476787339) (lf 102265050841116) (lf 11476787339) (lf 11476787339)) (node (lf 1417357) (lf 1004413779926663224) (lf 1417357) (lf 1417357)) (node (lf 138003407790235) (lf 7969885253729721565240) (lf 138003407790235) (lf 138003407790235)) (lf 70926889558109)) (node (node (lf 14161207443) (lf 102266795671606) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558553) (lf 7231754255613330292744) (lf 35737953558553) (lf 35737953558553)) (lf 16443580645) (lf 3318163)) (node (node (lf 7969714099905612644488) (lf 136354072559706) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1441222253865320480) (lf 8117234002149041668108) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 16980484269) (lf 3260741))) (node (node (node (lf 9463472261) (lf 1179664) (lf 9463472261) (lf 9463472261)) (node (lf 3691372583) (lf 1099000914557960212) (lf 3691372583) (lf 3691372583)) (node (lf 119861130453138) (lf 7969822193439333613606) (lf 119861130453138) (lf 119861130453138)) (lf 66528440393833)) (node (node (lf 95117487743109) (lf 123155772080156) (lf 95117487743109) (lf 95117487743109)) (node (lf 12953444497) (lf 1004423676336767044) (lf 12953444497) (lf 12953444497)) (node (lf 15101304989) (lf 8707908145663846449220) (lf 15101304989) (lf 15101304989)) (lf 16980484317)) (node (node (lf 86321931657349) (lf 123157785346106) (lf 86321931657349) (lf 86321931657349)) (node (lf 16711688377) (lf 6272640657369000624136) (lf 16711688377) (lf 16711688377)) (lf 16040911047) (lf 3277077)) (node (node (lf 14698111115) (lf 127556167467103) (lf 14698111115) (lf 14698111115)) (node (lf 1468229559387799623) (lf 7453250294686092181516) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 8855513644349823500462) (lf 3490135))) (node (node (node (lf 10134560903) (lf 94568200896536) (lf 10134560903) (lf 10134560903)) (node (lf 3825524745) (lf 990896932522786854) (lf 3825524745) (lf 3825524745)) (node (lf 9076798002144061571270) (lf 7231952432688632627242) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 141303956283577)) (node (node (lf 11745239183) (lf 8264961094718503436332) (lf 11745239183) (lf 11745239183)) (node (lf 1378164162030886930) (lf 1004421477716131914) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 12987084341976450695200) (lf 2023615)) (node (node (lf 12282159239) (lf 1687630) (lf 12282159239) (lf 12282159239)) (node (lf 138001260044443) (lf 8707664918298619166728) (lf 138001260044443) (lf 138001260044443)) (lf 136355080093924) (lf 3260709)) (node (node (lf 14832378013) (lf 1004413776705437704) (lf 14832378013) (lf 14832378013)) (node (lf 15772278987) (lf 8707745985290935238668) (lf 15772278987) (lf 15772278987)) (lf 17248952553) (lf 3342691))) (node (node (node (lf 79174032212100) (lf 136349643374616) (lf 79174032212100) (lf 79174032212100)) (node (lf 102816082649227) (lf 1044957720505810986) (lf 102816082649227) (lf 102816082649227)) (node (lf 123159866687640) (lf 8117513241818613563434) (lf 123159866687640) (lf 123159866687640)) (lf 8389615675)) (node (node (lf 9731940489) (lf 117659287601196) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 1062972122102333528) (lf 1499191) (lf 1499191)) (lf 1925351) (lf 17249050865)) (node (node (lf 101715094462613) (lf 123159932829786) (lf 101715094462613) (lf 101715094462613)) (node (lf 2072733) (lf 9002920909869565952008) (lf 2072733) (lf 2072733)) (lf 16846250187) (lf 3359035)) (node (node (lf 1269911) (lf 860288693293219852) (lf 1269911) (lf 1269911)) (node (lf 1810573) (lf 7453250299084138692628) (lf 1810573) (lf 1810573)) (lf 16846315699) (lf 3252619)))) (node (node (node (node (lf 1204363) (lf 7084252365015470014480) (lf 1204363) (lf 1204363)) (node (lf 10805813401) (lf 882810540257738772) (lf 10805813401) (lf 10805813401)) (node (lf 1974417) (lf 9003056024455457079316) (lf 1974417) (lf 1974417)) (lf 7986667575)) (node (node (lf 7453250302387237781643) (lf 8265006121918684200988) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142328850567594852366) (lf 1004423675531460664) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9224371956933029609626) (lf 7969939296925250109496) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 139105067245805)) (node (node (lf 7748434236364146507923) (lf 117659958689846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 8707493781512778776584) (lf 66524279136281) (lf 66524279136281)) (lf 16443547845) (lf 3326217)) (node (node (lf 7969822190145161560200) (lf 138553498501216) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1613893) (lf 6272640659568023879692) (lf 1613893) (lf 1613893)) (lf 7584210991) (lf 3162443))) (node (node (node (lf 13221601413) (lf 138548129792016) (lf 13221601413) (lf 13221601413)) (node (lf 56628003266567) (lf 1004400584578973734) (lf 56628003266567) (lf 56628003266567)) (node (lf 1761367) (lf 9002839861568947552294) (lf 1761367) (lf 1761367)) (lf 66528305946681)) (node (node (lf 11611119757) (lf 9298239962830412316700) (lf 11611119757) (lf 11611119757)) (node (lf 16174817453) (lf 1062972120760156228) (lf 16174817453) (lf 16174817453)) (node (lf 794719) (lf 8707908148962381332554) (lf 794719) (lf 794719)) (lf 974959)) (node (node (lf 1677910023) (lf 123158187999296) (lf 1677910023) (lf 1677910023)) (node (lf 1531963) (lf 8117315064743311228936) (lf 1531963) (lf 1531963)) (lf 15503777959) (lf 3424537)) (node (node (lf 15944730714125) (lf 1004384089891045384) (lf 15944730714125) (lf 15944730714125)) (node (lf 126458200178887) (lf 9002776796880513089548) (lf 126458200178887) (lf 126458200178887)) (lf 1657386792662171752) (lf 3490139))) (node (node (node (lf 13355835527) (lf 95667712540696) (lf 13355835527) (lf 13355835527)) (node (lf 860217) (lf 1062972118746890278) (lf 860217) (lf 860217)) (node (lf 9076798001593970114710) (lf 7969822195638356869162) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141303956185305)) (node (node (lf 13892706439) (lf 105564659515436) (lf 13892706439) (lf 13892706439)) (node (lf 16308986035) (lf 1062972121162809418) (lf 16308986035) (lf 16308986035)) (lf 17248821465) (lf 2105473)) (node (node (lf 1253401) (lf 136353267253326) (lf 1253401) (lf 1253401)) (node (lf 16980123835) (lf 7453313342881852227592) (lf 16980123835) (lf 16980123835)) (lf 7449976939) (lf 3162411)) (node (node (lf 8117288054694580748428) (lf 1004421473286946824) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1053962173398212746) (lf 8560235083095773691916) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 1990771) (lf 3309933))) (node (node (node (lf 1138699) (lf 119856968712216) (lf 1138699) (lf 1138699)) (node (lf 1053944578930204810) (lf 1004411580500721714) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 136354476007576) (lf 8560280135584721895466) (lf 136354476007576) (lf 136354476007576)) (lf 16980599019)) (node (node (lf 10805715081) (lf 138550008840236) (lf 10805715081) (lf 10805715081)) (node (lf 101717107859607) (lf 1044957723861254236) (lf 101717107859607) (lf 101717107859607)) (lf 1876069) (lf 17249018081)) (node (node (lf 119309428007063) (lf 138553498501216) (lf 119309428007063) (lf 119309428007063)) (node (lf 532543) (lf 9002983960264349253640) (lf 532543) (lf 532543)) (lf 1941613) (lf 3522875)) (node (node (lf 1237135) (lf 891817738975625228) (lf 1237135) (lf 1237135)) (node (lf 15906414733) (lf 6789203541226405904404) (lf 15906414733) (lf 15906414733)) (lf 13724936103172250681444) (lf 3506553)))) (node (node (node (node (lf 73733) (lf 8855139796094808195088) (lf 73733) (lf 73733)) (node (lf 10805780625) (lf 1004418175557320724) (lf 10805780625) (lf 10805780625)) (node (lf 50033618214931) (lf 7231889380094826070054) (lf 50033618214931) (lf 50033618214931)) (lf 16712130743)) (node (node (lf 80999653353768227677749252) (lf 123155772080156) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452267) (lf 1099000916973879352) (lf 16040452267) (lf 16040452267)) (node (lf 53332555816989) (lf 9002983986652628320312) (lf 53332555816989) (lf 53332555816989)) (lf 16980599005)) (node (node (lf 10182728842672787832836) (lf 136351656640566) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8120639513) (lf 7231790284410349322248) (lf 8120639513) (lf 8120639513)) (lf 7986815079) (lf 3293453)) (node (node (lf 6107389979) (lf 9298239996915272777818) (lf 6107389979) (lf 6107389979)) (node (lf 178127595151364) (lf 7748380185467472363532) (lf 178127595151364) (lf 178127595151364)) (lf 16175194343) (lf 3342667))) (node (node (node (lf 2617319431) (lf 136349106503696) (lf 2617319431) (lf 2617319431)) (node (lf 100067236438150) (lf 1004410480183771174) (lf 100067236438150) (lf 100067236438150)) (node (lf 103367511432038939215052822) (lf 8560199068592405823526) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 136905775554793)) (node (node (lf 3154255887) (lf 95669054717996) (lf 3154255887) (lf 3154255887)) (node (lf 1080969475363537040) (lf 1004421477447696454) (lf 1080969475363537040) (lf 1080969475363537040)) (lf 1843423) (lf 2105583)) (node (node (lf 5838659591) (lf 117660629778496) (lf 5838659591) (lf 5838659591)) (node (lf 12550824107) (lf 6789167505832317108232) (lf 12550824107) (lf 12550824107)) (lf 8121032807) (lf 3522845)) (node (node (lf 10478164982626875817996) (lf 1004396184519131144) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1035945575865442438) (lf 7453313345080875483148) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 132507192107241) (lf 3408225))) (node (node (node (lf 7305658333200028598407) (lf 105563317338136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400875) (lf 882810541734133802) (lf 1400875) (lf 1400875)) (node (lf 66526426882073) (lf 9002839863767970807850) (lf 66526426882073) (lf 66526426882073)) (lf 9445854497302812360920)) (node (node (lf 1224988445433233416) (lf 117659287601196) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16443187379) (lf 1044950575089516626) (lf 16443187379) (lf 16443187379)) (lf 942181) (lf 8658067521)) (node (node (lf 48929945329673) (lf 1835104) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581229) (lf 8560117987306438590472) (lf 1581229) (lf 1581229)) (lf 7449960523) (lf 3359023)) (node (node (lf 188431) (lf 1062972116733624328) (lf 188431) (lf 188431)) (node (lf 1663117) (lf 8707854071681992327180) (lf 1663117) (lf 1663117)) (lf 7718199347) (lf 3457393))) (node (node (node (lf 5033271307) (lf 138548666662936) (lf 5033271307) (lf 5033271307)) (node (lf 7315234859) (lf 1004423675128807474) (lf 7315234859) (lf 7315234859)) (node (lf 67626206978123) (lf 9003074050948594499626) (lf 67626206978123) (lf 67626206978123)) (lf 16846315707)) (node (node (lf 1812111379) (lf 105564793733166) (lf 1812111379) (lf 1812111379)) (node (lf 135801968320663) (lf 1062977070374420584) (lf 135801968320663) (lf 135801968320663)) (lf 860261) (lf 9482761497348356702400)) (node (node (lf 101715094446217) (lf 123159127523406) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581247) (lf 8707908112678497615880) (lf 1581247) (lf 1581247)) (lf 13429788193594314408036) (lf 3440961)) (node (node (lf 1826959) (lf 1004418175020449804) (lf 1826959) (lf 1826959)) (node (lf 43435743043599) (lf 8117396136133673811988) (lf 43435743043599) (lf 43435743043599)) (lf 1675407239156768868) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p24274 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4542184d8d806a0a1c03a4d8b83ca07bc0c6475d8ef21d726c4c1ed03f606326c3c10b086536166be8d809b07130c25f84709b0301441224d7f8982130c2164d7d8a6a14c436a4d7b842e06326bcc10b086135de42c830d10bd35d610f81949ae700c40c080709ae314ac1dd4cdd8a5a09023afc5bb19ba1d7a6b7c0bf053135b62b9809504ed169e2d585a709e935ae03e826c9ad3117c6b3c45d12e935966b2816302be2e226b2cbc302ba2e326b1cb3f17da057c62b4d618d861aec3334d5f8db61a4a6aec0270741356e0f281ef031d0e8628183a08f231eec3c84d5983ca07bc0ca4d57820600a467d8d5599e60492398c7bb0e6117462e885c30da9354e18f85fa9aa31e4c399c7790e65353e27784f10d0d353627584ed0d0d331e29b8cc69a97165c2be85b89a931b7c1c64d47896e1b9c2674d458a0a157403e8d1504d6350e66c87489a831d9c39646758cea1bb436a4d3f898a130c1df4d3d82c6057c5fc4d398c8e196436a4d3782be0492698c08504d51d9e3fd8766996309541258c28832f14242828cb08327064c0f381969a5f045421a470f8e1e1e2a65fc377197d34b6010839c9a0f117443f4c9f86ee1b9c64f8d070ef63496403875e9a471efc39dc8010e7534861108d1d8292065233ac6770cea13d268dc50f0ca6152a685c19d090934262cb85ba9a0f165c117829899f312dc10a8cbf099e338e3c187c58f8e1f1264fc37b061a32fa64cc0350212006264bc14704420c9c0ca4c918ce6067c19d468387021a0c2ce86d497fb139c64c85828f2f0404093474b8a4a01241d947158e961c3e3fe87148cd303c403740e789ee039c64d8511190e00b4387822b01ce326c2868c9d0a22321c68d8bc309d62a4c54a827b04fe34243348d3118ae30bc13a834504960a745ad802f01da34b40778201199201aa387c0e719361d4438787910a223482073c0e70eaf09645ad466989d609ec13f8d0919c6315a332c6690d7a1992385c6ef0d611c0e3ea874c81ef1a442c140e781ce03dc6438515193a34243cb8c91011a2f0c0128d1d0e921c0c3ab870b1a4d1e5e07380f71a0e321a07bcd23193e2ff42ec8c9709ca039c03b801709ee13b41cc87890e061e5c07b8bc3011a32441e48479086503de1cb8d230a7603dc28c4bfd97fa327428a8c8701ce01dc00b801309ee13a454a83990f121c0c3cb87cb01ee2f0c046808b1922315c2b084e707920f1c291847907f630bc2908c8f077e13b42748245086633e207bc4f701ce145464383990f221c3c3a88d2f0026342c6488d370f121c0c3ab8077002613a413e8561049a09ac07b8c2e9a17025462b827d04552ff62bb80e71a4614ec28c8d0717f932663e987fb0f952ff607384f7192202345e1824d185e1c2c3ab87030e923452385c0e71922025462b855d1a1201dc00984e904d603de14a824281cf349c6918c9f1a4a039c6438033003234f407b8bfd0052145464e84f709d2342c1218c57052a157413f822b0e921d3c381870b0eae1fa41358d3b010a34e464c4d3d8bb2176c64b8115190134ee34885fc9a730f846484d3189d609ec13f8d3081ef34942748a93152a09346178243054203da68ac0251a291cbe2ad858081cf00b46928d23193e039c017803117862ff467f87910e1e1d4467d827d1a6d039e0168d2509ee00641d0878f0f221c2c387872f0ea2039c69bcd0b18ad039e016822b04f603f45498a9504fa2f0c07380ef17fa02e40da81269a6b157414085809a67085c0c84d3184ee315a073c0ed03a2042407380b89a5f14540168c869a5b013c026800d01da0d141004d2b8f1a1f563f787d49a5316c415e40ed839a03b405c4d2580a2349a691cd230a2e321c01684f71a4a08aa686cd0d0ead03de01880f69a4b34942898c9d09d609ec13f8c5704ea0a6c693c24d185d342e274824d1a15349628b8c87005a13dc1ce8513193a342403b801309d21e243818757049a30bc121829b052a335c62b40f7803204240bc80f700d9348e3a8870f0f22145c690cc87005a13dc1ce4d1f8e161fa42fe4d1d89ee08aa68dc283004a13dc11584f71a331d4468bc70f0f220e8268ac2830455344e31481530609344607c806e9a1f1e5c686c7fb0f11342e617829b0485342613f828318ae022c5e14d078a2a32742ad8517193e13dc2768077002e0fac5e1828307ce32643488ce70fa61c0c3cb83c908f211ec2198c969a0b06ec0524d038026003c0374d0182f205b41004cff8a0e00ac1d04cfd8206049a67dc509045533e6314815308a533de2ec8103084d33d60938cf38e9e33c63ed872e99df18fc32586d499db04ec30781690c7a1ce43e387f680eb022c05c407380ea00340394ceb8c8a195c36a4ce980b20912673c55b0b0533960458ce3853609d2084c109020e0802670c4c50b5a102a66fc1470646063266ec8070fb9336e3fd87968f2b1c0c3ca4cd98ff61d5a66bc55d04d51f460a482008f531c2c3d447058e0a1f423b4c70b0ed133562c187970ff61f4a669c6db0b7533462e9854c8f3b1c3c3ce47598fde1d62667c7c30e4f1f843934ccd843202b40eb414d829a054400c4ccb829e052c00c4cc9828a050c00c4cc780ba09121c7c377071d0a961528270907f20fc41e845b1071331610b81470329330e02a80590401330600f8029004a2c1a65fc2150719) (q (ReplayFast.packedGroup 6 0x43c1004e65806601c2731c6e3041e118470b4e6189420f2272fc32d03190f4e0d383d3092d0f4606983d09cbb0cf46f6c7710ef91f7610a8dec8aa71d1c3ee45518aa213a42a94e279c4e333c070415b842612dc07187230e4e1c443e1815b09a1396e01780b89cb315c413b4e578412389a728ce51037939560a984549ca7052422a4d4b899a352c3494d6f8dba35ba728c73d0ee9393e64887710ec11ff62be87fc9c9b00d405c4e4b81461c843c94e498e0a1e2a723c031009e0062722c18308e1390e027806a9c831cdc3bf838c9c7f14cc1de4e3d8e7606fa3d6c7ad0f8138ee1c781bf1c731cf43c14e378b620b0271ac7690e1138ce0d081a30031370e10082fb054d1e863d087dd8fba16e20b5c4d11b8605aa718c7210fb138be31086d48bd717ac36a4e2d8f061f142684379840a0de47134e2b817e0382714c6cb054d389e25186dd099d38963e187df0e4e1ef469280bf0b2e34243f7825301c5388e0cd866f067938862b482729c3f145c1d247d189861f4234ac6df071e1a5470ec7db0ef9386e097812b00311f2e3e587ad087d386610a8d3a9bb7376c2dc4e1789a2370c0b44e15999e1342709cd250e4537660fb818c900b088c26d4739871a1ce40b444038192100a30ac4a3015d166610384a31a7502be104809d1a8e37643e181dd0e4e0382054c0af015200621bcc66f03360de425186dd041212dc3de87bf0ede1cec3ed833d067606f40df86950d26201403e855d0bb604042c087d319b21d9c273826b059a18542cc87469c23051c18244018b2a1002707c38f1bde0382706c7e50b711d0e39d874297632ec41418c749c1707a40fb818e9c13051c1834e078a5a381602882429adf35bc2674e03831601ca700c13b02d137fe36f838e9bfb069c24b4dfb8a6e0ef26fcc19d094219b42424df78182165407182590b7537c628282831bd7345438185829bb308246f543d187a2025a3fec6db1be2351a14bc66f0ffa165c13087dd1a4a1dbc6ec82968d670f342dec1b10d0a125a2dbc5bd0d6616da6fac2071be537c63df87c30fb61f7c6f84df38dd20e3a6f8c6950d6a16e26f7c7290f0537b6375838e9bd7351c6f4cd23037d379e3e287629a771bac69d4401818210026f2c72701c5378e287854e9bc31f7c2dd4ddf833606fa6eec38f0fcb1e143f24ddb8fc6134239cc7390f0537660ee833c9baf013c0374dd58b2a16ea6e9c4cf0fc71f143f14dd181f201ca6e7c59b053137362968d809b97038c39585ba9b931ea43c74d9d83ee06526b7c6951a971f6c3df4d49999e038a6a2c0b103ad34ee1c787830f8a133a69bc065013a0392027c04d009e0802386c70d0e8134c6286854a9a17078c3e64cf981c216e4395c72b0fc933b6009806a901b141c6df480b8a1a3672404c0c101c5201e3bb87c8900b1a4c28086949003117c67647ff803a34da3fec6db1a951fee2808d3a81ef140407b47f586ee33e2065c4c101951fbe1be8d6e8fd30ddc6a447e1850635123e3c5611a611eee25c8d0a8f6f00a467d40ed805e03b23cbc02b0f2d1e1e0178668852f0df414b44cf896e133a179c37b05e50a661be8298871b0ddc1c6438b86ee0e2a1c4c3770711121625c8484880312f420047138f0e1c4a3c2c7870f091dde3c387768ecb1e1c3b2472b8f0e1caa0f1c7c703c51cf63e3873c8f471f1c3d147798f8e1eda394c7c70e511ce63e3873880171de400547538ef21d4a390c7790e411c5e3bc87168e1b1eec386471f8f761c7a3efc7e10fbd1eb63fa87ac8fb720043ff47b390021eca3b8c8010ee11d1e40387468e23201c38847a1900e1e823b7c8070edd1f3e3ed87e88f331fbc3cc471b8fde1c6a3d8c7fd0f61139e3fd84e68e031fec38047a58ff61e9235cc80d0d711f3640586b88f97202435c4747900a1ae2273c7cb09cd1d163e784e68e831f3427341e38e8a078a389c74703c51c463a081e280971c4c025400b8e22002a386c70d00151c26384800a8e0f1c1c00547018e02002a19dc37906750cf61bc833c890712e4241443b897610ea21ec4bb087910fe25d843e880712f420144cd896e1332264c4b70991132e25b84ca9b5b08546d64d478426351a65fc6eb197d34be2f88d2e9a2b141468a4c9186f232426e3c51107490a9e1c282a688171314205449189821242181c38306050c1e1c1830686130e0c184435187020d42152c08f0549115e261845688ab130c22a44538986114a182c3830609113e261844e88a3130c22844db897e136a24cc4c10931125626084948927130424944978982125a6d7c32b1b5d344e1c18d129b8b20043ff86929b871f0439bc7f50e6d1d0e3a181e28eab1fd43aa47af8f8e1eba3b6c7f50ed9370602a82009b7f17ec6dec39f1b771e443f54db98202364a6dbc29d011e09d26dac7310fd536ce29a852d0cc136c602e8537077d034606a80d1003136be1c1861f028e0c126d6c4b70dd613326bbcdad063235da6d6c85f062624426d5c2071b53066c0de40cb835e032c1004da78a1a153a39fc2090f9206f43c3873e9b4b087c0c644d1896e13426d1c0330749368626184bf08d9367e296854e8b3b167c2ce84f486030e0c0a383008fe71fd43f94d9d8a5a152a6cdc051006201aa6ccc29b04e5365e15185c30575365635e86c30d61364e01581251b2335441cf4d8f8be2) (ReplayFast.packedGroup 6 0x2b4e50683e91d491d7e506827915fa276c00f822b141a1d443c88d2d07d22ac213cca0d140e276c00f850505063afc13c8ad300fe34543a487510e9a336c38f87910faa0f24052858309422bd41f3839d156109e65068ebf140e0a0c28289db003e09e45368d1500fa1d243a8874d19b21c7c3ea826b014616042c185970db61d7c3f74ebf8aba156c536827915a53af612084e9047e00341d24c9f8192327a75dc5e508612a8e03e807f14be09e45514d0d9a1a0e72755c38107060e144f4c27313d209c2752c4ff0a162ac2749c2910b9a0aea730c79314b31d4c68a4a55870a0dfc07a8a53851e0ae2527c07d0145291e74389c894873a1c4de427987020e142b9809504f1283650682c8947b13ec2ed8ec2947314245804a0d87060e1466e49e989de004c12349238a0a08ac3818ce685930b2451e8923149e28344f4802514721d243a8874d19b61c7c3ea83e907b2295452185051d4a0a0c673807f1cc2029251cca0d13d20b2451e8d1507d22952506c2c907d628f23b1c27b05710c3e07a82be859300b4285830f141a0b241cf878f0f9e0b9c1758a3914b20c6c3b185fa9247248c24d830f05920f9c1f683ef07b628f452a89e91486142c0168ea51a2a01fc3a487510e9a336c38f87d5079202942c1819d040e37fc51ace39037928c6016850b1d7d26e607c806c923f014c1de4913810a15841e4431d80fe029218bc4d308dd0c3e523802905920e0c18b8a4f14621d243a8874f0ece1cc43e78127024a244c51a8a5905d228e4187831d123e18244dc4a358592081c3b185fd0bf61b7c18e838d14721dfc16d876d146a39c416649b994a626e44898029062e293c51887510f22368c1cf8a3c94a700a45238317149e3aac5184913862e244c5274a31924600a411589138a1614144898a3c92470e041bf827b124628c413f827d14aa27a435781d506e50c5e1c2837f14a6296418b87b704f6248c518827f04fa0ae415d8a5513d217240778e92862f294c52c87630a12291c01487510e9e1cc43e783169d571d44398812502ba3aaa757c5c90aa1294e52989b904aa3aae1748a3894a700a41c2837f1d2228f42858a530ea208ac13d8923146209f415c80ef13d1294e28580291a2d0b261648a5309fe3abc75e802904561d443c88ebb14b23aac1cf8e9114793aee75d8a4f0592294c27f8eaf1d7a00a4115874f0f9e1d443988a470ec60c5e3fd8a55024e17f434483169d773b0475d4ec38c6617ea760c2c914a613fc7578ebd00523afe68c822a9d7b283417382c914a6095c51c4eaf924628c413e89e904f60e141bf8eaf1d570b24749ca5304b226e2164c38506fe0b2413d8923146209fc75c8a54924709ec7568ea91d250c5e0da838106fe06ec4f4829306e50b2618b82c892270fcc52a43178a0a295428583e914790b267558a59062e0e041c1837f1246244c16482e31469292e2f2860a8bef143c328860b09e2153a18bceab14b217dc014822b0ea21cc43a48767148e0dfc09282e905c628e451a8161059a292c18b8651128d3aae2fb802904561d3c3e787510e62291c1c1837f0ec63af452787fb024e3aac52a81bb118e0a4c4f44ebd8bee00a411587510f2233fc75dc3e714791d8e2ed87631469291e0818101148e37ac51a4eab8bf600a40928eab062e28e2755c02907060dfc2fd81250c5a055c19a4deb87020e0c3f6c1150be20b623b1c3810706175c2ec82d9022a291a2fbc5f70ec60a3c4f44763941a17dc13d8eab14aa3a941758a590a120b8451a8d151bd61d3434887d50b021d8c1428a308ec734543a8871f0e923364012827b0fc235ac03e8ea70672165c05182050fde06f439e87628bef28347558a5505d6296428487ed0bee27a41418dea8bef283401a85f68fdb0bac52c838106fe1a24348837303a6293a2fbca0d1d5629541708a3505d629642ed850905ce28e41c0838306fe0744756837314621a2413f88c7062a17dc3f687531b8e08ac0168a3c9d570e141bf8eab04f63ae62e482ba9d573ae41708a3505d629642ed850904561d3c3e785fb05ce28e41c1837f05223aaa75cc025005a27a41fb8a3c9d6f00e46e34deb9bd63a962ae8ea514613ad675180a29d670a247544eb1870a0dfc74447658eca1ae2757c0ef05713ab61c083851d413aae18a88c69d530e041c28e209aa7176c0808ea9059a1dac3b387310fce354c0924ea986260c540928db50bf53a9e03e80a49d4b0e041c285550ab609e404a8a429d471c6c3a64ea1811609c274fc52100820eca74ec4411af13a6e2ef810508493a661158e978bf63a563e7874e9d27295414189e89d23145c6d14e8f8bb617ea71bc0dd1c6d3a362888da29d170e141bf80f91d13174c1604d878bca361a743c383070a383e028823e8bdf084470745eb8bde17aa742c149031d1c3e387839a892b06c434284949a971b746a54e838dee198a10ec6f7043937be6f7838c9d03066c337833a9cff189c184421d843a136a73ec6eb1cf7084c2684e798c2e05041794e7784c2388a73ac7530e8932660458c989ce72d840af8c029bd308240ce849f1bd21332733c3171ccd39c618b81390c220bca737c86b1ad335a44b44e6d9ada12640488e6b835600626eac5411ba939a60a984569c2f083c70b496d9cd225b423088689cd3116c22e886e9ccf04e4731410f8226))) (q (ReplayFast.packedGroup 6 0x12fc26184611ad101c6028807092032404504825713e2093412c89eb13662d4602889b9806205fc4dc4b4b805a36fa4f6c10b086924064808a03141213f44f3802b073e1e3c3e78b4b1416095c4f88a3d05b627b25a5ca0904ae0ba44f8490192022822590c4c309822c82593c1011b26055c6c14b238bca35fa590c10b085d27e63168470920313f4016825713e209644d98391031624024eac6af137b074c259490185ce0ba416d89e7141627b408085db073e36fc3c4862d0ece0cd417782cc8fa727e46d889ea8f77014c1dc4771893a22b23afc55b0a0626f22eec5dd0cde0b3a25dc05d1bf50f8637a8666875b04042ed81251a820b3a11bc33704ed04fe03f875e818b0a0c3db404b89ce01f466c8d6b04d61e943808427084a04fc0628237075a32443b8804a879709f45a443bf80fe040c0dd847b024e1cb466d87a507920ea6272842681ef00cc1d480f70206006c00783bf0bbe2d4425d83e107962dba25dc27b050609f45c18b4b0ad239a21f0c3a9006603dc1f081bb0f750f8603f83a90066006c1df84e5014a1c6466d83c908f61eea1dfc03307520f845b780f70206006c25d828317060fcc5be81bb08f60efc09344bb80660ea41f08b6f00fe03dc081801b07ce2df40dd847b097602923ddc3e716f912ee21387a50e310f8601983a901ee040c00d83cb87c60f845c18b7d037633d468a43a987d20ea21dfc4270f4a1cb21d4c0f70752146c2ec81030066006c28483bf1202345445f87490ea21d3c3d284e70e621f3c21284270aae156c2ac8cfd0ff617f42fd84bb0f761a3422f860f0ef227543e643bf8a12040c019801b001e00341e583bf16fe14b42958b3b16d20124384807f07b22db21d4c0f7074600cc00d800f001a0ea41e58cd116fd0efe2ec81030f9e33c43d485fb024a1094316845f02ae10dc1df43cb8a1217640818e3b0e921d443a787a50e621f3c21281250bf63b0c21b81570c5a0efe2398b74875303dc2ec81030066006c28089011a2a22fc3a4874f0f4a1f3c21287fb0bf6117c1f38b7081ef00e40198b2d07d22cac019803905061764284800d07b20f9c5918b2700fe156c34880f708f62ff43e9851b0751001e212800707650ea666d87a509ce0f2c21083fb075210dc1df8b209cd30cfc13b4e3b8f6e09ec13e824d16922cec14d8dc984ea13bc1214d5582ae11c266ac07f01452bd61428274940f06240bb8200939301fc2ad83c6934b15741408d6a921b0bd412248fd824a17ec212815711f924062ec81030506355c3db81570e921d3c3d287cf084a17ec47ec4370c5a11ca45fcd551a291eae3d588898e66049242dc6291cd10ce603f855b19aa0f1a149c025003e2c3a132cdc9073d098650382611556098e0598249049a092c5448ab1134a2722130c9f315a6297c0418a73142e0404059838506fe2bd442d82611d8224041748ab904c609ec149836b06da1edc55a8889121a1d2410386910ece0ce2131c509070a0e0447e8029016622fc13282631c753b06130822f016509865698a5f051e098257ac5db15720ba442dc459142e02cc0fc81eb07062a240c882f110b5281e57a8a0690b7058442d4a07816609341258a071d1626c271dc233046a1c3271ccdff1a331c443bd4d1781de01b2487c2071c7523e613f855d0b050c3e1c2837f051e174c1874339859a0b3c1788339037e38e43f4426187020e0c1c2890f11f209844654af58a1600b4242c0b3070a0dfc1478d190456093424248bb820a22ea54cc50b005a08aa4dac27f146122ee2ef8426890b121415c47f98f0a1fe2040c22f1175010e0408043001526be279860a900311ec213476b9a2e1daa3b1c7010e59020e041850b0a123b02041c37505c229b4400802d1bd602cc1c2837f136a3ac44d78adf153209240418762953302cc58082df14a7092454c47638ec61eda4f0c55d0b01277627884ed0a9d26f61cf8d2b0b0126d67588a26900302cc124837505c229b440049a587060dfc0c5865d06692006059824b1002279407789b49003200416d89ee900302cc125880101de271416f89e0900302cc125802d1bd6121411580ef134a020c4e8448584f63ab4059824b070a0dfc07782bb13b626f42e4827f13b90dd605981e393e6294c1258af48107176408180b306ea1d243a8874f0f4a1cc43e78425084e33f409285fb0bfa117c307813b0cda12840ce82030db218f440087f7007e1de40f1870101061212760c0b315720b7c755c24915112bd607789c894a70e141bf8a5295a70a1c7564a6d849a02ca523c2e1142d290e1c2837f05811d7e23d83c885931c0c2c040b3859202cc1c183851d7902ce1648ad3016629b43af82c904f63aac13e8a42941b27cc13e8a5e816702cc12c8a0d016613fc1158a0d016613fc3a88791073a291c1644ad385922b4c5368a4695a72b4c50680b309fe08ac05984ff1a312b4e1648e87059209ec7558a6d137a09fc1f889dc94db09640594a0d85923a1c00f8025005a27241f589b08ebf3a1c4d840b385923a1c059427982c20492059ca0d04f202cc1f88afc8167283416480b304f609fc53640b3941a276c13c875f15a62ac4696878d0faa3afc1c2837f0b0216c416080b305752b4e1f582788ebf2834752850507ee2bf213cca0d04f22bf45698a0d140e1d7c50682c904f609f4536ceab14d9) (q (ReplayFast.packedGroup 6 0xe7c3c48cdb15b222ec3ca86cd0d82197c3a28639153e28a447884f114b2139c5418a5b16a209644f14a83897e13043a5860f08b60f0c4b74a59898613141db8ac894532bcc25f84c309822626572847b131a116c4c1497d8986131452d8db115911d163a28ad916421304572847b131d23c626184c113d922ee26184c109ca175c09f89ed15c91d1601384fd097e13041cf878f0f9e263c4ca849d0bfd002e3d3800a883f03e420d400b804a2bec5908add0bb2000452c84fb15a201fc36084c30d9a130445d8af90ab61c6c32f8ae90c6626244c7841f08721d14514800a8e371b04366871b08e122ee45d83e9155d22ee5908add0bb2296427d8ad100fe0e7c3c487a509ce23c445d82e114fd23c65908add0986131447883c312f9296626184c50a4614845288db1158128a65148ac08f4f0bac3d348f1883e1c045148ac10872010457488f113b128a601e84c3098a0ee2504ccdb13231e241ce48f1897e130c0c0846e9113062c6c14839804e0294390879307391fde2b485908fe312fc4af47b98536091a3d3cb23013207b40fa84c1144a28740eb8a1f08f61e9c4568a1d144a2c8c50f847b097e13044c684a313221aac1418a2a8f6b145c6d18ac508e11e9e23d84c111e20a44515855b027e29643cf479989fe0094115477788f622ea3a3c5cd0b211c4e5b784bf0986359c4c4460f809214941d840018002055c25f84c308de256c4af845d15d517762ec8db519f90eb6307863d0fee1fc43d7874707fa10fa090c2811d4d031e2ec880c8087176c39985070f2e04042fe85fb040606742ee82cf059a128424181390f6a1ee43b687770e2639c40218e22800320e456a83ad0ab6031c559812115ee2824570847b00021e6458185d9084e002400183c91a1e0e823ccca0915c2048457b883915aa11ec0638ab3075a000445d8a8311120b9451440018ab61e9c3d487990f1e0f2400083a09113031c5598a0915c20eb40158103111128261d680c71566130c2608d2f15062c84514802b0202222644483a090e7014c69f4121897e130468284b3036a031c55983ef1412009c1d684c307421e4c39981d3145221cc0908ae101fa10ba682c0c715660fbc504802710722b541d685030ab61a241d0878d0faa0a0c2c140c787ce0f1457080c716060eb42bb883915aa1b1c36084c115ee1ac423d8aff8d2226421e2c4c3098210bc6bf801109da0e92063cd6b0a2e031c1e28aeb1b4629bc562cd890caa3682537c51710fd0f1628b80c7078a07ec0f6845908722b1438e818f10ff00e41d2471d898613143dd46379a3e1e3a1d6c3ad14120fc457f43ad95fe20e456a83ad07da2bdc5918a9b15c10fce04c81ed03ea130408c81bb03ae11ec45643ad95fe2c0c1d68af70c6e0fcc5598509004a0e7c2848b2115c2176425f84c10f1e1f3c43f85fc8e37060c3308da08c6f2c0c51480230e362b8438e8cf10f1e33fc31b471d8206008c25f84c1024206d435784b28e37130c260842f01fa0fcc0928ab319e21e3c67f463787e62aca1d6c83915aa01fc57f871b14de18dc1d68dfb145206ec052871d19e234126fdc637075a20e456a84c1051a2c84570847b11e118de01383e915650eb658183ad0c6e20e456a8a9b88f60efe260895c875b09ec24d809910722b5426181ed03ea130451481d7037614241df812915c21cc469787eb1506176c1d68d530bfa0cdc54d868919f70e441b9471b960609f441c8ad5004a1c6c3a68cfa9a0b008c0dd81288e37158403f871b0f3204fc5708b211452008c682488991121e4a41cc83907be28226a8c71f0ea234526a0c4c1098a02542b983d690730f7457f8839137b39846ae48738046040c6a88d5c90c31a2425947e9802602e2063c0c715d611c625f84c308dd031e0638dfb10e617cc25f84590d821b342388667061621e43f4839110c121fe34489bc90e71164763463796422b82063cd4110fe12c431b8a291d862bfc24d84bf098a0f6c1f783e715aa2824559855b004601fc281839f10f2211c43987930f1a1c843ea8ce70afe02bc2ca8e1c8187030c06387008c6f21fc23886070c6d11c61e284bf098611c47628aea8c6f1b0425f84c30d9a2c0c1738a9b0cc211c4575863710f93b1e1e286c1097e1b34575865f1d8b21f422d88789d870fb46a04ec1898613046974db59b6a17f271dc2e90d6137ee26088769a832bdc6a08de1897e130443b8879093e211a6a0caf709820dbc43b84bf10f2127443f483987b22aca356c4bf0982074c35684b2878b20e41e28ab307ce20e626084c3130612fc4c286c70d8207b40fa8af71bf6127c6f088ab10722b5423d8ae11afe2c842f281d707e21ac241ccaf7098613044c184bf130a127c4558dfb1bc20f7c1ee8a0915fe0dc414188ee878b0f141ed8ad4878b126c26084c3130612fc4c284c512fa0f1441c89870b2a0fb41f78aff1412357401387930e42350470ec6e70142082467accf5099d20e62d884c3093612fc4c2841707da0fbc41c8aff1412009c3af809d1c3222ac1b0893e9bf7130c260849d13053786261898a9aa3354409047b18f621e2a386c1030bb21c326b5cb2315c135a637485950422351e5c1838c9a831b9c6a38cf58fc616ea648c39105852ff6374838a970737843c04b7d81ba106a3f4c2150dd619b424e87e916e338743494b6f8c5a) (ReplayFast.packedGroup 6 0x1440fd86cd058a14fc1828244846f1d9c27382cf0aaa08da29fc87314823604702855f09fe0a5452080510536298c29f87870e8514fe014827d00fa08ac3a48cd90ece09ac272853e8abf290429d800b04a6157c3a147a790e61f9a389c15f0c6b063c433451d898613143e644dd8a42148c28d87a90e2623c426e851d0f4e290443084e3831618d226ec7af0a42148c38988f10f52137426184c509c625f432a887d1b621f4c16f8a3690fb1ebc26e87a90a42148c38988f109c625f432a87d305be29da3e9cb2711e114fe17782f514ee040416644e38f5e00ac26e84e30a7d1ebe29085230e2623c43d484dd09c614ec1298183005a25f429fc53f1b7d1c4e38985210a461f4c4be863308b21b3429d86c10cbe1ea43d7825310fa05fc430c2590f391ebe38985210a461f4c4be863308b21b3429d86c10cbe1ea428d811910fa07ec0f6818f06461eba389c6cd08b214ec36087d30cbe1c4a3f3ca4100a224323ebc02902491f4e17487a88f9b29dc6d88a368f970b9412947af8e3a360452047a98a4614843a2c2570e891e9e26184c5076d1e7626184c5139a36c44dd4745898613145468db114751d0e26184c50fa51d06126825913751c6e0458274830719540c1410580160fc4082463580a239922afc17f01de366a129c00b13ce094c28fc3f11455094e31a8253145e157c000851f09fe1d043c8871b14321cd6016839c8e37002c1f589e684a7000412b82528e2f1304262808d07ad18d62ad855d143a3504508463187d628622afc4c3098217642ed84e1943e34bc509442189c222da082c90107d227d2023ce490739002e0058001008e10842af8a2b020a09644ef41059a8204140128257049a2a7452b817f1b360374527871f0ea21e622afc55f0016000431883d9143118c601284ff0b0739841ce455f8016011c210855d1a820414012800109fe12fc26283d90abe16042d88d150ea21c7c5be8a4e8abf009427f87d70f22096412b824d073a160a270c99f093e268221dc391058110860058d4114223504000825714ba096412689bf16a228ca082c28304fa29c2023c3dd0017002c023843b084204142af855b00fe009400084f909c23452317c4391519138625f84c10ea21d3438f84e08b07272c5458b51147d157e173800104ae2a3a270c7d5014a160c23fc1b510c110f60da84b2820b041456b42dd80623442082c07f16422b8c000843d05ba2a140128799020a1d24380803d08fe26e44ef447f89861314020803f158e36c452b443d85d62a745908ae300022c1427d85d90c6a3a5c3cc4421808e000413e82e7084110ee023800b097e13044ea442183f61b3412b824d04b2297451d89c705c2014414d8305047d0f0e2b48276877f0854375838d19c636b2023c00b143a011c1f38a19004e000427e839d0f12336c1f68a2b13920ffc03f855b07921e343ea87930e2e1e5428f89a7093612fc25a84c1078606d40ce84b30d12339c2bf809d0b620efc07c89b70082019c1d9820302761d0c0de43c387da28ac50c8027000213f41ce87930e420a0c05243bf897e131420d43b1831611d2129c2e91429011e50d8001008e1c744db4047898a130c50d8db104a6283a005c099000207b40fa87a70016289450e81d7084213845178a25143202640f681f503ae11641df851f09f6009c1cf878f0f9e1e243ca89a7098612d4260847b08fe287c6978a130bb63a3c317863109ce157c1e187cd0f5e1c6c21d843d008e0ec238dc4bf098613144c0849f1151147e26184c50a4614845078db1143513865178a2500021b0425f86cd0982288c32f863309c2263a210ca2f08420002270c8a3093e25d2210c4fb078a287c2ec84e11436148421044e1898613141db851b0843147c1f4855b1455002e3d3800b0842138438d86c10d9a197c36386c1097e13044c78995093a266c1f486b089c3002c3d3842109c22c8438d84bf0986130439a898915e51cd600086c70d8213043198adb08f60fa43588aff15dd13860008ad909c2258c31a8633151e2b3c0c1c1831b05138636086cd0e36197a210c00b0f4e00043a28b21084213f401384e10e6a2b2c56c85d9073e1e2427384c3098a148c2908a451b622af239ac00109fa1e7412c87348f3b009c504813e8e6b2c844e9868b83023742270c00b0f4e1d142108027000213f459084e1073e1e3c3e782590d16274a0b4c73502d11a2e5908ae509ca1e72270c0010d16138412c89ce89c31e9c3458ad900161d14210800109ca1ea2003c4e509c2001a1d5c3ab0e011ea601384fd073e1e3c3e7879d897e130c0c089f90bf51e6e06082131c2a038a347c4bf098627e2345ca9b0015108600084bf09862a9455d84210c5a18d47228a8a8a3f04fc3ce87408a3b130c26285230a4228fc6d88aa088432aec5908aa9000213ec4d48459096a1f9c53a84210ac22984126825904ae28fc4e58a8b00a20bd414d823e884311ec2ec84fb027e1e6c3ce87cf0f521d042fa8421084e147428f85210d161a3c09e87ca8fcf17643bb87a50fce17ea3a2c00b0f4e000436086cd0cbe1d145528abb155a18cc45d847b16422aa245dc4c1131d1d1636687a70d82197c005800111761d1431a8633152a09340008a4d16a228a612c89d691e3130c2628a4d1b622afa45dc0011176148c290897c91770004579802709fa)))) (q (q (ReplayFast.packedGroup 6 0x298e25983f894c317c427a48f591ea214252ec2d51c21132e0d381d68307060c2654a5983de115a52bc6e309a1294e0a983088e7f1cfc2674a49865219820c1cd23030529161a98a4185b20bb251fc2091bbd06ae24b8491035610c251ec6e709a1132637384c8930f11744c341558212055247ac46111e928ee0888200946f054c1834a33803e009458b47b38f661df2515c65d0aa128a619f82ec94270ccc0394739841a1ce24f8c08913e127fe25486b0933327fc4cc4a1183620d42504c05d048525164a289b9132527fe43d84611325112602d8449077923c6478886693f7118443949f98dc6083c23084d08fd300343f449f1838a02e24f5c45f1c0127560c5817308a926e610a89b8939f003c67649cd85c2344a4ddc34504ed26e63758e2d197d26a600b80b8934f014c6b8499f8ec6049a4cac053077502960938009014926460808104931f004c13a49898342045a45fc025117d05ae107816a9303081469b497d9d0e3612038c0ef00e1157e289855e92cf009c1cf490d8a06339a480c2211cbd23c623089629177084c69d47358a161cd2454c28111510a4e016829287a712ac1e948b7840e37fa456c28719c922a603e8cd69003141c1cf47f58c5239523e6c5270a521b523e5c05b07711ed60f781e703ad1e9e25584328f1714bc1dd474780ae08023a2c0b3049a294a38bcd7d048a05146e04167841a059a382c2070422083440746398dd61fd231ac57d0db616e2113c2270dfa136a2f3c5e70c15177e04582768a3b1afc36286b088fb1bb432f43f3866206421d7c2090379060e10481be818703040618719014504162ed82cc800b060c0028b23020a0ebc5018adb07ce14ec0058ae907e60f6456743af800a2c8c1d7847d07ce2b7223ec3af020a001429d847d0232002c1f38a0488fb14ec002825302060f9c29d8253000a04141d78a0508fa05841748a9688fb008c45f8744875f147408280050a7611f421c849b098607b40fa85df1156075c08c800b075e11ec1ec89fa8bbf10e425f84c3075e127c4c2447d893604140028b2303060f140f681f50a7627fc005811903ae11f402885df02ae39922efc10503da126c0fa853b164627fc005811903ae060c0fd8de109bb0ba40c8447d823207ec0f6818f13a6057c6f043af8986130421c8982820b0fac002400782062002002c18309ba14ec3d384fd000a002c129810516420ebc0038a0315de2b6c53e802d0bbe11f4273899088fb15542ad8717159d001e1d7853b000a094c59081830f4e14ec00582530a3a0f140038b5109fa00b41ce87890f4a09644e989c1086b10e474d4423897e131407a841a875f14ec00287ca800f1b3429d86c10cce001c12b8a94800f130c26089630c722a444f8843907be0fbc4b38a8f08f62a5a002c005078a18d402887a7030613f408c81fb03da03e4039806f0322004400382df1b260eae081810114f101c61478e5a808b0c9c0c84007898613042f28434800b0f1431a84c30982055c00285e5086a0044038400582ae18d43d381830a3a13f4015839f0f161c143c487a50f2a33641e284dd0e8e2b6c081847d07560ebc1d98423084a001c2ca8005008a177c53e87cd140621f4534827d04d609b4727829888fb13742a1831f05d22a521d5c1830e8e2b6c08181570c6a1e9c1d584fd00560e7c3c483c515d2040c4d5815700c2046425f81ed03ea130426287cd01f2280c0eb81bb114e22b4457881b018611f4373815a875718d43d381830a3a13f4015839f0f12336c1e287cd14060f6c1f68acf15de272403f83aa8e8f12fc26187ae8c6b12fc26186350e8e1ebe4ad845d12bd1d1e0c18a288c6b04640c181ed03f618d20c1c74704ae060c08c87b50f4f095c1748a8a830714ec005825303061e9c4f8474784ae0ba429d87af13e2002c01184fd073e1e4c3a9878919b20f1412c89c700a21d1c68a8a9c90fb0a1414d833f1c0a13bc13947478a260a44355874709de159c2b48243151e297414a87c784fa1f1a3f3c5130ad2157a3d7c2570f5e0f14591825915221f9c4e947cd805e1f32439c6e31bd11ebe29d87af0306094c32a84bf0986355427e88618206364a3f3c02f03161f360288d168f5f095c3d3c3c504b2271c334c02f00a219a2389c29b04e11a3e30384b2878b14ec1e2825305ce1a3a1e2c7cd0f4e28fc27e8d93078a296c3898a4d02ae360c32a868f84ae28ea1e2c7a7147e00b427e839f0f1e1f3c1e28a490f9a1c4c52685d91b2617ec0ab868e875311ec1d4813e8f4f04643898a4d0f6a1c4c52686c1097e130c366853b08e211b41988660878b1c4c52683c5147e13f401683c5147e130c25f846d164635fc3168a5b0bae36fa389c1fb03da14ec22c87af147e1f9c08c87a70e2626ea3f3c00b07d627aa3d7c02d09fa1474261839f0f1e1f3c3d78a490fa710e44ad47af898613043d747cd898613040818101149234bc51b47af9a5e2c8c51b8a3d14b51e9e01984590d821b3429d8e1f0cbe1e9c4b147a98f6e350c3e347a794b618cc52643b1897e130c32a83b08e8b0fa457c4743802e0f5a38ec0f51b19147643080f90e3a2904028851d09de12fc26084c5083616c42e6806f158e003c00d802f00660f5c3a18aa1157a0a0c3af455f8d560a442c8453f83a2393228ec53f0a3a1e9c3a24279820609e229fc8731482) (q (ReplayFast.packedGroup 6 0x91a71dc537077538b631284549c530d1c72c4e2389de13ac2a74e1d8a123a6270ac0651089373e2f685e90da92a5631086d50bda115a2f1c52d048917862f185e10da906fe102809d037d2a4e0648dce8efb2a545498200837b06f439d877d0711383630d861909e937be1088dee9c03051c111861f1b5e0cac0c882e51d0537fe19885509bf70cac7044def9bde038a6f4c6e71cf5378637686b09bb71adc2dd4dd38c3a11526e1c3b7158a36f629986d49b5b1f342a44d8d8dee11ac26d412f825e04ac1c280d10402068c70d4d43882a0d846a14d559ada0a9a184ce290611350e209836b05850ee602b83b88ecb08441c7437d897a0df42cd87650531349e6f780e09a1f051c0c64cf389760a9a08fccf3023d26be28989af0b21335e278854898f7253c4b1882f12c224cc2a08d6898eb13a4277859098bb09dc1534c3780a601ba094c5650b210016002800082471ba4706838a800704a40018122984f14ac2a64be78a1a13bc2b28d390a952f6e1478c90933b26744d084a11169205e10588168807166c2014a5d8042200251bc62314b928263148a3687a714dc50440c38d020f4a03cc0790185246e1c28dc28b4316b42d082ba82a7054c237431592360c5418d89109763349c64d491b92360c3449d45bf8b7e36324b8c97312e2127c4504bab9a560e625d3c24d186d2e0e618824d19412df629385110a99264e4af896308b6256a428c85111e611744774987850609fc5d5496b98f62f821a5c091069604440d948818a4e16ba253c4a7132521ee28a8da28f1701445be403f81f200fa050c507073100260dd812700120282368cba7049a2f8a2dcc507005636f42ff403f8b8a00fa2dacbb112d516ae18d8880807f0db401f45319bb609641258c4289ef14c412044a7930e21ea112c6e71ba616e201fc41506c616d436286bf1706181c358849b007e238c70c88d4807f00fc1b185b501ea350c5ed8b97179100fe2da80f501ba1b2c687878b17060cbc1b7835d05b60b9c5f38225094e350c15d8bdb052a16ac2d680cf172e1b442698d550a9a13dc288803e97cf03d42da8b83065e1e2c687849b0616350c5ed8b9712f12e0e1b1878b17b60dbc2a8859317ce239c46a88e5110615045c1497991aa18e4471478b86c616d407a8d4317b625e446e46d18f16004c3684c2385be0c225edc29f05752f265e4825504922cea5e4cb61049630d238acbc904fa317201fccc104561d243a88cd90f2200fc38a88a912ce2d0238ac39f161d00fe1258c2317b600fc5c2815f0e29308e5d088a91845306e5b9824d16692f9e07a8b0b1a8636b25edc24b0fc22f9c60d815f020222fa5cbcb9716170a0c5854b978506092c5cb4ba58fc22d125d0c24b174125e61e589791567092c5d24979849609f4613496b98ea09f45ed4945928a311c1258b7e928b09641268b3a8b6b16d46c68d43167116d666b86bf0b6a1abc55945b58d96363466b8d5506de0d8c66b857705ce164c4a285b511e2087c7428933042a1f8c4b589788fc71f8c6f94ddd8fc60e2266bcd8d1a86335c59c4ce5842a377266bc36308b20dbc20a8577128b0c2c4a28331109233924a2c9450b2616d466b89b91bbb08244484ce58b2633944a24cd78b26335c2da47e38fca1f8a6edcb37049a2de26e0c24b174536fe12a824b186d36d600681349b632c241268b149b5b34fc125825904fa2e8a38ac01f00ce1c541154c3389fe32f259ccc330da6095c1248b388da71b4c5af4c3384aa09641258c3296fb14c412146d3849a2cc2368c6d30da2005402d8b7c9b37176c2fe4b2f968e09345974d938bb217f2672ccd719ca24da0c1c209030533963748ce51bba1f8a6c6c5271b0b14342a64d6b96b6092c6174d6788ee11b40a4845699eb1b9c67a45b5926e25d44b9889f040e15042da4d558c0e11f26a1c2a306c60aea69fc25904963092585c27f16152e5e13f8b9698f709f463d43cb87962c5a5d8c27f176134ee35f86cb1719301e603815d190d2e766648194807f010401f8b9c8be300ac40641158be2045258fc029163d34de01489229a2f09fc59f4abf84fe313a424c849157d343e36286bf1c752e0e3748b831be934160cd890e99db06340c9814908d92b561418ca4957f2b5455f4acf90ce2b3c4b14ce5841a081c42247e38dd216e2264c4c90fc616da66bc6e71bb51f7610a86eb09a2338c3ee4c3d8c0e19825c6c6070cc516d637485b50fca37ca5bec1b30401212656a820d040e2122241c66d033a128424148079cae201c7114b6f83de07dc04b8cc896a3119c0c84817841a080c40b4b2787de089a44ac49d1129045608a8432960704c46bd4aff86b22902036c02f00d92bde478895e95d700945c64ae38dd20e32570c10b02690336066805e95af010401f8c3c95ab0854104820f10852b3e22f895a9597127c4ae4ac78fea25b2562c52f076d2ace11284da929713a455948999132127c4a5496d92da39ba48bc13b0272245a55fc8630406225a55ec6e50dd225e249ac45b12692ace27585ae953b02240438200806f00dc05c49d58ada09d24cac99513a92a6e048820092d7116c4b54a8399922a0c00c4a8f802e04d2546c56d04e52a16293854c950704b40c64a5d8646297253bc4f109e616ba0a7c3050606053c12148f591ea23ca53ac5630b2129c6740819b1ca1) (ReplayFast.packedGroup 6 0x18742348452918b084c52b48c3828e33a2460cd91000522fe4108065109d22e63148a52890b08846874405880a38ea1fac5471c190f8e6e784328473174c2a841fd8a5a33420f1c61f1bf501de0f9807714f607ac05981f903fa0b6c4614077816607e40fe81eb03e601dc17388c280ef0fd4500807715da3acc533827d00fa12140258a21005202cc46282e915e21edc2848749047215841f18acc80ef22e41fa8a01144200a40598381070a3454282874903c6299c13982710aaa01dc462823905d22bc20f1c3f5140234543a487671442040405987e1118a0ba40f18af091730a441b5836d04f60fd45008a2100520e141bf8aed1a2a14143a8874d0e3e1f5445f8a6700fa278471b80a287eb12140258a21118223141748af10f6e1d3c3e788b90bb6121402587fb07ea2b9a462c0b303f207f40f581f3118709243be48c195a6299c242804b04fe22e61fb8aec890b121445c8aed1d66299c13e8a30890b00b42858485140122fe1c0837f050a0dca45cc9b514ce2b4c4de8a0084731d9c2ed810109ce1c0411c8104915b130c71747ff8bd60b623f9c2a1048507661a082d881cb00c472440df81be0764072463d8dc21dfc3c087f30fbe376c31e47d783d607e40c747978dbe0674250890e8f1737d40cd8e5c8ed7090411f84ef131d1c76138808f15351c4e70980e28db30c8450444198652187c3334375822a216a163c20d1c81098e365878b060d05560aa820084c3142c27f8c8a813f00941158ea3013d08ce27784eb0a9108c63fa83d31411052e1c1814b1476020e30f83048103261c632827d179d012e0598081050a0a3c1488a5f13e62ad468a87e10e921d9c0418ab90096092454482e7142e04040f1c22f0209012e0418ab901020a3c4f98291156a34543a48505050a297c2ae802504f602cc1c0838314e61fb436c8aa70bb2092c025408381660ba4755408186ea02cc0f1838506fe00940408d1504562ad475c8ea48103020c539808102021c4c50b40818e920094551838301020e1445c80b304621c02040c08314e6020405982c705e22a2417382e9142e098455c802915461edc3a480b304661c02041ca470ed60e0c1c087ed154e040c04180b303f21b3c1c2837f04c6093415c82bb155610642298ab10b92233c38e88cc8ed70e0c1c087ed154e040c04180b303f21b3c1c2837f04c6093411782b905762aac20c84531562172446188c10e3b2ad422e88be810302cc1c083850ed61e5c130871d01011e5e3b580b307020e1404080b30e3a020c53982f105ce2a223b5c381070623141bac3750e3b02641418a0d1d522ad2389c0b305ce3aaa36cc38107061fb41708aa70206285a363c405134d138e3288de2884f0c8c70443c58c0e39621d6c4c3098a39aa167c3ad059e0fac55742cf878a276428582cf09c50f1601682cf078a0eb425f84c5084d0eb65028025059e0f142e984c5075a276425f841e8903392c69643ad875a2bec2848a05004a0b3c1e2824b14a214b42408aaf09c734b43c98753153112062888cd0875b281401282cf078a092c12a8480859f0eb44ec82cf04960954002848194a22a5c29685d31a350eb616783ad084b1094002445f81f20af21d6c4bf098a0eb4502842781e2174c20d43ad859e143c13d828304fa2be453586ab0b8e1fda167c2cf14d609fc13e8e86859f2bec74b850904f61c7427183ad140a0a0c57c856907d22abc4b387890f1e1d9c3e782cf0bfa36643448a511c3a10961268000859f0cdc19f82cf14fd0eb657d871d09c63a5c284827b01160eb42138a7f08be1d9c11b82cf0a36109419b871314a1117e240845f115a2942240c72d084e138c0fd86cd09de13ac22f8a510536381412089d9060a1ffc12c8ae9000219746cf445f849a092c0008e8d13b1109e04580291d2e142413d8ec1067e2b7413b82710aaa13bc14d8a51084a139c3968cfd036a092c74c44258986131429283b715810eb6045809915f61c7401484e31a822b4474b850904f626b425f84b5098a2abc3638a7f1d820cfc56e83c304ee09c457c855507420a6c3c487930f1e29443d284e70e661f3c2918425084e33f43eb85fd0bf604ec22f848113f6092436c83ad12fd1b1e38e8afb0052138c74b827b0d8e1b043b58af90d620e843c487930ece1ccc08282cf0f2e1f5c1898337036a33ec54b476b805214241e183370ed60b3a38ecafb1d36000438e8569144a142413d8e1d0d120fc450283e9155e36ec5908adc9b77259c6dd8d928e3b289457c8283140a074438e4e9b944a09ec29d800b140a022c0e880f51c993a6603889d89d0f28141f88af89c3b14342e4859089c7040c0808e86878b000412b8259049a2a5c4ec8005078a2bec74b8e1d0c6628c457484e3155d3a5e2ed85d91d0f29fc7608adc9a97128c1048d4a9cf737a46718ae29ce3187422744dd85d61372737c2e31a2539ae29583b69ccb06bc7354e618292200e10b818e871f200c3c2838e8ff314ac48f463b8ff218ea485c333058123b648582ab11d9397e19881929cb31bb419886628cfb19f434084f49cab18b46984a8f801e2a3a728c6f51c9f187432f47b1806630da231c39f0f62118a724c10b003118863108e5280d301a46ba4a3d8ab60f223d6c4691ba510fe51e87ad087d39161c1861f0da938ee02e8e3a9987187433042479986))) (q (q (ReplayFast.packedGroup 6 0x194475b8a9f018e2a2a3f8c25900011ab600382cf03f61b0425f84c303da1b3422c819512da1ab433147eb8a0e36e231bc1ff03f61b0425f84c303da07d436686630c6d1e864e5880d13c51d9600383e7059d1cb600b82768c6f25b43be43a999b61e941d4463188721d2a2fdc17f00e517762848d9a8a3f03d415e44b585860b0414282a687ef00041fb80048803057c0b089c687ef08b43a043e585d62862003c7f109822b2c003889c8733165437387a10801067e06085950afa33e2003c00703f607b41cc84dd06c2126c0fa8a6903ae02c425f84c309820f940cf898d1306250443b883b08ba28321f2c00703f607b41cc84dd06c20dbc25f84c3132e25244c58d070fb9067e00381fb03da0e6426e82e90d9a0b8c182835b06c2126c0fa8a6903ae02c425f84c3096a131424e883d128624bc4bf8985123a21e410583770dbe1d940cf80c1028234621ccc0071cfa1092003ca6903f612fc26181ed0982001c1cc8253145e11bc236862d066206341768d2f143e17641d58e8d14310eae2838b4a87330e6400381ed14d206d40fd86c1097e130c36684c108de11b40ab862d0662000c0c6866119e23a343c782ed0e5a33fc69785d915510e660038a6903f61b0425f84c303da1b341cc8cf10f1e00a4237846d066206343308e8d1b050e661cc81b5024e00ac6bf8aba8733130c26080fd020610bc5724007893607d40f68a6903ae02d4055800705b60e641f28e3707560fdc28f8af287ef06d40ab80030e621fac678878f093607d40f68a6903ae177467f87fb0a3e2ab41fb8aee8a3f12fc26189928757126c0fa81ed14d2075c1298a2f1d1a177450c802d0c6e147a1ccc49b03ea07b453481d70c5a0eac51785090bba17ec3f58791073218c21d5c62d036a0eac53c8029024e33c43c78d7f1b070e6c55d4d7f893607d40f68a6907d6075a53cc3ab036a17743968029024d1cb639887eb0a1217ea1d5c4c3098203f421783aa8bbb175c2ec85db1afe29e21f2c00705b60d8453481b5097e130c4b68af3144629f40148101024e1cb43b3833505de0412003c49b03ea07b453481d7036a07ec36084bf09861b340c8866312da2bcc51184c309820bb4697850900522b6c2ee8cfd0bb21a443968cf115de1e943c783e507ee001c1cf8aa494d339ec13d86c1097e130c366811903a20dbc173813105d6360c74b84710cc625b4141827d15de29a42b48e1c9d2f12fc261846f0d8212fc26186cd14063a1e331896c9b071b0425f84c30d9a002c330896d1b06280a73ec6511b4139ee260895d1cf60dbc1b588f69cf712743f84e75942a094c32e8a22895f07ec0f686510ca6064210ec4af04393976720866298ff0ba47374be597ca09f463f4e59898200fc30386ed0cf21ac436a8e4b8b0e163470642bb86d60d8415d4e49805e390a720c6090c0613d2145c28b039a01d231bc5070d2218dc1d04e27813a389a4ffc67913fd38e637385ba837f1cec0df4e379992063a6a2c4ab034e3512717c50d0b211d1e02d87468bdf02742f74e179c66075a702c0950ae609d26a2c2191a89380606b80189bf713042548cef1b2a1b526fac52d0a56017c00c4def8d961afc3304dbd8a5a1532297c52f1b790fce30e83f308d20bac331463d8a8218f26f6c24d180134fe20b82ba965f34fc5974de3983a093462d4b9b973609345e34a7b83e629ea3bac31b0ee9377610a8e7a83b304440ec44858a0e259a193c327090901a60a2806895db022c57640438972010a004c0230011376e13f8b448aff140c2bf4dcb882a104c1604dc1804e3a9a694c2951a5136ee2a085ba8f5b05243d64db1818237ba6c8c5951bb930d661a824d19493636106831915f535be4c382e91881351e45c84729a830c6c2a08afa944328846d84d0d9736092c5864a718b2a08543f147758a82338a266c2031d02128c3ba8a710f8a05842664cfb888212ea38dc5710e35338e10a8ce18b2a2bea632c29b0575317e320864d0da912864bb889f094225ba620c6cb0d7e197a61ec61b0a712f3e019806e96e31b7c5b8838a971b128c31c482b8412081c102882a961711dc3fa4afb8dd2351a57cc0f905852bc664e827f18ad2bb61458e2895d3345c5b04ae788d6380256ec40b08352b4e3768c3c95a3174c59c43cb96160f2a566c377033a38e2560c61f060d133636e84cc957308345714a0d8dba283255ac22d15252ac637b84da955f07bc26e4aab89363862553c1ef03212a8e1af82bc893f067424f4a35946a1d9254dcc5f04fa2f2a349c66d0dbe1a4a136c07f04fa15841364a978a16259a544c2911c3929fe6f68e80921f027448742b3856601ba53dc1f50da90996016850b04c91dde1418bc284cb09943bb4a738b9a0b0a535c61f0605299e282855b1cea08aa52fc2590496310252bcd0d1151294e36186bb0cc529463768b8c948f083418c8ae288f711ec4894a3b8dc203042ca85411b95289609d845d1c2d288612c8dc0942f088c6c64a0d9cfa338c3b24a0581b233822f6c5ed0859132e10b84ca8f4f1e9c0eb43f3829211a41f94a018daa122c1f149fb8c12199239fc5330c52247a24fc209093e1cfa4f9c4a3041235ba4ecc6ed08de199a4dac09307ad26b6299861d123d263e2b185650da917962f28432930f1b2c35f8666919f180430284f488331be420c48cd8292) (ReplayFast.packedGroup 6 0x36ca000c00107792836356823e8d5308640eb469f8d3e1aa2216c1ab0859282e36183430609281e01f837294071be40824a018c3e0c9456949f58dda10d24f3c3231c21278e22c8ac6915b07fc122467f8cfe13d2312c8ad0c4a13d24efc9b91065275e23b8cc308dd21ce44e899312c6257c439895c82bb0574595816116e9274e6b28b0702c22c4a4e5c4af138f043c21846a98d5204124e0cd65161913560e784d50451189e29783ba8c47189c31184f484df0e1413783451992031a2b7c56f0209193e72082ec8c87190c3278104937f0d1404883c2936f0d1406349b38d3a1a9c08249ab8c92196c0824447888e0412226c05b0899263e4af8acb1139263604e8890930b05c40be80c69307187c330497f83da16420aec16302ba30424bec22d01660bc417e85d109e925261228e331996031a4a0c6c30d761982497c2170fa107b670681ec923b05d40c380c6923703cc07480c691bf08640d281d69183285c20d4889999234ca1c0c38106ba0d1c37f83c490ef053422b48758cfa1242052c0230e621c7c052486195820c1c294854890771a4469b454f8ca6153c19a852918451b263648496901b14142848c188fff009466a47f1891e0f5a3f5c7eb17a209f463347eb84fe0a0c5d647cd8b862a121ebc56f07ad1e862468a7a869f0d3c13b479d8826285c2a8439b80fe0e6a1eace6507aa025a3bec3330df2198a3b8c3d509251d9647388df08b6238a0d6c4a30ee106a60d681a9003111362268e3e8e8f07a46ec47418706051c063471d825a04cc0684717843e033c06346f18b8e143461346d58de212b426d46cd844605245a846c181a20a9a357c29b1c091ab602c8055018d1a0e5048d8e8ceb070406346378c3a11a4331462f8c3e2922094c5130d560a442e48a89025229d40db82328bf7335c305400180021d1a2f8c0011c8517ae0008e488a5f000429745e18002317a2e8c001131d16e60008a0087c700041f14155800205522c1c00119d513860008a0689bb000438e44c580021ffa0a5c0010295130e0008a94898300046d6412f800204ba25fc001153912be0008dce88ff00042f044718002370a123c001048d11960008dd6887b00045f3443580023912200c0011a010fde0008716878b00043e643ad80021742178c0010bd50b3e0008c98821f000408742538002391a100c0011235013e000804e83ff00046be41fb800225f20fac0011a7107b60008674836f0004677412780021a0a084c0010211041600086d4818f00041004043842e1ed40c8400b9c1a198a003c6f708ca393a002c0ff036e049a000c1ff0002001425f84c308da07b40fd80070232064421a4007875a280c11c800a800b00040ff80c7000e0014511801781f217ea003c889018d00160fa802b000207fc0638061097e130444489ab002e041457988010f121e4c3c787670e661f3c0038adb1d82001453e85db008626442f88e6712dd001e0fa802b000e0b3c25f84c119fa11fc6c94105802e07d40638b2315b6218407ec1571ba1005e28581f4800b07d45918ec115e61fac53e4001886a0cc421a81570c5a07d40638007059e1b0436680010cc60604002801710c2140c28383ed1609005e0fa8a2f0bb20eb41fb4005818e10d436686c10002198c0c0866102ae18b426284c30f7607fc0fa81fb09820014760842f085a0c1407e80170bae13cc6e683d7078a28bc73a8a1b0802283c50e83ad05e201244f38105004e094a1e2c4c50986031c3dd81f5005617c45648a9f150e296c56c83ad05e2012450582cd04a701fc71a400583ea001c16784bf09822b9450f85070b7200ac344843d1181000621a815703ea031c36086cd16460f140008667000a13f40c0825310c2094454843c58ca20f1221acdd1018d0fde4f38027101907fe0ff83f6884b174c6ff41ff88b212fc261899312be0f140ff43f78986256a1e2c007059e07ec25f81ed0d9a13041e28331096604c40c841f58eca0eb44fa81f51576001c16784bf098a14241fb841b07b60fb42d88aa5156e345414187030e5d0fde07c80c687cb3ad43cc43b186a609ca1cdcd15004a3ad213cc4f109da15320fac76507ca1d940fa8aad16462aa406384c3098a046421289a7154210e413c8653095e2a2c0b0887484f31d940fa8aad098607ec25f81ed09ba25b20fac765018e39f41d88a8b04ae0002063c1f5018e1d944e540c783ea0fdc4eb80c7061607ec0f681950d8212fc26186cd1d0e00b40fa80c704921e741fb89d71646274c1cd87890f261e94399843504f2270417289b687ef368425f84c308de18b40fa80c70616362459089d307ee194475b89e31396176423843f7818e0c2c36086cd07ee19820fac255018f07d406384e11b4219743f844e1800e0b3c27083e7139513861d689b3018e001c1678a970f261d4c68a8a9913be09ec13e89bf0ad20e443578a8900021d042e68c64875b001c1f782ce83eb0eb44eb801f04b200043b28aad0a16092c526852d0ba607d42a68a030a1a160c5774471805a1e82211c3910669100626184c109c10eb606384bf0986264c4af895b066207fe22e886683eb174c21140c783da07ec0638119031a271c0ff84c303ea11c43be863708022c8c3f8886915220eb431740c7938e07fc0fd84bf098607b40fa8a150d5a1df42368a1516422a4400f862d0fe2)) (q (ReplayFast.packedGroup 6 0x22c576853b1baa293472282ed145213cc750829d01e611741b982c3175a02b40a68c2a88bb1be41c98435021a0b62079c2ed06c627d464c82c301e604320dec1ed12be11846ea81bd046626644a3845d1335251e29d84611baa32fc2be894717920d4c6cc8e4e88bb0dbc1ae8e4f151e09da0dec2eb037a14ec4af845d1baa294c526896512b6258465f861d140624ca49fc715127e397663283531b31393e38a89d383a204d601a89d3026a03a40798108927f0a0c686492d85361c520dec11903da257c22e820f14a2181c30e8d950936074c1b1835d108e24fc496819b037907b60f68a5a9c8f1be44594d3b86c617fe1618e47057107b60f685fe975b117468384a7197e24fa050ca9b01422c8c283878f0f9e3a3c5d641ed8a1a294430d8d3b1baa161c0f64e498d5626ba723c0eb054d39160ae8e3f04fe28a46b14e4381ea0b0a71fc15d050609fc4e085df1ac5296e6ea8a5a9c6b3294719c25916c138c60b1816104ae2ca20aec15d1ce538b617586648bff213471745f98afa265a26fc5ff09be17e2050cb2301422a6a5b9c25516e5381604589d5853e27526edc2551bb537665f4824b16392c661248b189b43331c6748dd2997f32fc3c087df1b4130c65ae824b1861375e30e83e09bab0dfc1c282b888331bd459c8d6108320ac46244dcf8c3e0f826d6cb391ac236b26e1c0f515b136e62878dbc9b672714287864b0c7e2a142a681050a5a1a5c5e44dad8df210641578c489b4315f42db4151846208fc1e9824102a238b26c4c6f91b11366e5ae869116c1364e2888c268a53213428685910a9a14a44d94d898dea0b0a6bec5d3058534fe6be895e857334fc15c4d0189e634026c1c93b0a8224e2656ca31195932ae5188caa9aff257c31c89329afb0efc4994d07932e341c4c54d658dce1b6c4cb4d39971608aa0e7c1cf038e031a69bc69b078904460e681c5018d043608681108a73167c29c46978a26174434b859098371e8408746f38dda0f122b7c6f3183515ae2b5856e8f5f1ebc4334d338d363462697c43511592e2e0168b8a8d2b1ad434a48c783d2102a426c4ef09d61532425c84b118e0c4c42648b391660bb25c5c02500522e2a68ec5bd06e50d46362803f06a1346636186bb0cbd211e45788ab08ba211a680c4ed0b2133f60ff84f49477081451d4a1b943600fc4d945818ab616024dfc6df1b6123e61af83348843131c21043f386620fca25cc207097104be10b812e800b008c00247718a0a23e20d7c1af0ee1162614689be8b0b16242c284f483ff08b40ff4acd8a6a04120dec319037928d61028a348903008424044b989722b3267cc0f914bd33c63708dd4887b158c21e4cef83b20bb24a6c4ef0026090a2d5c5ab06320c7c4a64ceb919e198a088c111018d335e66a8e310e5d0fd62a286f507ea3972665c6f50cc12ed60a48e530d9e2ed253ec59d14f9110647f822f1221017e0a6844100bd043e08783e28623239c46a83111191189631281048e2f230c10f86ad0e2e090a650c5a309ed3266176835d05b1212e18c830d1095306e33c810494bf297c60d4c718dca0e2a5d5c4591a3a1d920a9c2e302a6020a4e2c0b3049227122c0c503175616024e2c0b30496271246cccb116a51d5e3ab8c9a87cb00941f2485398e2236418c885298e30c6c18f884c835338cc0d44b3584aa092459a4c6791aa1f744714c5f8c5211b2565c8831596238a624c22d048207fe05981fe824f13bc279862b024d308e61188e29857071448d4c298a5e0002611c9b911a9307e24b84a08d9307cc364460b8a26182a608c51308fd0df6064837c97cf25944af84a31139150e5ae84fd84b23282023c4fd008e150a5ebc10902690d261a48373034e35325e8c22f1525279e16889e688ff11fc3054bb5898638b427a4bad977209f46254adb95b6219a5a8cc29049a322a5a5c24918912c8e627827d17792c8660f824d18c5128625081ad15962292583c27f05062ed2582ce910cc12bce0e2834106e52bbe6658cc9066906a60d4837295cb13a4278860a94f329e45ce4adb863e0c6449d4ad98e2a09541e54ac98ae20412563c25516e9218e4e0828302b916ae2d5886295772c341418b60956f0a0c64644718dea197c3678470955b2f5c13e8c7088e31bd432f8e5108e12aa64bb87dd12790e0e49987dd12bd044e0a383830c52216c261810502261232552c7f5132511c63618470954338ec1db87cb1cfd2a7e45c8e3b0fe92a764b689e31c7622e2246c1ef08ae12342194a99898a0bb238ac715050609fc5d447778eee327254bc933152b26e44af4a91829218aa545c5290c552a1e10f8a691b49082e105881c93a72a3c29f49c193a62702541c5650d0d03560f481f701aa06540c8803100dd26ee04889ba848f362c687824694fb15d427a41eb83d607e40c6435186a20dca1e7c3cf0ae929ee2868a1c94f300d40c949498a5a1ab44a442478a5a091a534c1331505296e2868d3118ea1a9c34e84c091670b441b944218842128c24e88b2949b1b2c35f8662949314ac716467f824e19fa517c6cf03f211524dbc9b709b9288e48e89ce86a30b6c1a848958946225250fc6ab0a2628762e88590943315c450c4a118d0a28422f5c02f13e217aa291c5230a4230aa50dc58d0b0e188a50cc34704e5285625784308c5f1be43174a0f8df2) (ReplayFast.packedGroup 6 0x8ac74a85dc93a7043426245af83fe16ba04bc097029926a61e28d3093372964249482590b20194412499991c20b023f2c7e515c5263624e895c92b7219c032882e8b6f15042db494d87ba2b724a4ce251bd11f963f285b6928f03e4160493f8662374248dc6c30d961b3c31248e188ba331c502472d9bce2a4a2b8c1c31b150d362b8834d0e5a1312068c0d10571218e1098e26902b0fdc70c82ba8987052426144e39a6e138a311c6231c11203e1b982e114211f2e6648d7a8ed700444d445df816a02ac66445b982e215fe25f8e4c8a97110c2dc43f7931a20a206ac61b01a904a62ae812887430fdc1d045299d5a2b242ef44ad840a205220cc2130412203a1fbcd2b0afd0b2655f8c8c82bb322c12c8b5282ab0adc18a41298a0a0b241154107802a06f2046c8dd020e1f2c0464107820e152c09483f7057104a6470854b020e05741fb8dad0579041e04681070832174c42680951ab2088c3a08195028a178c2944107811a041c2e9876a820f02342e9884d02ba1c5c59382270726375410e84ad094a246c741861d0c3e041c4318a8f06a609dc56c41078eee1c546db89bb10ce031c09481071b6a055248dc50f036e15341a98d4e90c7218c433415d811a1f2c2a5815d15b12386209808c82bb08e40ae808d012a356411187410fdb076459c415d811a05743e5c6f30b9a1dae20a82c28de70fb4113415d8a962b6411c851f04722ce40ae8ace8b872b545e3454b811a106659380f508260b0a183ce3b060d0fde59c829b15b10fd62d68cf314090b3e226840a84df0bac0c940d58d86186453e40a1872a2864082409583d23672046c08d0142064c7168418811b10646ea808d0aee14342e48db3109a153452986f31c390236050808d1baa35643b580a10326023420c80950262035204ac095082e1c5c2ff40d5859e028420c808d05720a741fb841700d235d410f82790292050c0c9811902660bac137843114a639b41fa409585720b0c06a8094859f02846ea81930832023416783f7082e2134294cbc90a9624fa1fbc08d1af90b3e15c803507ee105c034821f019e1c5c16743f785720b0c06a8075012b170c153408d883237540508d590442325c37c808d1ac20fdc59c408d8142064c75b80a11baa02540c9808d06aa07440e988dd15b235b41fc408d9baa025404688dc800314ac00043f591ca220c47188e107631b9c24f40958b9216fc294408d811a105c1578dc3109a0ec2046c0a1044206540a28c970bc6064c0fb8419012a2b64726808d05d6294c5268575054e0fd415e4095814210646ea85d3057a08840ca81450df234840c98d5914d20bac04a8a5318521fb238bca4d0a1e2a1220cc0a11ab2375420c82b90f96246c1518949082e1c5c29a894692931064539891b91ba1064050891b028e35d416182b90f9608f466282390a3e0a6c56c86031549246e46e80a11ab2375411c841905721f2c150851f12920a6c6e1891a929324bc4c9491b88320ae43e5829b04722b64663851f01421fa412285351ca6264a20cc2391baa02846ac8221192e06540a284190f9607646638a0d19d20abc15185351236251e4d98c749237147c5d58ad914f202343f6ca0508351f2e11c8b388d071a0c586476b8a5a1c5c6be42cf859e17fa3abc24916651a0e12c8bc688330ac411f8b38876f16b450280d91aa90e063768d2f0bfd02b65188c86814f306c06340a191ba028428f80a108321d5c05380770159029e341838103da02842da80a1070214b43ab841900ee029c304854c814f274c053430794120edc3e58533060d1d5e34184190aa11ab65d08b1288bb16b422e46838142147a301c4170fd2103c1dd451f8eae129e12b8b72883310640f680a10b9a2bc46ed8ac688bb036415344198142174c52f438181420bfe59a8d6a8143028457b42bb9066027444f41ed85360ae41a98273129a09c20aec29b04620762094c9c105060572074c7e9047d028609480a101d20f8430f84191aed04a605081290c0618242ce80e907c2358430f8e0d167207642e6871507be15d2094c66501d3174c050c0e9014204a4718886682530bac09441d985361daa0dec01303661ab2094c38101d315440de81ed01d2143c3038db9179204a43628aed12ca15342be852b094e374c0fb82a70a3d04a66ea86030a1e0aec0db40e99baa294c526812905da390c37c836106a610d422e84c501d2021c00880b8814f0bb45268a530a5a076405382ff00aa01643f4891b06822bcc22ec45d0df20bc20dec68303da02846ea81bd0a97152c5e4468383da2b620a7c14f19b9152e124825505062c22230c25504922cda033c02100cd0e063328af68577169c28f40a786c20aec0ea81cd038a0b0c1508ccd014e2522050c0a110cd0bfe6978e470bc507661b18a5113ea0b0c30c8ce903b2246a152c6830fd904a60e880f39baa04d2056c129149a14a2050cdd5015a2ce405080f31c6a09fc0de8d6281e702840568b3907e2270413e80f31ac5028605680a11672375472781bd98ca0a6c1a98395072628644f48a8d054a041417f89b681430bac1f8895f015a2ce423082e101e60fa405040f38ad23972056c1ed037a057413f8d63015a08cc7228e3f0a1e0d4c1c0854a815b06f40f6815d04fe358c14189c1011627545768dd5036e257c0f681bd02ba0a0c4e0827f1ac6))))) (q (q (q (ReplayFast.packedGroup 6 0x8409880691cbe01a4235845900420d841c140698042087c03481931d0a063c18581470722350c1b5845680d3008410f80691b1633b426986a880d30cb401084170822350c02e402181f2087c03481f90042065417387d680d303e41c08021011a087c1c08021032a050c03480a9082a105c0108069043e064c0998b9d032604cc08c8095050a0f540de4381882e37fc07c83810a5e0fac20a83e905ce008410f84171d0a0cc419688dd087e31944c98cf886a3105c1a885fe8a5f008429782e71ab514be075832305560cc420a821f018e051411f87d10042264c52f438181f2105c6ff8391082a0e0224fc52f07790e061c080f505ce0c2c010821f1d0a063c0a38e5f08af105c4c98b0919f22bc45638c6504fa31ca1c0c0f901ea0b9c1c04443873632ca1c0c4171bfe0a1420a8021043e063c01d83811c6e051c1558d5b141a382c0a283d507b6263c298443f932616d21ebc00f03650e060b7870e86933a3458241eb828210fa066c25704aa2d92010c21f004203e41eb8381069100860f58171069211a4221802105560ad46e580f901ea104407583d7043e115c7358cdd019a04cc534828505220db41ea89c50b7e261222bc44300420ad407c83d704f6127c22b4537926e0c3448c449f922a0c344994457946205720f5c34900420aac07c83d7043e36946c581eb0286283420b8b3904f2194457f444381f20f5c10f844308ae0e061c08d0e88af110c01080f907ae105c22b82791d6e19446d2814315fd115e07c80210556087c1eb8b39138a28341208d8b09d221fa221c02105560ad46e580f907ae087c2368ced139a0f5c10f8ced10fe13a420b855104822ce21ebc33106910ec603f8a3c86eb0f5c531434f91461504450434d8496276a1a4c41700420aac15a8dcb082201720dec95f12c222741d8895c832f095c4b5402181f20082084c3751a25008607a80208197142c0cb40918f5633da02ec93312be258c4b08775129d006602e801880bf15ac2d74021882e017c010846b0aa1008602f802101d6105c06581710226191432b809106fe0422048cdd5057221344c2829f01220d3c0824113882e1542065c05f0042115c10f8ced0ca2191432b841703d6104406582af0142041e4a58a848197087c0f58d0f05720a7c1a682ec80bf105402f8dd5004203ac0658171130a041c084c21f055e26da083c21f1baa04240488345036629e41b940cb88ae008410f8d0f0fd9017e6ea802101d6115c10f8ced08da04244c280cb055e0a6c048834506e606cc53484a900be2c1a065cdd502e226da010c4150042105c0658e491baa19343208a1e807f28ac2a140219baa03ac0108985082e00fc08985511b7a06f429686451baa115c10f844306920abc1a981068693365c1a48582888706c41b982e1055e384466e41bd882e15442968dd501d6087c08483631b2e160c33c867b037a09141c0c2e11b5d044e010811908ae105c065829707da34041ee811308d225040d5895d12be22744b08d65093d044e236803f082e032c14b853718ea0084075845702260abc4e68240822737544c2846d08b20ae422182a30226203c18a84a11a7d0a5e22c83630705032e22b8ad911b900fe6ea80eb004226140b88457082e00fc14b83810aa221342348e1d0822087c73580cd0b7e032c54345bf896626d21c0c45716710a5e22b80211d6e2ce2020ca0903c611b201fc41706c600fc2ff402188ae087c0c681451a1e105c0108041109a178c2df8d3b1c39010622b821f031a008467681451a1e03ac20b8def1282010463a8ce9054e17fc1a9825b852e2372010c457043e06340a48143082e116412d82791baa362c0008ced1a1e055c06e82ed05b20d0c1a9858316fa0084633425b843e33b40c683811186283c633871512d6096c1e54381882e087c0c68ced1bde050c6878dd50bfe1be41a98a98852f241c4928961052e2592020cdd506c60e02010c3cb01021fac0208020892b1a1424a491b9236227a584c3111845246e3ee8890892b12541ed84988e1f00ec5b74457882a0cb422c838280cf246c22b402180421c3c03340c9926e2554484889f12de03244bb4ad5849230e229bc05d0a6e10441dd49b5882e10441fc884d13692b1625d82a708ba2b1234bc6c30d761a5a25ccad51705032606484b88ce7227c4b9896f126e249c339878a8beb0e4415c44fb89f617d2579caf317b92c1e24a8d6d04ee1a042484af399760e6c65a4af195ba26e46c14add92ea15044b9496b960e25aa2fac6330be92b561248c42822f07dc08b80d2895b080c2564acf84fe2eda44cc6dd09a1225644a8898943b375450e4acd810e036a564c2911087173464847058e0a210a563cbd904b22c4a27bc24109ee353c5664abf83d207dc38e81909457095412b8b78848f381c123419f8db6067a1cdc28307351fc62e98a2a8adf0dfc2b7409381261fc20a9c32502a5017e006805e8a9f143c2a74aa58dda37ea246c6c30919091e0f5824694f312a472c48f3894623ca04bc1ef03ee025a52cc9d502090d361a681048833083c20c491b8d7a246a528c051179d28660e58a118386013a221c4d70dfd029e2228443014d280e4b0854112c5041e0838242887f185c21f498d841213421bec98d12c909b63a48cd904d908be117837c8b5f16bc08240d381a638024fac2930a12) (q (ReplayFast.packedGroup 6 0x3bc5ed475b8ea600b460443d5849609545f583d518090d762a483630d4e1a741b7835d0586281c2c189a88903203407c8b2d0902203407c8b2d087a14343ad492585220232406c925101a0954596480d8d8e305c148843d1922202e12b8c048ea71d4c3638b2d0a2210f43adc24b1b7a2faa3a9c481165a03e42408b2d182e09345288bea8903096460b443d887a120412c8b2c89031b1c60b848100a209345f5448185ea1b1c60b824d17d60144688802f172a302439a87930ea6173468a8c18887b174c60b43d5887a174c1ea443d8a5a090421e8c190b9225b4405443d8ba617d41428bf5051e2e5403e850504f60e443638b2d1b7a0b0428880dd090230221eac30b145a0a5414d82a317ea0f5421e8c190eb60b0c3f080f517291d6e51682a305362fd421e8c19052a1b1c596828f172a2034454875b0b5e1e446968c08887b14b4148843c92db0ca474947d3851e17d23bec0511a211bc62c181f501191b1e3638e8d18111b1e07c86c71c0625fc6028e0712d91b1e2e9855104f203e4039806f18261f4c2e9855101f201cc3788c37135a3064017877d172a1b1c16147d398161eb421887d3181d25fe14a85d30aa203e40398e0308d211ac60287f9083628141ee83df18322e546ae878919b222a45fa829b12db09245f5494b87b62812363c0f90f6201cc604896d182e174c11c89a70d8e0fec60689c9135a1e7c3be875d129525b639a824d0f122fac66d8e3b080a0fec4e48c0c92bb0a6c14a88a917e9252e160829511520a145fa49259592301248fcc7d04fa2f8a1dcc4bb08ba0ee45624067829a019a210c4211339198e37a8662922f008416049119d7e2bf221fc651087d15262868c7511021522485c2a7050a0b0a461c021121522e61298b9c9103195c3228a7a90ef095c5a845fd853e22020f9c1ef03e626da283c5070bf92166012827d149d06a636186bd03fe06a2407cd61130e34ba09ac5b902691fb614381ec8b130a9c36081e903ee16223ebc36306691b560f481f70321136e27884ef0daa136c25286868f57014417ac0331a210bbe17a87ab1842095412c8c5305de31a23d5c0f904962d0a3bac6530aa10bd607c8b4285df299429682ef0bea0a8c21e8c6b05ea0a0c07a8bae85eb03e45a184170a5a346c63687750ea21e4452e85af18c10bbe20b852d1a3631b41558cdd05de0bd462680f9168609ec3ba87490ece26441738bee8f5315446cf8ad08eeb142400f822a8e7f03e461b470f80620604570468581ea2f6a21ec5c90a1a10f46d345b982fa16e2095c02102561daa2dcc0210b7119ee29685c91b0918ae34586648c4b03e456445fb805e27c468180ed08c914fe01789f10a7e021c20089ce893f189424f45e98cde27ca2f1cdd115a1173e09589888b7f1a8c34c8607098106860f881a11be902561b880948b5f14446de40f1805e03c423245438b4e0afa223ca0508ba16b422384ba8283050406344b992821ac2167c1f7059d125e0358ac90971115622a84510d7a1b0c24b83e2897301ac2e684e9011a01cc1ee8543083612e411082bd140a247c61b81490b1300c40c8454380d61bcc53944b980d629ca10dcb8304ae12e2067c353036502a613e8c5a80d703e4046821b01f2008403585130a1a13a41f6858d07ba10542a182b9019e0ae41928c411a320c2c2c48da10151162615385310b12307a2a1c4150822086c2e6805c889f2f9c6bf406b80d615ac035836f082a150c1f6844f04320c2c2b881a702d915c617381d68ad703e4046454381ea01aa227c06b043703e40f0c3910119077e365873f081501ae2e6806b058505b66bf812f86fa257a035c3910b9a0af453983f107da0234035804306d101ae10d837f142200c4035816d025d043e2278a2f020a121c08741db882e01ca0b5c7c303be37920adce6302d6077c0ed81e102b5116e22d88c4887b10f44bf452f956e2ef2269ce2914b1115e5c3827f1725112e53f88b680f3046c03c44458dda392c2c38cea8887187443b443f8a1e17ea211c27b01190f561c88c04877f333c06f436980e60232184c6590b9e154217cc835013a228a17bc18b1ba101be008801500dd036e02680da822f07c408b41bd86f60ddc48841a985f209020cfc203033d024e0f68a5e80bf104420a830b00420b6c2118321153a03d402f85f501d603ec049803b03520dbc1ae81bd117210fc18441bd8bea0c2c20b82f718ca38ec11d80c71cca0da20d4c021035222e42398a5e83530bdc11d81a9018d024e2088021082a2a740de405f86160b6c211832101ea10440108415153a105c13d836d0dfe0aac07580fb15e206f41df805f1a8e32aa02fc2f705f2031c049805e877f00841df83d4837b105c20a8af1004203741ec84770379108e0108422887f35b41ea43698042105c4f18af112d60da2184c5f507220b6c18443d58042105c06e847512da0d4657881bc86130d440f78308877f2c2c1e988b8870709f45f843818d2225921b4cacb043f238c1df88d4837b32e42218bd8831f2d1c5b58b290f522e020a0c445138d04ce48b886902822162054c7af152d01a622585330bd218aa010c06900420dac6ea406981f20084054806906d60232034c4171bfe01a2054c41700d2154413c8021043e1974328857101d6261406381430e820d6c520409586d20ae2034c0f901ea) (ReplayFast.packedGroup 6 0xa1c05a89f1051603c404647b98f722b423adc25916390dce08883728bef1034432406d80a601b2271c4e30bed1c3e20889548397072c06345c794ea160c4d744bd8d3617c225bc4bd096e257c206894e81cb03e43878181139e1d6c07244fb8c863742214c28503d90c5e34484fa8603171c52d42ef867e0c02157c273055e137427784f3028e2a420a0c0f902820866010825b1aed05061b58140834f01f403f82ee82830c5c075830b011a104420a8e3b04320084237810910b610a40d38140862f0dac1858b390616282411c8ac114d603d4185808d00420b8418b87b490ef21c418c893c823f00a408f822a90d3084469345a7920e0aac02ec41712c2008443484150b4e21dc02e463588b21f722d3c215041a21e202ec41710d22b8c3c087df082a23741c38021120e257c208805d129e26e42ca8ce308b21ebc31a853b0c3a259423e8dd10b4d21de18c88668b4f180430285a7011a194c69985f0844b15f4112486984b624ca40bc2ab01191dd62e9877490231a6c082480f8506115a370cb2b0dc22c5a406c88311a223943c588d48e0b1aac382480b81122e6a3fbcb5110ee2b523b1c24904ae311a044c24904ae2e8a043c08701121d8a2c5c1ef02ea162a02fcb85049a2e42025c04b00bd02c602580b08fe7012c44047e780962f5a3e8c04b11711d8e0258a2286bb012c1ae45498096152229fc04b0a7d1d6e0258a18826b012c09a449f8096127a078c04b01e1115602584548b7f012c2df47458096203a2fdc04b0bf5111e025844689a7012c26947058096304227bc04b09ed029e02580a68de3012c4e94533809614ca261c04b0985138e02584e28d9f012c50a400180960002086c04b0219073e02581ce8d2f012c34b46c98096271a088c04b02211a8e0258d2e88ff012c23f469f80961a7a2f5c04b0bd519fe02589848c87012c48e46278096189a317c04b115917c602586428bc3012c4d545d9809628322e8c04b125d13f602584fc8b17012c2f84583809617822a7c04b0ba10f8e02583e28a4b012c2c144e18096138226ec04b09b9131602584c4897f012c25f44658096119227fc04b0fa110060258400878b012c1e243ad80960eb2178c04b05e1094e0258252809f012c02741f5809607d20dbc04b036d04160258104818f012c06344af8096272a247c82f11ba114e04e889c8283012c0a04439879a281220ec0530f0d0fd625182091cae348c6ef43858862012c53b84ae86ff051c0f18daf0656008457382d306fe1be411083f305c60b843178a0f1202091c256887d1a060a8c10082b1086a033c24783f508350dfe6d782e30c3e0cac01082c30ba6332a1a6c04b0de10c3e361867e858f00cc39f41f9809600840c3846481ef174c2d740b38572096c15e400983761ccc390800900ca000a03bc5d9020623f2025c0770e8a0ba4025807714da2c02025c1f9009629b407b807701660e141bf8dd1002e0ae40ab8021144e09ec39f8a431aae1edc561858b15be1d2429289111bd6139c2ed8a8082cf0b1c0b3404b809600cc07b41f980ee13fc51c40f780ee02cc126834c80ef02cc11681f906fe3a2c758802100ee0c3c20e854f0872092c07b44399b8e012a20ece8b13890c3e3828eb1082e012c288841c80ef1c141878eb1082e012c288807713fa10761d283d900221b2413c843280ef0c3c03b86a313c901de1878e8b136202cc20e80770fe2093c4f7441d883a3a2c18789b11d6200840fc86cf08b2057c229843913ee10447354439887221a2382c3e7009503de02580f713a1080e10188170e091a8e2e982e7138a0e141bf894680973754025827b14611a6634c86a303fd053e296814e8e5b37b45f446e183762dea02fc4170aa2017a220c44111fe1cb4498409182060242015c023003a00ac58742b59c2a2062157ca8d0141096e1a982b506c60abc20b825a8533165c14c46758dc236ea2fecd9508f9173e00a80111a21028614280a083e707c40f941e1856a07822b6c56d0bf916e652a85b88aff140c39743f581b20fd22a5c1430b9d12b602a87f2859f1b2c1674481841212b20e4c569090101ae20b806a806b00d405c81c914aa19d2299c54b1429138e35284e281430dfc05044fd8cf22a92260ca550afd114612a84fc888b233c6f0428d860e1fd20b5c16b1cc5080e1018205040e2042058c58d09820f14222406b81f202c414481e1057202c4144856903c23aa4010829f011a01ac3fb89b31436383419a406b851201ac058c0b1051a0a6c14f838501f214cc34e84508a670a3407c829b0a66154459c4533851a0abc01083850162286c19a44518b0626ac59c40b181f20fb414682890ad2387414d8531082a02c425083ed01620a34157828907ba3472146c28d051217d2146c569051209d471080b10fce00845478a2881630dbc2b48451051a26ec71783ed016203e41578c65043215c459c4451851a0d6c71040cf86c2033a1ddc45308a214cc1dd475393f60e92395c88311e623da363c2171c2d03fe071872b1c71001607f8763000912061448db6887b10f437186e5126d10f64ba86eb12750e0e1c18b9087ab10f41ea8c16887b10f412c8257049a2cb46028beb090237441c8891689031d4c604875b0902306428186c7172a0e743c48cd912b91b1e40583d58d8e0f54596480b982e202c21e8259165a))) (q (ReplayFast.packedGroup 6 0x17341f683e9178a1a5c5de850b005a1aac53a8461073e1e2466d83c908f611e45e08d8701ea04941718bb8824b00b4285839f0f261ccc080812502ae37444e044618b06179c5258bb904ca2f02084c30702110e3e36f838f0d2510e66e3866483bf077c70843a980a60ea219bc69915c90b665f3882f12be22ec49941fd88ee2bdc05640e799ca20ac44b40ad83fa2d6c073805105ea07f45ad80e700a21e1c19b81fd16b602b407380f905b20af414d8c57052a3274643850b005a295c5e1433781ce07f45ad80ad01f229cc022836885b3173464381fd16b60b64017877714610b6607381fd0efa2d6a073c0ad03fa2d6c07380f917620b2e2e98dd104721f34426806f1a060af46c48e0d09a61622056c28f050a2f0c01281fd16b6039c62b80f9015a326c2e98dd11d1a01bc6de854d04f221343118c27190e30bc28d8c8f0a1601241488c9d05961d2468a42cb8aba01f466c84e70e022694165833705b23202056c53b04f607f45ad8bb100a20bd4056442b8dee1d120fec06105fe10ac64d80e703f910ae29d80610a3d0f0e6e8808c839710e420d41c38386072a1a1c42b0a950b5e328865d0ba63adc28882ed07860d4c1a182d70a4a029c2a143c38cba194475b82ed0cae174c1ec83e70a2236f415283c308af15341eacd4f07890f0e43a849309e207bc4308cee877f1ed46bd430f88c230c2181c6e50dbe268a094c28509a503fe13f8128818b231c20d40758ed601d436040a5842603fa00ec3eb003a03e45288e8d1015007607c8a511d1a21ec748801d07ce30d407a8283018a1d4405280f50376086a0b8c023037605c200ec01d16c63a3407c8a5101e1007607a801d07ce328c12c8ca707d614445e5830303760f6464a831d0e421f641f48ca90a0a1cbc1df8dbe86072f2c54d828300d632a207ac0f506060f9c5fc43038606300c1f680f4860703d44de83ef171103d607a8b89061e0c0c5188bf886070c0c2e983c286073004181875a878714446de8e8d1bb10c3e141830f18050e0669a8d29115103d61f8838101ea138c600875b0cd21cb21c0c3eb17f200b45ff8c0307aa1a44400878f0f1a1f3c3ea85dd0ee22fdc5f6828f067e3a8426f829b0c5a08e439640f58786300407a83eb0ba615445ff8bf918061cd43c4879508ae143c1ea8a531bc20e0222bc5d30aa236f42a68be90a56092c5fd8b1d0c1e37441fd88c0878709345f482590cd22c721dfc5b11b790c3e13e806b17d90c0e07c8a510e5905a6302816885a314b4286897c85130adc1bf42299c2620220e4c6e5034f0304434414383ca2a9a078cba7194d01ae035828914e60d4c2e682890ad201ac53980f106c638bc4dd81c90726031c15e829b0786003c2c58b38820f19fc3f340f18b9a01ac1448a730ad2125c046859106ae340c1e1404581e201441108045032237346c0814309e20d8c5228ae50df21d12078c05105b901161108147008903564a5841a814f105405340b981ba069c05140a78172104405340b981aa02e407a825b082e03c418582390ca617d45be85a1053e032c17388dd01f214ec06e83cb0b6a020469687930e42041c0af880f08ae21645f941078042105c432886b10da338c42f40f18ad60356208825b01ea1fc420a80a71b2e105c2b684590a4e03e46c28ad90d960084611884b02820c0c1688a068173149c20b8d84814f105c155810680b70efc46240578f0a180201ac05705d20a3c01a828f082e17ea02bc28f082e17ec1478057006b00d456840578722174c02b83eb07be104c14785c500b630f42e686f50662146405c80a70bc239443d78a5e8173173437a85190616035432f84590e22308a053c6c3061e14a202dc6f50ba617341f5828f0a320f7c20985f50536035432f82b108b20c2c54b40358cd2174c2e285d50826015c1f783df011a00d405a80ab03a21f2c02d4035806a190407884170ed61fa409a8787017211bc0538e6f047d029e237841705620a8411480a7133611c6250803e81731164234837f1b163aec11f8493056212842384035882e198433289410b3a0ed44eb861f03f6003400982ad006a1f2c05c4471882e237448d857505150ed6330894100db187c624405b815602d4207846f0bc60534088841700aa0a84566405780da0cc420787b900ae016c23883b50222180a238c471082611ba238c47105d201b2301c28f0c051ee62e686f51ae2189c20e8e3b051e2bb446e8711928a09fc597406d881e38ec20b8ad1134e01b43dd84690e2111c620784708e230f844d68ad088e3174c23846b99d2219922c2c5850d6116e60a88b3887530134205417d8e9e139468f401f803e2c7a0b8c3a90e320c7201ac17102fa12fc2dc803500aa386a352c8e3110623441bc88e8876f0edc15e445f88be023226cc4d90451190e33f86430075090e28783c50a9907fe0ff824284e30a7413842fd85fa14d4122801509891a8e6678de8896f12dc6854553896e154a302c4b70e21180625b86b88bdf1a94408459d92821a8a23ac47506d115d641588151c3224f44148e5710c61efc0ee8e3c897b103c44d428b92ee20cc44f893711c61b7c2f781dd121d03c630086050b3a12f434d85cd0dea181420b86010b3a160c08284350c36383407883df0aea0a1c04587e91cb61ee2078c6f50b3a041430d85cd01e20f7c53e40f1882e) (q (ReplayFast.packedGroup 6 0x265c05784a1013a08241bf8921066607ac04680450012010c40541eb932e258422c84690396262c1d381ea875f0d7c1d7807580ea285a1d7c95f06be25840a188dc86f3057c1bc43ab8042219c2d389330ba614ec4b085971b190e7e46d8d9111a90e0e42f844b10b90c1614883051085083e45e88e3109e208447480bf041e352444c43178a66122c3a143058522017612d82b9052a0172105c4810832082a111c30b1845075e11184671d0906865f3828b12f215d431c889080171be400540c58a5606840eb86a901890c0e09482a715460b0217ec3df0815057e251815e80eb11ac1f7807485e3143c2df843e837f04c440140758dfa350c010837f0666023413c8d6103f6123c405400985e20ccc15e86f9005e00244f881f90e8a261c0df807485e305d402142d9808618aa168c283159d0b2e37c8cc2858f09ec0ba42798ba60732138c5051865099612b82551629098e2cf86c50dde0b8c2c2419f913a20bc46e8961091e253c0cf896484a70c6c2a08d41071a1adc31d417b916e1ecc6fc416f804205ec0b784c0848f2e641268bba839b010c2a8410b821609fc1418bb2837f073408a81bf0119089635e82fc83f307e46e841a183de06820f9c6e90605023e0478270803f00b400f41f18b822df203dc1e503e5001603d8004836306c424a41df8ec630d20d1c6bb09b506860d181a083831bb425c41bf81de17aa0bac0ef0bf5006e2e6801b05222be200dc62500363742078c4a10435024607882571695006e2e6802100c2006c2358d43081a258c44e8961129e28ec417401b8522008415e85fb072a05d40c08157037e21ec1f6841b07ba01ac22e88e101b216b420581df088e0b441bf8c3719f60bc42b28a0b0d3a1a1c1b0801b08f2280c0e0891f155a02441c141c18e5632b20dfc1bf09ae19342e586a10dfe07041af8d00838306fc32686a10c1506fe2e681bf0c82153c2af41bf8b9a1c142b1855e830f0e4438a41798d2a1f8a0afc8631cae07740df87be82870824251857d044a1ad44f9412b82be03d2092c0390fcd04660c98e8d0cc9045605b80ab1112085c0e0812b0fa1042e5ef827d18f1034e37b898281631b0c17083048087174c07c80d30dee106c37c86ed0dae01cc681806f008604640bc8253026202c40cc83cd0942042c67284cf0f7e1cec70c83af1125042e41e88af146a250a021c0f90ba6034c37b841b0cb2195c37c86ed0d7e01cc36a810b119a1fe420583db00860b62085c0f900e6034c32b865902861b542e9827900de10c42e886f90dda1bdc07c82d881a703e4039833101a6174c0858609150a36f408a86d5096a0cc407c835f05950456175810b81f201cc19880d30ba62134681806f14a6293421a8dcd021605e412981f1022a0d4c1af8c5d057904560f884b4821703e4039833101a6293452984351b9a174c13c806f0daa29144858e8881a7174c13c80f900e60604328846b0cba05d420d80d30b5a098c2048cef09f5034e07c806f00e6174c13c865d0c8a19440c080d313ce0d4c07ecaff0585034e2e9852501f201cc32e8651030201bc06980ed898a0bb2069c4690ff21974322818708d6060407c842706fe091c6de836d03963532058c01700623444345841f0e2e0ea2054c61b0a8a14e2020cb8b07ce0102042c02901e9010607e8cc11716034c0588da31d2202a4746894109d60214274844509da006c1ec80ed08d611a40d584a10d8e014406980b101da11ac6608b8b07b2368c2768e9101523a344a08469035613ac04284e9088a03f4250818703ae010467740fd805200945c740ed9ba23302069cb8b19823a34054845917161ae466040b180522baa054ccc101f2034c0548b8b1982106c1f380b081a703b45c58cc11d1a006c07e806f01a60b1c08583d90815042e7488c4081fb03e466040ed85ee3302058ca171ba102a66608b8b1d1a021420b801b1ba20614688804d0f621eb45098e0306160f641f38413074a13b428b86c91a321c2c248816c810b0fa45c5403d8b921522004c013001a03b407789f1009d000e001800905d62a6a004c71500060fa45918085021609f462c850b004e09ec24287890f1e1e5466d87cf016202a4004855509e6159c629807f027e0f2462a8479007a27b405684370c66118c24e84de801312143c787cf04fa173413d80fd015a125c0048591049a1a743538cfd183903f6242878f0f9e1e2413e85cd04f60c5c07e8d010d12141a07ec79504fa00f462a83dd18a60994092403d9af23a7421b8c510a423a7c1d98b3f007a35ca058c5cd0a1a02c42a48a5b0d3a1f3429240b187ba314c242878f0f9e1e2466d85cd01fa315409f85551c3a1a7435380b081fb04542aa80fd062f176c092c2e1189504562868e1d0d121a7435385dd078a298462540fd8a161734273851b1caa0eaa004c5d7062e3402001c00307d21c52001c0f502160214591850b04fa31640dd89670f261ccc004800301fa2cfa085c3ed0e29021638a83ed0e2a2ea41f4812504f60f745e28bcb177a17345d48bbf073e03d42b080850e6a1e243c78cdb0f9e0f2423d84791782042c08a84331772340434485dc873f2ea45df8561010a2f145e58bbd0b9a046467f878919b60f241e3847b08f20fec5e0839f01f2106c6e8806f0d9a10ba1cfc6830cf63432092c27b0a260f745df8561010a) (ReplayFast.packedGroup 6 0x27e28885510cae115a024c25b082a24dc12d8021082a212423c8049082e037404f8421134222d41c7817b0f2e140466b409f84b6008420a884908f2012c22c80490822105c0cf8df30dd21e0c3c0873d0ef21f7c2dd84f90a7a128448d8aa901922424493886b0ce60e3c6d58579090604dc133870c80ff0dac1b6841507b20fac1f3804901f233045f381650e921d4466d871f01722f4c4898bb28097012c12d83aa8097012c174807e80970f9c03f80c50072012c1f48d191bc20034192805d06d60aac11f809e809703e41f4804a818b0e9427684e900fe387c12d830b07ce0f6420884150b4e0a540628e3b048206a43fa81131a3211f40d5816c822701fc12d830b07d60f641f484150042105c06e8af706a1031607c84150042031457b8a5e818b01fc70f825b06160f9c1ec83e9082a34646f0809f1bfa05b204fc3e7082a03e45f38530810721c4422885f171a21aa03fc25b0042105403f80ad0822020c14687ae810701fc208841501f2020c40b8937004221ac10683890ef63494484895517a22462041c4111266105c2d38961122a327c4a7407f843203e40f083ab01f2023403f866514de008430f841508220a344ec8d6107ce0fac1ec80eb01f6052c75d849101061ed425080f907ce00fa041c14b0106031c1a0875306d60f5a03fc25b00422b6a024c04906160fa407c841703ba01241f480f900fe09545bf407f84ae012612d83eb07b20fa407c841701ba01244a2809f16fe2c5c5b6807f07ca09ec63283ca813f0fa41f58049018a03e44a281a307b2037412c8cbd196e142403f8113036a10a44b5809e82270fa41ec804904b232dc0d18cbd07d606bc06280f9128a096c20884150042105c06e8849022602cc13d87ff0e3e1d443db82e71829044e155829b12d607aa062c25917c101261f583e901f2105c2d7804915662c5a024c1af082e364c2d7851107ce0fac1ec83e901f203145b68b69167628cc03f804910fe1b84595899f02020b6c5a740c5835e031420b85af07ce0fa40fa824b1889031628884170a9a044c32385af0612029c12d83e707d60f6420a80f910fe031446f8d45001e0f5409483710bfd07d605381af022607d4335825b1266008420a8849014e14ec1f484170fca25cc4b888a113e613f44bd41eb882e0e7c47241af87d203e420b81af194a07762d78bc8835f03e41f48e3283470fa407c82e916c202f412c8ca4833f16542cb88ec833b09ec00183451ad905c60b88d9906b62a3a0b8c29b15e90596282822a829f174c426413d8d2e144c2e3413b84ca1a0a087c06f08ca340c0d94103870621c205ec2390ba602f206fc2e5020502f606f813d06be037c160850f0f9a153429584e3082a192c31f85ef027a03e409d8cdd017a1dd41b582c101f603ac5f382ff0f5e043c187413d8eea138c22f413b8eea143c6de82e314d504765ba8ba51625037e32580bd0eea138c2878dd10f9a36f42a68243011a205c29582a90d36242c0f480df07aa068c0e540df86b2023205ec0df017a046e147817482071dd42718ad1011a0ab40a740df84f202f6271877504dd02ee54583ac814b0844103881e813702ec1f68b610136037c0528b0c817702f405d829116c102ee04d80df161a15dc05d83f881370f9c1ec8b5d16ae138c04d40df851e02f6271808c813729bc1f583e901ea2c345b08023037601fc046827b063a026c38c8b5919b628f46e384790022179205dc3d90ba602ec1ee8b6081772d4c6ae87890f2a143c6de8b310f521f342a68651036e14ac0568b550c621d2c5ac8437091617b2052c3db16ae174c2878dbd16622d4c6ae878919b601fc51e89c90ab61e343ea87930e421e54281802713861ea43e682f10a9a06dc046851b0a5619ac13d84e716aa20e466a857f121a0ffc1fe80490e96067410286db0e0204f430984b68137040c0b8407587c6359a022c70304550026022895f065e067c1b080450012219c37c8961013601d448382a9014a11641e140a58012256c4b0819f1bd21f0c39386f90012219c0228361065e026c03a89070552237422980de80eb18741058597017e01d422c86670a7601940524075817e37a43e1872700e9026e0cf80450012219c1b0820b12c2026c48380bd035e02ea05ec6e7108e252205dc6e71c4a395c6f4885106da341a04dc19f12c21b9c022800910ce0d8410586f9052a0aa404d888311de214445f813b1bd228943cd87c10f7a1f0c18988eb0e6e1dbc39388cb0b5a05940718353086a047408d81dd017602f4469866b0e121c1c19d833d0ed21d6416684e504d5026e0cf89610dce0114004886706c2082c37c81af1156211c032813b1bd228943cd87c10f7a1f0c18988a70e6e1dbc393888d0b5a059407180df06a610d40ee80bb017a026c447866b133e040419d41af833e0114004886712c20d8c30a8d070d4626020cfc19f06be208a0cfc3611036011441e83631082050c4b040af80d6000a03ac95b01c501161b0836306be0024433840d033d0026004804500ea0d844b08009008a088437c881b057a0d8c45786e706fe22341bd8883116215f43fe849b094202bc44783f30cde22ac30b85530b26165445380d9079a12bc47081af1c521242057c5bd0d660f041cc88a6808b0d9444e4009875e00241b3896480130af41b181b500ea0ebc47b884112c2)))) (q (q (ReplayFast.packedGroup 6 0x386206fc0dd061600d44b2859902f205c430f863501bd05e655580d682e30c3444540df8dea199c33185470a8a170433e81b681bb00d42638639093603741be863881bb035c5f34043829200ac1fd841b0dd611641c380c101ba010c6d88061037e0ab409440dd805620ba021c043070e0db415c404381ba0fec20d8459070e25940b88149008603046d88b8d00c206fc44e4043829208443d683a700860c2c1c68db1171a1e0c03087a3037e100c44340438c3a00d437a86370cce010c06f819282e30fec22c838702de0c2c1468d7682df03744ad8db082cb0dbc2e9861d08fa0f842e2830b0be2050431c414b8826052a0a9c95712aa116c4a8414b870e03044c98a94828b31c41c482111069050e2e689b90c72116424d86b105d20bac46e8af700de064a0a0c679131d04de4b08417105d040e2e6840d129903be0818844810f03bc0438e5a824f03bc29f40f986d601bc46e40db927603e44ba40c386a60d8c1b08085882e029a037c2c700de174c00785cd01120a0c0ef407b9a06396a037c0510f0e09ec20b806f00a20a6c6818dc880df003c2e985cd032d015e15880c0801f09ec0ba80030b9a015c297800f003a29bc16c40578186174c2e685c30852148c2d8880b001e009c3168046801f09ec0ed84171a06103c2ea800f0562088415780db00f609d427f8741024d003e2e6827b082e340c71489d50baa0414306806f0852003c15c829d026e1a2402b89bb068a067427581b31b4612a41fc40578b9a174c00781db0826105c2d88401003a0214297843d1016077c1fb83a106ee0e2c2ac855700ad04de007827b0253104c20b81a0824b076c4d6840f07c211a43dd40c384f60492007c00304f6003c2758da30185003e0ed82171376013c1ad827304ee003c15940c38b9a000c2b980c307f212c4209836102d9049620b8d030b9a1c54714840f00a61754313411998760934657411795de0534664847481e707440b780f282270a142fa40fd853627a2070c0fd1265030607e8413062a2b6c49d843d126e103c18583071262030422c87f51269030620b88290182084c0a3830b09a21e6c3de87c300c2093c692872716062a4c07088ff07ee0ab446a40fd8636258a07cc599114503ae09883be81af04c426540c9817e0304482406b961a09f459f4039860a01aa010cb7d1881000601c8333000236bc1f38a1700420b0c14280d7083500e61f483d9019200e41f38eb70302285c2348a6f128221fc27681ab02620704238403994de00e421c40c981d60f9c50b802107b2106c00080c901f23a4408940f988d203e425d802107ce285c20d840700020f64064818d059e1124176864d09d20e940078021060503e6000802107ce285c20d83d90192102c2d285a90c9d032623483e70e8e00cc6d18e911d1a045c27680c880030b8400040d787b22662000c00101ae0cc408c40d785be03e2000c2e307b200841f38a17083611a46c783eb01ae044c07e80010f6a0cc458140fd89260cc46c5400187b200841f38a170836035c0008333065613841a589988003035c01083e7142e106c08983d908d204340c68d8b1a1e03f400081f1081503f60108a1708360b3c0a28def0cc2102c37c83bd09e203f2089c3d908d2062c6d18e8d1bde13a420583a90779035e01083e7142e106c06b80d903ee230c17a818c81f7142413840f98a2e368c0c940eb83263a3435c40c9928210b2062c9df105102b64c9846d0159029e2d882b70d4a208204fc02b0581025e34f81cf096501761248b3c80972bdc4dc40498d5e000a015c04b012e0aac015805d082a027c5f38e188057031402e8021082a096c42480a7013e00ac02484111122128c2cb86e7099e33d43de82511a4a2a4c4984049804221da015c0c500ba008420a825b1092029c04f8097009203e4442890310aa00ac1ac88fa8057395c3df87db0e76128c2f483f50cde13346d48d5f0af602640158d52818b017420a8be7082a096c6bf40a7813e017412d8021082e25ec450886d12720c645c6409f84b6029c20880c9013e291c3bd8d25063210544aa809f018a01740108415109203e42ca8afb0a7603ac4848bd1152624641168325167103ae155809681931054010886a818b029c02e809f004210542d58849082e031456e8afa818b165420a870e813f105c0624097882e027c04b80c5882a25ca04fc09700ba096c20a809f082210540108849014e1f8c2ca8954814f105449b409784b6105c062896500ba025c0a184a31c3224e204bc8910042105442484170822025c2be80a6818b23a402e88831cae1f243c288b704b6235205cc5e91cae1efc39d84a3147e0a0440340a78172029c538889a817329c44ac40a7894605e204fc5f911c5025e70c84a3114101761b5805c80ff000c611404b882e169c14a836d0165012620a80f900420f641f583e70096012475b803910fe13ac23780eb01f604940e181ef012e15c41b5817116710126024827b00b90126024804b08b2105412d822304b601240258459082a308c20a80490042096c02588531096050430f807f15a6054c459407f84b6105c05980eb01f2029c2d7834d054e19ac1a3825f1019012614283eb01f23304155807f06d60db41ac8417009611e404f825b08b20f9c1f583d907d203e406e80490fba2254579803f0a62360c32d832509ed) (q (ReplayFast.packedGroup 6 0x11b201ec03f01b204dc01e403f807e04dc0298be6807f03640b5827b026e04f42e68305007e06442e6819714060fc41f6816b01b211640298577099206345ee41978b9a25820b5c29111b9039e0cd819680a70a442e6836100e900fe029816b026e039c2e68305035611b41b08291096612843f9803e835706ac4c980531d5e0c1425380ac835705ac2e68008826f163c0d54099826e02620d5c5cd06c601d2073c5cd052201d41b182910b9a31d468083ed060a014c6c2808d027a11b44a083dd03550266672809901cd06de00488d683230b2c03a403d852200f20b7c3050de6014c49240d985220c14046805385221734029801b060a037c1ee849702d629d41c9839507522874167816f05ba0642029c5cd01be06dc34e86a70b0e163406c85ad00a6127a0dbc2910b9a02ca0b7c29100360c141e1416b852205aa09ec5cd0279040e0b788e681b316b406c8102831306240004099842202620dac043066905160148044805700ac0a241038056040a062c02b0189029601580a4821f00ac08741b38056083a004c02b001106be015843a835b00ac24740e78056039a0d4c02b0701035601580d4834700ac0e541a180560eda0cfc02b09b1066e0158574832f00ac1454195805611d20c6c02b0575060e015895a82f700ac101417980560ad20b8c02b121500de015803682df00ac17c416b805629ca0b2c02b1049057e015899882b700ac1fb415380561fa20a5c02b1a05051e01584d4826f00ac4154117805622fa084c02b18f503a6015846481c700ac15f40df8056106a05cc02b102502c60158820814f00ac41640a1805620ca04ec02b10690266015881c808b09fc0228770812b095458c405d967202f46df805d16c501ee0258372803b29bc00e407580560b0a039c767020226442ed8235046d01b637a808d07c23584156806c80b70b445f2404b87de105c01a8413051e05d40258ad1011a010c02d82b10182116454b405b812a03a2025c5cd00961c2c2e982e70dde105c1f5828f0a3205d42098035081e2bb433b851d1b2a27fc04c80430fae0dbc3b580731c7601d45da88728097105c0258d0300b601c2025c69b082e01ec02d804b0dde2b440ff828f0fd101ee02587d280e717342d88945165e007c07f405b812a012e17482ad0b46104c1588035081e105c0258ad11c760a8402d80ab016a045c088405b8096023456884170fd21dac02d86c30cf217946b3405b8dde041462f862e8097105c07c807a8087104c015805b061601cc021804b06fe030404e836306a6029a04ec04300b60c2c039837f018208842e286fb028e01bc0ca83270162317c082404380e6016c185804300560da422c809d105224dc0a5885f06de019449e86dd0f36054a04ec36100e616c4015809d0142208444188e306f20d4c46840a1813a01cc015805b06160da422c80a1113e206415a86dd0f3612f2050c09d0056028441980b906a6209a050c09d02be21ac4c0872306a60ac43b789271cee242204ec09d06c621c204ec35300b60c7c04e892b026e24a204ec05b063e01cc04e88e9026e239a04ec02b00b601cc185836908b20d8c4528977106e066c04e8be7030501ce15b816480b7010c499836102ca016c1448165056e016c0b2802b01422084039888281430ca401a80030c3e0282039c16500b60ca430f8035005601cc45f800301430ac42e280a080e7059402d832900560da422c80730c3e00d458682b10b8a174c04e820f081e27642b7810880b7059415b805b00560594071886b12ea20cc032889f040a037c392873713d625a431480730df6238c04e83210562171408285cd161a1c6c57440e387220adc11082b102b6238a02dc1650056016c45180e307220adc11082b11106056e0b8817881c700ac40c8213056a038c422405b82ca0adc02d40e382d627e202dc02b01c601cc0b285cd02b6016c40988350dc6256c0158a2510620c8436c8b6103da345a02dc0e315ee038c0ad809d0412059402d806510de23143e187271c560ac442b405b813a016c4b1415b8056208447a884f11ce22fc371815a81c708240b2802b07220adc11082b10ba605bc3de87c31a4a1c9c0b88179104222f405f80e300c2103c46d8ab5167105e611082b7028e0e44037800309820c9a0b8c14708520bbc26e416f87220adc158816f131a1b8c4b1416f88b20234118806f0ec905960218932829700ac02180e71052217c032814b1012054e20789308297010c42f8891126e1c9c3e18e5713f224f449d81378ba6280206fc809081e2552021c0430826257a025c147026d010e0258043028e04dc0a5404381be26e422c8043098e054c19581650f5d054e19180df11e226e20a5c0df1372116431c804302a605bc314814a82df126c37784c71c2228dc13181410209054e2e98dce81bf0e1c18580c10ba6187c0b7404381be012c0a38043061604de07c8b028087012c0a380df00561bac10a84c7071a26e406e878308b21f140df8061008620fc6d8840f02a5010e06f804b028e26e422c81bf12ca18e424e849b01ba04c426387f500861074265840f12a5012e2638387026e030402541378c3e04dc18585d302df18d41f041378dd616c4207813702de253a06fc02b0dd625942cc881902e2037c15a8845063236c425e4171898e0e1c0608be70c71037e4b280df035a) (ReplayFast.packedGroup 6 0x10403782b711b90106023840f0ba6014c01a806d00e60dbc4b28031172e38ec020404780da014c2e9803500e600c421482831441010631680310b9a16c44b58ad90fd60ba4173852100b60104023869101020f9c08540738b9a2514214807280db104c029836f12ca010c1b5840f11aa2324471830d01ba01b2039c0310b9a01ea036c0b111aa236c08b89be80a701cc0298413052e01b422c85d30dea010c4b2891b00fa0ab46338be701cd01f61da8c490be619ac6a58be7126e14dc5b8407380a61714198819f064a19241858413052e103c0368e3b08b2026437a81bd0252020c1568359047e176427b80c5001a004c0cc87a100ca0324221813302d101b602985d3082600c42e685b100da2ce44a2830b052e04a4156811305ce2cbc02080fe80db01b402985d30b8a1bd42098dd10b9e0bdc0c0846903c61b3c665861900fa01cc0d880ec80fb060464c4073896603c2036c0530b8a174c20786f5082600c42e686070caa160c3208b39024a0d240a580a906ea160c3408e4080a7014c2e9807305d201b2029c5d30cca0c2c02984131afd01ce02985d3082601cc332830b1afd01ce2e985c500e60f6c2e78dd10dea104c49f8dd71ac21a3c367849903ca2aba039c0530ba6171437a807300fa24fc6b0407d886a17c40fd821a80e7174c038c93f0cc9014e2e685d30936014c30385fc80a7104c5f3402f806a00ba01cc9450fc22cba018c11b006100d66e8803f01f100c601a8391006100d601a8039036a00c2025ca9f154100e6018803f07220c2c025828f025100c601a841300620d841478ad105720a8401883ef015602d40178195029a0442018c28f009600e4018812880730304018c41305620a3c0a9808d026a2b4411f832708ed00be01f802f0bbe03aa017c03f1605003e0e9867f028e041a001c02307b60f7c1ec8dd1029600bc13d800f000635b4059807508520a7c14e8e29033a0d541ab8395044204140748643018e113440281a301e100be5188024805b008c20985cd005e00941cb83f9093600b40218e0f05620ab44bc402d804a00b401880250b9a16c40ef875f00e500be0188025004600bc2d885cd07be19a416381df0b0201ca017c0231ba2014c011802f0e7e00e405b80d903f219a406f81a5034100e601c802280a7008c6a18039829601c2018c0231ba200c42098039039900c60118279004637443348787083a01342e980df0aa20f7c17e81e30012024c0af40258046009413c828f006100e61f7879c806305d413c4025803a008c0128bbd0cd21fda012c01d004a022c6274025803a00940118039191a098468a87490e9a33643ea81a8804b0074011809100723234029828f177a00c407a8285189e06ec64481b9004a0f6c64187f7045a345403e87490ea2336466d871f11522724051859b04521fba018c01d004600c43be87f680a70074029828f1779014e00e8023050a009401c8c8d0122313c6a88ea68073024464583f10072313c1488bbd00a6220c3cc874919b6336401e85cd07da0f746448c8303761f1c2b0813f01ea0a5464280e301ca089a048c09107e202ba048c2c9011710a43fb4027803605ba00ec023004e3a341f583e70f560074048880b0436013e348804e80e730b41268c92804f008c43d8e8d0f56077a011c02716a6008c1f48b608047048404d806b01162c3459f8023052a1f82011cb3f0242009c5a9802314de03d2011c02716a6008c1ec8b568047048404d8b5f0aee01cc2f9805d07a62d54290822d01162c343cc826d0aba00943cc87e10736299c6f880ff0ea202fc33885b30e3e0a640118dc50ec104865b1808b161a00942bb8073004e2d4c1f383d91b36248c5ab408b804e0fac5a94073804e2d4c1f58aba80d710a459c40238376008c0904027804e2d841f8803900d628c2013c39700e604c4586808b0a0615dc55d802700ba366c24289f50f1a2d343ea8ce7067e0a146b68b5680e701cc0e8828f026a0232045c3ef137a2c32039c3970aee04dc57484290aee04dc55d8ae915da024c045842304f603d45a9850315a22cc4369809b0a4a2d8c67f878900e608cc7348b4c826f28c45a94131961a2cfc01387e115a20a54059835f013d009e5868131045a2d4c0138503073a1e243c98cd90e4204dc14188a910b2370405f8299040a1c4a098cb0d16a604c409bc429167d04c601380fe825f202412c8d68800b05640028604822b037c1ec8a0480db01b45684001830a000207ec5cd06b9036605a811481af0c1459c409b8eea026a068c6cb044902ee2e6870a81270a1c702408f8b9a3402034c5cd18e900160118004809f141468a817d1be100fe01f84ab0962013c198813106460d6c0348e2313ba1a1c3f88e61017501a61c88d4306d60c2c01f849b12f20d6c027833103aa071c01e806909c2023c03dc3cb04b225aa034cd43007a04c47308993012616d2027c323007e173c198849b07220c2c6a1807b042e00fc0e3804f02e6062c0ea813101a21e9c034862081a3103c1dd4069807e071c19881d5042e04c43d3806909e2103c4ca407b932634fa01fc5d31a860dac1b7807b007e05d42ef81be80f70e4418580d702d900fe1c8835b06460c2c22c82f7007e035c097803d043e042c07e8530807f0e4417b817705b60d6c198807b016a034401f812f05720a84298403f8686))) (q (q (ReplayFast.packedGroup 6 0x1e043ef805b00860ba416d836b06b20db433a812301f600a40428964805324cc03a855d0fc2017c36882470f6e04042ed87490e9e047c66c87cf04d21fec6824021861602243b187e1001500461c48bfd00b1002e6f1825704923092002c00500fa3a3400280450119001605e82390016011475b85111d1a001401486590102397c668804700420f141ac83d5009e14446688659008a03dc00887af149207dc04140118a220e940088047008a03dc558840d03ca079c0f483d908aa010402b8492809f3a3475b80451cbe121c73884a50f5d00a6014836d12c900a60058eb7008a3a340c980050052013c344803d85da0b1403b40299d6e0bb416280451d1a064c002800b00460fac1b6836b06b203bc0b089c1050a0a445958b1b00de1f82002c00b04f6011475b8e8d0a7600145bb8b2500520fac589803d05da0a1414882c5168a027c5ba403d860a00f2002ce8d01ee0114005823905fe0c2c04a805b12662ae43bd8157041a1ba41bb804715ae09ec0328063001a0fac19281650272059c356806702ae08742068179014e01e400240959d1a03dc022800b05fe24cc185805b0a76109405c8ddd1ad217dc435407786d60d64077404f82c604aa005c0450a2202f400540458fe203dc746805d012e09ec7468eb707d6330407b87f109c60bb41ac82a50a1208ac3a787cf0ea21cc43a487a5050a0b1429d809b008a02540278077013e0f9c637409f8a1208ac3a8871f0e9233640a280ff0fc22694753868d1d021dcc3ef8d08812b025407a40458136025c13d8e8d1d6e0fac66080f70fe2138c1768359054a1424142809f170e011434883e7171d027e284822b0e9e1f3c3a887310e921e941f58077173e2f041278b1081371fc47468097052203dc5e4408580b624ec45180851251025e11c808105ad002e1c88239029e002a048c0cd02b9022e13d808b17222f7441d8bd48117140413d808b06722724348879f002a0a143ae82950f8e31da045c04f196901ee3f08c6280e71654669403d802a0a3c14282950239002603d807500120204039803d006e08e40ef408788ba00b201ec27b011601d413d808100d2369c01b802701ad00de13d800f007a021c6a1800904f6025c1808037004e06b409d403b84760bb4068820112fa041428a8a8300763992043c0870121025e01b827b06160c14009829b012d00f6043803d012300dc04b825704aa25ac13c83ca810f09ec0f6403784f6004c03a8391012200dc13d836102a6002404d84e9010e091463f8472813701d401b839506c60024151847e812319a413d8090806f09ec00780130fda024c1a982a3054200bc1ca839305da0344082810d098a0bec10081c5047a12fc01b80cf0cfa002411c83f10a31025e13d8187001d021e1108093010e337c0a9824509c62ce2049c0f306c204d4093808c812300bc046408b8012003a042c66f0f15020e020800c81030db41b1800e80ff06a4454835f00dd01f61c8800e80f70e4403ac27b001d01ce4b2857d00b501be14a80148007000c0c4400180060002036c003036d019e001811480b7000c4b040218006008202cc0030149015e00183848013000c0044055800607ca029c00301a9012600181a2808f000c6c9404380062af2020c00302e100fe001834e806b000c501403180060422017c0030d0900b600180de802b000c04f4013800602ca007c00300e900360d780038ba6010c01f80410826000c0068061006a01bc009800f06220d8c1a980848027010c15b801300820c52009c03f001a01bc0308003001f00fc1ed802c801b003415882ad007e023422c80430082104c01885cd1672076456c831100fd00360018043007e0104209802f056e2ce46508cc7048208fc27484ef09e214d419b800d0026005402c805515fe025c18a80ad0b72019c244800e805f00fc02084130062173404682b908ee11b411083530292137456c841301860ae2001c043007e00bc02380530082015c00140478082104c01f802f008e023423680030086015c02d4047808e000a017c003008601040aa803f00de00d400180430082104c188836305621cac707821a800700fc001806d007e010420981fd005e0124441808d004602b402180311672114409d8ca1198e1cac0dd86ef06c603d426182b905d604b438e867f091a02ea024c06d008600fc01885cd0092014c4968b38809300fc01885cd07f20124568406d807e104c02080ad00860ab4001805300b717142ea840f007e00c42e683f915a21014120823f02a2312427484ef001a004c18b806680a73af459c404780820adc060403f8722104c020843d00860cd401f80470616103c09485d500b6014c46e405b92ae027449d8103034d014e0208043066a00fc185841300b60634029815a80b70c2c209805b126e02840e4895480b701040218335007e0c2c49980538082104c31c81410285011e0218041056e0cd401f805306da104c1858041087a103c04c804312ca128406d82ad008e18e422084ce808f24644aa896f008e2422029c5cd05d217544ff84130616113a023c66d0c2208ba001c061004a0e5c01885cd00060fe2020c0410722174c02082b700820ac402386f500a60ed402d822106fe17641758d8a80b7011c01880410562014c1b184130b9a016c56c804303b1016e0468459022e06ca029cb39008f) (ReplayFast.packedGroup 5 0xb40178003064a05ec1f383d900ce007c5028025000e1ba40998739017204bc432402f800224cc00887830e520a5402d83d9140a063c2a0803f013a255c1038808805b0e44499830b00221dfc3b682e9005a000c192817b04b2092c02d81651cf20f640338ce1140a001c4a8402d926600443c087df08b2016c4b283d9140a096431e807312ad00964f0872f1685007e58b86e11d4e2d2200ec013052a00140008b39027607b400e4019803e001400082db07d20064009829507d60094214813b003b0074013c00104ae09545a387e116fd006600f83e9000a0b6c147828506be005414a8019003b0074010c0010276096465287e118b500661ac801f05b60b8c1af802701a2006466380e1000a198437b80670029006600f83e906be005416d82e3050a009c151828f05c20b4c16a80e1047a00140698005128200040108d8b003100861af893304f60c640104027803e0014012c00116710066033802d079e0f4427a83a30031005e000802904b2005a00fc2e105c6007c0178033003e0a3c00783870016009401b806d0471009600088d919621d5a00fc2db0002007c0c9802701960f0c004828506be34e400a8749052a33640128033801228c2012c0090002064c0148025004100a65878b6711522d02013c0011249009669e8c068043213c1af836d0079007e000801f01020a4407e808f00d2004c0078b3900d612b4151835307260e5401d86f0803f00240658d390e921d443a68cd90f221f5400d80cb0002007c1ce401b803609546588bbd191a10a403f8c4e803700040118b0f16ce092403f8b3308522d02005c0910003046c13c8061004e0004012800b00ea28c2000c00b002a009c03a80010236095c014801b14620082014cdd1004e002c00a800f01c20db412b807500022afc0388987008201443a2842b0d7a0dac1718e11198e012402984a11959008614a80210fed009e6e8830b001624cc030800f06620dac008877f0eaa009c116803504b9009e00580751ba20cc40bf8001001e0c1408d802705d228c4499836d00aa0b6c00a829502ae1094065811900522c82013c00b050a003a005c027001600ae01b8a30804f0d7c0098295001610a46e8832d004e000408d8061004a095c13c801680430a6c00bccaf00f62f32005cdd1065a009c08d800b04f2077c4de880a8017000408d82790fed00066e8811b00c20e5c002887b00660004110832d06be0d841a9802504ae09243d581df1016004c68a82950e921f8466d800b1ada30fc1d88479021d0006019887b000a0e5c6e881570236018468887ab009a0054007828500820a540108593004a005c00089330056)) (q (ReplayFast.packedGroup 4 0x204001814f1511000e000830507d200cc005400180060004002800f00320044003809305da17cc05e805d0056002a003c011000600040028013052a0a4c0048007017a0032003c00100d6001a008c003000a0fac00e400580fa000e147800304f60004142835f002a0a540038005017a0a4c006c0cb04561d243a8874d19b21e443ea839d0035001e000813b004e0084011400384f60004142800d052a000c00287750526032c212822b14621d2466c81830051000e142800d052a09ec00082e705d2330407d822b0e92336400b82e9050a0dac001800d052a0e441858001003e0cc41928d6f000e331c01c8a20800f24cc008877f0eda019c37b80070cbe04cc30683e7156207a4020822d05e6245200fc28500060b9c000836d06d600341c8830b0032007c1dc83d907ce009420681d7009623e2012c93300b61ba44b280110f021f7c06d80990a8233c42db808b04a5007e1c8830b001a019c206803080070a14006827b00020dac17382e906da330407d822b0e9233640018295002f28c400b400385d2116400680030772007c1928007198e021a00fc39112660c2c00887810fbe1e0c394805500b626e431e89751146027420682071bee255a001c00105ce330417480fb04561d343ea87510e3e0e44499830b00221e0c3948459001a) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24274 : (runProg 6 (evenMask 217) (s24274,get4 s24274 0) p24274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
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
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h36 h42 h82 h84 h88 h90 h94 h100 h102 h104 h106
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4561 u36 36) u42 42) u100 100) u106 106)
  have u81 := (R (R (R (R Z4562 u36 36) u42 42) u100 100) u106 106)
  have u33 := (R (R (R (R Z4563 u36 36) u42 42) u100 100) u106 106)
  have u97 := (R (R (R (R Z4564 u36 36) u42 42) u100 100) u106 106)
  have good : Claims4 f s24274 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z757 79),Z6082,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2001 u40 40),Z7115,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z2992⟩,⟨⟨(R u1 Z206 1),Z5052,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1086,Z6438,Z1086,Z1086⟩,⟨Z2312,Z7573,Z2312,Z2312⟩,(R u127 Z3164 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5457 u42 42) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1388,Z6706,Z1388,Z1388⟩,(R u49 Z2546 49),Z3317⟩,⟨⟨Z606,Z5824,Z606,Z606⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6882,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R Z2776 u38 38),Z3617⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4789 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z790 79),Z6150,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R Z2104 u33 33) u42 42),Z7299,(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,(R u127 Z3056 127)⟩,⟨⟨(R Z269 u38 38),(R (R Z5154 u36 36) u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u88 Z1161 88),Z6536,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2358,Z7682,Z2358,Z2358⟩,Z3214⟩,⟨⟨(R Z481 u42 42),(R (R Z5637 u42 42) u106 106),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u90 Z1421 90),Z6739,(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u49 Z2597 49),Z3380⟩,⟨⟨(R u79 Z645 79),Z5870,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R Z1737 u33 33) u38 38) u42 42),Z6927,(R (R (R Z1737 u33 33) u38 38) u42 42),(R (R (R Z1737 u33 33) u38 38) u42 42)⟩,(R u127 Z2840 127),Z3680⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4888 u42 42) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z965 u81 81) u84 84),Z6260,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2217,Z7389,Z2217,Z2217⟩,Z3100⟩,⟨⟨(R u15 Z309 15),Z5321,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z6588,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,(R u127 (R u79 Z2443 79) 127),(R u127 Z3251 127)⟩,⟨⟨(R u15 Z531 15),(R (R Z5733 u42 42) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1479 94),Z6783,(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R u20 Z2665 20),Z3460⟩,⟨⟨Z702,Z5980,Z702,Z702⟩,⟨Z1871,Z6976,Z1871,Z1871⟩,(R u104 Z2891 104),Z3760⟩⟩,⟨⟨⟨Z141,(R (R Z5005 u42 42) u106 106),Z141,Z141⟩,⟨Z1025,Z6312,Z1025,Z1025⟩,⟨Z2261,Z7445,Z2261,Z2261⟩,Z3119⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5377 u36 36) u100 100),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z6664,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,(R u49 Z2514 49),(R u63 Z3269 63)⟩,⟨⟨Z581,(R (R (R (R Z5771 u36 36) u42 42) u100 100) u106 106),Z581,Z581⟩,⟨(R u94 (R u90 Z1538 90) 94),Z6827,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,(R u49 Z2719 49),Z3538⟩,⟨⟨(R u15 Z736 15),Z6026,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u102 Z1955 102),Z7034,(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u113 Z2940 113),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3883,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z762 15),Z6092,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2013 104),Z7136,(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R u90 Z3006 90)⟩,⟨⟨(R u65 Z225 65),(R (R Z5095 u42 42) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1106 88),Z6454,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2328,Z7648,Z2328,Z2328⟩,Z3177⟩,⟨⟨(R u65 Z437 65),(R (R Z5469 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1393,Z6715,Z1393,Z1393⟩,(R u49 (R u18 Z2550 18) 49),Z3323⟩,⟨⟨Z610,(R (R Z5841 u42 42) u106 106),Z610,Z610⟩,⟨(R (R Z1627 u24 24) u30 30),Z6889,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,Z2790,Z3632⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z4849 u36 36) u100 100),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z810,Z6160,Z810,Z810⟩,⟨Z2121,Z7333,Z2121,Z2121⟩,(R u127 Z3063 127)⟩,⟨⟨Z276,Z5166,Z276,Z276⟩,⟨(R u88 Z1210 88),Z6548,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u102 Z2382 102),Z7687,(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u94 Z3219 94)⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z5670 u36 36) u100 100),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1427,Z6745,Z1427,Z1427⟩,(R u113 Z2622 113),Z3397⟩,⟨⟨(R u79 Z656 79),Z5914,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1782,Z6934,Z1782,Z1782⟩,(R u127 Z2849 127),Z3703⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4917,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 (R u18 Z972 18) 20),Z6272,(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨Z2224,Z7396,Z2224,Z2224⟩,Z3107⟩,⟨⟨(R u15 Z320 15),(R (R Z5342 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1248,Z6600,Z1248,Z1248⟩,(R Z2475 u40 40),(R u127 Z3256 127)⟩,⟨⟨(R u79 Z545 79),(R (R Z5737 u42 42) u106 106),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u94 Z1483 94),Z6791,(R u94 Z1483 94),(R u94 Z1483 94)⟩,(R Z2694 u100 100),Z3488⟩,⟨⟨Z708,Z5990,Z708,Z708⟩,⟨(R (R Z1896 u33 33) u38 38),Z6980,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,(R u88 Z2898 88),Z3764⟩⟩,⟨⟨⟨Z172,(R (R Z5015 u36 36) u100 100),Z172,Z172⟩,⟨(R Z1045 u17 17),Z6332,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z2278,Z7465,Z2278,Z2278⟩,Z3123⟩,⟨⟨(R u88 Z382 88),(R (R Z5381 u36 36) u100 100),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z6676,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,(R u113 Z2525 113),(R u63 Z3273 63)⟩,⟨⟨Z590,(R (R Z5775 u36 36) u100 100),Z590,Z590⟩,⟨(R u94 Z1542 94),Z6854,(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R u113 Z2733 113),Z3559⟩,⟨⟨(R u79 Z744 79),Z6038,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z7056,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,(R u113 Z2952 113),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4740,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z766 15),Z6112,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z7165,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,(R u63 Z3025 63)⟩,⟨⟨(R u65 Z237 65),(R (R Z5138 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 (R u88 Z1117 88) 94),Z6472,(R u94 (R u88 Z1117 88) 94),(R u94 (R u88 Z1117 88) 94)⟩,⟨Z2342,Z7662,Z2342,Z2342⟩,Z3194⟩,⟨⟨(R u65 Z449 65),(R (R Z5598 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1401,Z6725,Z1401,Z1401⟩,(R u113 Z2570 113),Z3327⟩,⟨⟨Z614,(R (R Z5846 u42 42) u106 106),Z614,Z614⟩,⟨(R u94 (R u88 Z1643 88) 94),Z6898,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,Z2801,Z3639⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4862 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z923 20),Z6234,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R (R Z2133 u97 97) u106 106),Z7339,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z3082⟩,⟨⟨(R u102 Z288 102),(R (R Z5177 u42 42) u106 106),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u88 Z1217 88),Z6558,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u102 Z2394 102),Z7768,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3224⟩,⟨⟨(R u90 Z497 90),(R (R Z5709 u36 36) u100 100),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1436 90),Z6767,(R u90 Z1436 90),(R u90 Z1436 90)⟩,(R u113 Z2633 113),Z3418⟩,⟨⟨(R u79 Z660 79),Z5954,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6941,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,Z2859,Z3726⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4945 u42 42) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z979 20),Z6280,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2237,Z7425,Z2237,Z2237⟩,Z3111⟩,⟨⟨(R u79 Z340 79),(R (R Z5353 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1262 90),Z6616,(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R Z2479 u40 40),(R u127 Z3260 127)⟩,⟨⟨(R u79 Z556 79),(R (R Z5762 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1499,Z6817,Z1499,Z1499⟩,(R (R Z2698 u84 84) u100 100),Z3495⟩,⟨⟨(R u94 Z714 94),Z6006,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u102 Z1901 102),Z7007,(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u88 Z2903 88),Z3794⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z5020 u36 36) u100 100),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1070 u81 81),Z6344,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z2291 u106 106),Z7476,(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u63 Z3137 63)⟩,⟨⟨(R u104 Z392 104),(R (R Z5398 u42 42) u106 106),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1343,Z6686,Z1343,Z1343⟩,(R u113 Z2531 113),(R u127 Z3293 127)⟩,⟨⟨Z595,(R (R Z5780 u36 36) u100 100),Z595,Z595⟩,⟨(R u94 Z1546 94),Z6874,(R u94 Z1546 94),(R u94 Z1546 94)⟩,(R u113 Z2744 113),Z3591⟩,⟨⟨(R u79 Z748 79),Z6056,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z7079,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,(R u113 Z2958 113),Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4758 u36 36) u100 100),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u79 Z786 79),Z6132,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2076 104),Z7172,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u127 Z3045 127)⟩,⟨⟨Z247,Z5147,Z247,Z247⟩,⟨(R Z1154 u24 24),Z6482,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2347,Z7678,Z2347,Z2347⟩,Z3209⟩,⟨⟨Z459,(R (R Z5613 u36 36) u100 100),Z459,Z459⟩,⟨(R u20 Z1411 20),Z6732,(R u20 Z1411 20),(R u20 Z1411 20)⟩,(R Z2593 u82 82),Z3372⟩,⟨⟨Z618,(R (R Z5850 u42 42) u106 106),Z618,Z618⟩,⟨(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42),Z6919,(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42),(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42)⟩,(R u63 Z2824 63),Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4883 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z937,Z6246,Z937,Z937⟩,⟨Z2191,Z7359,Z2191,Z2191⟩,Z3091⟩,⟨⟨Z294,Z5314,Z294,Z294⟩,⟨(R u88 (R Z1229 u84 84) 88),Z6566,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7846,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z518 15),(R (R Z5714 u36 36) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1464,Z6776,Z1464,Z1464⟩,Z2645,Z3437⟩,⟨⟨Z682,Z5966,Z682,Z682⟩,⟨(R (R Z1813 u97 97) u100 100),Z6959,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R (R Z2883 u24 24) u40 40),Z3741⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4981 u36 36) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 (R u18 Z986 18) 20),Z6290,(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨Z2242,Z7430,Z2242,Z2242⟩,Z3115⟩,⟨⟨(R u79 Z346 79),Z5371,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1287 u81 81),Z6628,(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u104 Z2498 104),(R u63 Z3265 63)⟩,⟨⟨Z567,(R (R Z5767 u36 36) u100 100),Z567,Z567⟩,⟨(R u94 (R u90 Z1531 90) 94),Z6823,(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,(R u49 Z2705 49),Z3521⟩,⟨⟨(R u15 Z728 15),Z6016,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z7028,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R u49 Z2920 49),Z3817⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5038 u42 42) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1075 u81 81),Z6428,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2295,Z7484,Z2295,Z2295⟩,(R u127 Z3153 127)⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z5436 u42 42) u106 106),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1376,Z6696,Z1376,Z1376⟩,(R u49 Z2542 49),(R u127 Z3297 127)⟩,⟨⟨Z602,(R (R Z5786 u36 36) u100 100),Z602,Z602⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6878,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2755,Z3613⟩,⟨⟨(R u79 Z752 79),Z6068,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1975 102),Z7108,(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R (R Z2988 u26 26) u42 42),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z759 15),Z6084,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2002 u40 40),Z7116,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u90 Z2995 90)⟩,⟨⟨(R u1 Z207 1),(R (R Z5078 u36 36) u100 100),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u18 Z1095 18),Z6440,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2318,Z7644,Z2318,Z2318⟩,(R u127 Z3165 127)⟩,⟨⟨(R u1 Z415 1),Z5463,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1389,Z6708,Z1389,Z1389⟩,(R u49 Z2547 49),Z3318⟩,⟨⟨Z607,(R (R Z5838 u42 42) u106 106),Z607,Z607⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6883,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R Z2778 u38 38),Z3618⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4792 u42 42) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z791 79),Z6152,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R Z2105 u33 33) u42 42),Z7302,(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,(R u127 Z3057 127)⟩,⟨⟨(R Z270 u38 38),(R (R Z5155 u36 36) u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u88 Z1162 88),Z6538,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2364,Z7684,Z2364,Z2364⟩,Z3215⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R Z5656 u42 42) u106 106),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u90 Z1423 90),Z6740,(R u90 Z1423 90),(R u90 Z1423 90)⟩,(R u49 Z2598 49),Z3392⟩,⟨⟨(R u79 Z646 79),Z5872,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z1757 102),Z6929,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u127 Z2841 127),Z3686⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4910,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z966 u81 81) u84 84),Z6262,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2218,Z7392,Z2218,Z2218⟩,Z3101⟩,⟨⟨(R u15 Z315 15),Z5323,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u88 (R Z1234 u84 84) 88),Z6590,(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,(R u127 (R u79 Z2446 79) 127),(R u127 Z3253 127)⟩,⟨⟨(R u79 Z539 79),(R (R Z5734 u42 42) u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 Z1480 94),Z6785,(R u94 Z1480 94),(R u94 Z1480 94)⟩,(R Z2668 u36 36),Z3462⟩,⟨⟨(R u94 Z703 94),Z5981,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1885,Z6977,Z1885,Z1885⟩,(R u88 Z2892 88),Z3761⟩⟩,⟨⟨⟨(R u20 Z155 20),Z5008,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1031,Z6316,Z1031,Z1031⟩,⟨(R (R Z2263 u36 36) u42 42),Z7450,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,Z3120⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5378 u36 36) u100 100),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z6668,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,(R u49 Z2515 49),(R u63 Z3270 63)⟩,⟨⟨Z585,(R (R (R (R Z5772 u36 36) u42 42) u100 100) u106 106),Z585,Z585⟩,⟨(R u94 (R u90 Z1539 90) 94),Z6828,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,(R u113 Z2727 113),Z3542⟩,⟨⟨(R u15 Z741 15),Z6028,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1956 102),Z7035,(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u113 Z2943 113),Z3831⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3885,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u15 Z763 15),Z6100,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2029,Z7144,Z2029,Z2029⟩,(R Z3012 u106 106)⟩,⟨⟨(R u65 Z226 65),(R (R Z5117 u36 36) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u94 Z1110 94),Z6456,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2338,Z7649,Z2338,Z2338⟩,Z3183⟩,⟨⟨(R u65 Z441 65),Z5484,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,Z6716,Z1394,Z1394⟩,(R u49 (R u18 Z2551 18) 49),Z3324⟩,⟨⟨Z611,(R (R Z5842 u42 42) u106 106),Z611,Z611⟩,⟨(R (R Z1628 u24 24) u30 30),Z6891,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,(R u102 Z2795 102),Z3633⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4855,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u26 26),Z6164,(R (R u18 (R Z889 u17 17) 18) u26 26),(R (R u18 (R Z889 u17 17) 18) u26 26)⟩,⟨Z2122,Z7334,Z2122,Z2122⟩,Z3068⟩,⟨⟨(R u102 Z282 102),(R (R Z5172 u42 42) u106 106),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u88 Z1211 88),Z6550,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R u102 Z2383 102),Z7760,(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u94 Z3221 94)⟩,⟨⟨Z486,(R (R Z5671 u36 36) u100 100),Z486,Z486⟩,⟨Z1430,Z6746,Z1430,Z1430⟩,(R u113 Z2623 113),Z3399⟩,⟨⟨(R u79 Z657 79),Z5934,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1783,Z6936,Z1783,Z1783⟩,(R u127 Z2850 127),Z3706⟩⟩,⟨⟨⟨Z113,Z4939,Z113,Z113⟩,⟨(R u20 (R u18 Z973 18) 20),Z6274,(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨Z2229,Z7411,Z2229,Z2229⟩,Z3108⟩,⟨⟨(R u79 Z328 79),(R (R Z5345 u42 42) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1254,Z6608,Z1254,Z1254⟩,(R Z2476 u40 40),(R u127 Z3257 127)⟩,⟨⟨(R u79 Z550 79),Z5746,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1490,Z6792,Z1490,Z1490⟩,(R Z2695 u84 84),Z3489⟩,⟨⟨(R u94 Z709 94),Z5992,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1897 u33 33),Z6981,(R Z1897 u33 33),(R Z1897 u33 33)⟩,(R u104 Z2899 104),Z3765⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5017 u36 36) u100 100),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1046 u17 17),Z6336,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2287,Z7466,Z2287,Z2287⟩,Z3124⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z5390 u42 42) u106 106),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z6680,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,(R u113 Z2526 113),(R u63 Z3274 63)⟩,⟨⟨Z591,(R (R Z5776 u36 36) u100 100),Z591,Z591⟩,⟨(R u94 (R u90 Z1543 90) 94),Z6860,(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,(R u113 Z2738 113),Z3560⟩,⟨⟨(R u79 Z745 79),Z6040,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z7067,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,(R u113 Z2953 113),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4741 u36 36) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z767 15),Z6120,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z7166,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,(R u63 Z3030 63)⟩,⟨⟨(R u65 Z238 65),(R (R Z5141 u42 42) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u94 Z1122 94),Z6474,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2343,Z7664,Z2343,Z2343⟩,(R Z3200 u30 30)⟩,⟨⟨(R u65 Z450 65),(R (R Z5601 u42 42) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u20 Z1402 20),Z6726,(R u20 Z1402 20),(R u20 Z1402 20)⟩,(R u113 Z2572 113),Z3342⟩,⟨⟨Z615,(R (R Z5847 u42 42) u106 106),Z615,Z615⟩,⟨(R u94 (R u88 Z1646 88) 94),Z6899,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,Z2806,Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4864 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z925 20),Z6236,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R (R Z2134 u97 97) u106 106),Z7340,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,Z3085⟩,⟨⟨(R u102 Z289 102),Z5184,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u88 Z1218 88),Z6560,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2397 u106 106),Z7809,(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u90 Z499 90),(R (R (R (R Z5710 u36 36) u42 42) u100 100) u106 106),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1439,Z6769,Z1439,Z1439⟩,(R u113 Z2634 113),Z3420⟩,⟨⟨Z669,Z5956,Z669,Z669⟩,⟨(R (R Z1789 u33 33) u36 36),Z6942,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,Z2870,Z3735⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4950,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z980 20),Z6282,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2238,Z7426,Z2238,Z2238⟩,Z3112⟩,⟨⟨(R u79 Z341 79),(R (R Z5356 u42 42) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1264 90),Z6618,(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u104 Z2491 104),(R u127 Z3261 127)⟩,⟨⟨(R u79 Z557 79),(R (R Z5763 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z6819,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,(R (R Z2699 u84 84) u100 100),Z3496⟩,⟨⟨(R u94 Z716 94),Z6008,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u102 Z1905 102),Z7012,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u104 (R u88 Z2904 88) 104),Z3810⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z5029 u42 42) u106 106),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1071 u81 81),Z6410,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R (R Z2292 u100 100) u106 106),Z7480,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u88 Z393 88),(R (R Z5399 u42 42) u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1366,Z6688,Z1366,Z1366⟩,(R u113 Z2534 113),(R u127 Z3294 127)⟩,⟨⟨Z599,(R (R Z5783 u36 36) u100 100),Z599,Z599⟩,⟨(R u94 Z1550 94),Z6875,(R u94 Z1550 94),(R u94 Z1550 94)⟩,(R u113 Z2745 113),Z3594⟩,⟨⟨(R u79 Z749 79),Z6062,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1967 102),Z7080,(R u102 Z1967 102),(R u102 Z1967 102)⟩,Z2965,Z3860⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4761 u42 42) u106 106),Z35,Z35⟩,⟨(R u79 Z787 79),Z6136,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z7294,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,(R u127 Z3049 127)⟩,⟨⟨Z259,(R (R Z5149 u36 36) u100 100),Z259,Z259⟩,⟨(R u88 Z1156 88),Z6484,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2348,Z7679,Z2348,Z2348⟩,(R u94 Z3210 94)⟩,⟨⟨Z460,(R (R Z5615 u36 36) u100 100),Z460,Z460⟩,⟨(R u20 Z1412 20),Z6733,(R u20 Z1412 20),(R u20 Z1412 20)⟩,Z2594,Z3375⟩,⟨⟨(R u15 Z621 15),(R (R Z5852 u42 42) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42),Z6920,(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42),(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42)⟩,(R u63 Z2826 63),Z3666⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4884 u42 42) u106 106),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z960,Z6248,Z960,Z960⟩,⟨Z2210,Z7360,Z2210,Z2210⟩,Z3093⟩,⟨⟨(R u15 Z302 15),Z5315,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u88 (R Z1230 u84 84) 88),Z6568,(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7849,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z519 15),(R (R Z5715 u36 36) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1470 u30 30),Z6777,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2647,Z3452⟩,⟨⟨Z689,Z5968,Z689,Z689⟩,⟨(R (R Z1814 u97 97) u100 100),Z6968,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R (R Z2884 u24 24) u40 40),Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4984 u42 42) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z990 20),Z6292,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2248,Z7431,Z2248,Z2248⟩,Z3116⟩,⟨⟨Z349,(R (R Z5374 u36 36) u100 100),Z349,Z349⟩,⟨(R u94 (R u90 Z1315 90) 94),Z6656,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,Z2503,(R u63 Z3266 63)⟩,⟨⟨Z569,(R (R (R (R Z5768 u36 36) u42 42) u100 100) u106 106),Z569,Z569⟩,⟨(R u94 (R u90 Z1532 90) 94),Z6824,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,(R u49 Z2706 49),Z3524⟩,⟨⟨(R u15 Z731 15),Z6018,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z7029,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,(R u49 Z2921 49),Z3823⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z5039 u42 42) u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1076,Z6430,Z1076,Z1076⟩,⟨Z2300,Z7486,Z2300,Z2300⟩,(R u127 Z3154 127)⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z5443,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1381,Z6700,Z1381,Z1381⟩,(R u49 Z2543 49),(R u127 Z3299 127)⟩,⟨⟨Z603,(R (R Z5787 u36 36) u100 100),Z603,Z603⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6879,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2764,Z3614⟩,⟨⟨(R u79 Z753 79),Z6072,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1977,Z7109,Z1977,Z1977⟩,(R (R Z2989 u26 26) u42 42),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3880,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z760 15),Z6088,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2004 104),Z7117,(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z3002⟩,⟨⟨(R u1 Z213 1),Z5091,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 (R u88 Z1104 88) 94),Z6444,(R u94 (R u88 Z1104 88) 94),(R u94 (R u88 Z1104 88) 94)⟩,⟨Z2319,Z7646,Z2319,Z2319⟩,(R u127 Z3166 127)⟩,⟨⟨(R u1 Z426 1),(R (R Z5465 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1390,Z6712,Z1390,Z1390⟩,(R u49 (R u18 Z2548 18) 49),Z3320⟩,⟨⟨Z608,(R (R Z5839 u42 42) u106 106),Z608,Z608⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6885,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2781,Z3619⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z4828 u36 36) u100 100),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u79 Z793 79),Z6156,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z2107 u33 33) u42 42),Z7304,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,(R u127 Z3061 127)⟩,⟨⟨(R Z272 u38 38),(R (R Z5156 u36 36) u100 100),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1167,Z6540,Z1167,Z1167⟩,⟨(R u102 Z2376 102),Z7685,(R u102 Z2376 102),(R u102 Z2376 102)⟩,(R u94 Z3216 94)⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R (R (R Z5665 u36 36) u42 42) u100 100) u106 106),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u90 Z1424 90),Z6743,(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u49 Z2610 49),Z3394⟩,⟨⟨(R u79 Z647 79),Z5875,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z1762 u97 97) u100 100) u106 106),Z6930,(R (R (R Z1762 u97 97) u100 100) u106 106),(R (R (R Z1762 u97 97) u100 100) u106 106)⟩,(R u127 Z2846 127),Z3697⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4911 u36 36) u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z967 u81 81) u84 84),Z6264,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2219,Z7393,Z2219,Z2219⟩,Z3105⟩,⟨⟨(R u15 Z317 15),Z5340,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1235,Z6592,Z1235,Z1235⟩,(R u127 (R u79 Z2447 79) 127),(R u127 Z3254 127)⟩,⟨⟨(R u79 Z543 79),(R (R Z5735 u42 42) u106 106),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 Z1481 94),Z6788,(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2678,Z3465⟩,⟨⟨(R u94 Z705 94),Z5982,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1886,Z6978,Z1886,Z1886⟩,(R u104 (R u88 Z2895 88) 104),Z3762⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z5013 u36 36) u100 100),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1032,Z6318,Z1032,Z1032⟩,⟨Z2274,Z7451,Z2274,Z2274⟩,Z3121⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5379 u36 36) u100 100),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 Z1324 90),Z6672,(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u49 Z2518 49),(R u63 Z3271 63)⟩,⟨⟨Z587,(R (R (R (R Z5773 u36 36) u42 42) u100 100) u106 106),Z587,Z587⟩,⟨(R u94 Z1540 94),Z6845,(R u94 Z1540 94),(R u94 Z1540 94)⟩,(R u113 Z2731 113),Z3543⟩,⟨⟨(R u79 Z742 79),Z6030,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1960 102),Z7036,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u113 Z2946 113),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z764 15),Z6106,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z7151,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,Z3018⟩,⟨⟨(R u65 Z227 65),(R (R Z5120 u42 42) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u94 Z1111 94),Z6460,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2340,Z7650,Z2340,Z2340⟩,Z3188⟩,⟨⟨(R u65 Z446 65),(R (R Z5493 u42 42) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1399 20),Z6719,(R u20 Z1399 20),(R u20 Z1399 20)⟩,(R u113 Z2568 113),Z3325⟩,⟨⟨Z612,(R (R Z5843 u42 42) u106 106),Z612,Z612⟩,⟨(R Z1629 u30 30),Z6896,(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R u102 Z2796 102),Z3635⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z4860 u36 36) u100 100),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z917,Z6166,Z917,Z917⟩,⟨(R (R Z2130 u97 97) u106 106),Z7335,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,Z3071⟩,⟨⟨Z284,(R (R Z5173 u42 42) u106 106),Z284,Z284⟩,⟨(R u88 Z1212 88),Z6552,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u102 Z2388 102),Z7763,(R u102 Z2388 102),(R u102 Z2388 102)⟩,(R u94 Z3222 94)⟩,⟨⟨(R u90 Z488 90),(R (R Z5687 u42 42) u106 106),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1432 90),Z6747,(R u90 Z1432 90),(R u90 Z1432 90)⟩,(R u113 Z2624 113),Z3412⟩,⟨⟨(R u79 Z658 79),Z5938,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1785,Z6937,Z1785,Z1785⟩,(R u127 Z2852 127),Z3719⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4941,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 (R u18 Z974 18) 20),Z6276,(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨Z2235,Z7415,Z2235,Z2235⟩,Z3109⟩,⟨⟨(R u79 Z331 79),Z5346,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1259 u17 17) u26 26),Z6610,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,Z2477,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z551 79),Z5748,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1491,Z6806,Z1491,Z1491⟩,(R (R Z2696 u84 84) u100 100),Z3491⟩,⟨⟨(R u94 Z711 94),Z5996,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u102 Z1899 102),Z6998,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u104 (R u88 Z2901 88) 104),Z3773⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5018 u36 36) u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1048 u17 17),Z6338,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R (R Z2289 u100 100) u106 106),Z7467,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,(R u63 Z3127 63)⟩,⟨⟨Z390,Z5393,Z390,Z390⟩,⟨(R u90 (R Z1338 u82 82) 90),Z6682,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,(R u113 Z2527 113),(R u127 Z3291 127)⟩,⟨⟨Z593,(R (R Z5777 u36 36) u100 100),Z593,Z593⟩,⟨(R u94 (R u90 Z1544 90) 94),Z6861,(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,(R u113 Z2739 113),Z3575⟩,⟨⟨(R u79 Z746 79),Z6052,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z7070,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,(R u113 Z2955 113),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4747,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z768 15),Z6124,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z7170,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,(R u63 Z3036 63)⟩,⟨⟨(R u65 Z239 65),Z5143,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1129,Z6476,Z1129,Z1129⟩,⟨Z2344,Z7666,Z2344,Z2344⟩,(R Z3201 u30 30)⟩,⟨⟨(R u65 Z452 65),(R (R (R (R Z5610 u36 36) u42 42) u100 100) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u20 Z1403 20),Z6728,(R u20 Z1403 20),(R u20 Z1403 20)⟩,(R u113 Z2573 113),Z3352⟩,⟨⟨Z616,(R (R Z5848 u42 42) u106 106),Z616,Z616⟩,⟨(R u94 (R u88 Z1647 88) 94),Z6900,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,(R u63 Z2814 63),Z3642⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4866 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z926 20),Z6242,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z2135 u97 97),Z7341,(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3086⟩,⟨⟨(R u102 Z291 102),Z5187,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u88 Z1222 88),Z6562,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2401,Z7812,Z2401,Z2401⟩,(R u63 Z3238 63)⟩,⟨⟨(R Z507 u106 106),(R (R Z5711 u36 36) u100 100),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1445 u84 84),Z6774,(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R u113 Z2635 113),Z3432⟩,⟨⟨Z671,Z5958,Z671,Z671⟩,⟨Z1811,Z6943,Z1811,Z1811⟩,(R Z2881 u24 24),Z3737⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4955,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 (R u18 Z984 18) 20),Z6286,(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨Z2240,Z7428,Z2240,Z2240⟩,Z3113⟩,⟨⟨(R u79 Z343 79),(R (R Z5363 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1265 90),Z6620,(R u90 Z1265 90),(R u90 Z1265 90)⟩,Z2493,(R u127 Z3263 127)⟩,⟨⟨Z562,(R (R Z5764 u36 36) u100 100),Z562,Z562⟩,⟨(R u94 Z1529 94),Z6820,(R u94 Z1529 94),(R u94 Z1529 94)⟩,Z2700,Z3510⟩,⟨⟨(R u94 Z717 94),Z6009,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u102 Z1906 102),Z7013,(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u104 (R u88 Z2905 88) 104),Z3813⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z5036 u42 42) u106 106),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R Z1072 u81 81),Z6412,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R Z2293 u100 100),Z7481,(R Z2293 u100 100),(R Z2293 u100 100)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z5401 u42 42) u106 106),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1369,Z6690,Z1369,Z1369⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u127 Z3295 127)⟩,⟨⟨Z600,(R (R Z5784 u36 36) u100 100),Z600,Z600⟩,⟨Z1553,Z6876,Z1553,Z1553⟩,Z2750,Z3595⟩,⟨⟨(R u79 Z750 79),Z6064,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1968 102),Z7081,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R Z2986 u42 42),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4764,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z788 79),Z6140,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2083,Z7295,Z2083,Z2083⟩,(R u127 Z3050 127)⟩,⟨⟨Z261,(R (R (R (R Z5150 u36 36) u42 42) u100 100) u106 106),Z261,Z261⟩,⟨(R u88 Z1158 88),Z6488,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2351,Z7680,Z2351,Z2351⟩,(R u94 Z3212 94)⟩,⟨⟨Z470,(R (R Z5634 u42 42) u106 106),Z470,Z470⟩,⟨Z1413,Z6736,Z1413,Z1413⟩,(R u49 Z2595 49),Z3376⟩,⟨⟨(R u15 Z622 15),Z5863,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z6923,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,(R u127 Z2834 127),Z3668⟩⟩,⟨⟨⟨Z88,(R (R Z4885 u42 42) u106 106),Z88,Z88⟩,⟨Z961,Z6254,Z961,Z961⟩,⟨Z2212,Z7365,Z2212,Z2212⟩,Z3096⟩,⟨⟨(R u15 Z305 15),(R (R Z5317 u36 36) u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z6572,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7852,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z525 15),(R (R Z5716 u36 36) u100 100),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1471 u30 30),Z6778,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u20 Z2654 20),Z3456⟩,⟨⟨(R Z694 u30 30),Z5970,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6972,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R (R Z2885 u24 24) u40 40),Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4992 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u20 Z995 20) u24 24),Z6304,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2249,Z7432,Z2249,Z2249⟩,Z3117⟩,⟨⟨Z353,(R (R (R (R Z5375 u36 36) u42 42) u100 100) u106 106),Z353,Z353⟩,⟨(R u90 Z1317 90),Z6660,(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R u49 Z2509 49),(R u63 Z3267 63)⟩,⟨⟨Z579,(R (R (R (R Z5769 u36 36) u42 42) u100 100) u106 106),Z579,Z579⟩,⟨(R u94 (R u90 Z1533 90) 94),Z6825,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,(R u49 Z2707 49),Z3525⟩,⟨⟨(R u15 Z732 15),Z6022,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z7031,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,(R u49 Z2930 49),Z3826⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5040 u42 42) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u18 Z1082 18),Z6432,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2302,Z7487,Z2302,Z2302⟩,(R u127 Z3162 127)⟩,⟨⟨Z406,(R (R Z5447 u42 42) u106 106),Z406,Z406⟩,⟨Z1382,Z6702,Z1382,Z1382⟩,(R u49 Z2544 49),(R u127 Z3300 127)⟩,⟨⟨Z604,(R (R Z5817 u42 42) u106 106),Z604,Z604⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6880,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2768,Z3615⟩,⟨⟨(R u79 Z754 79),Z6078,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1989,Z7113,Z1989,Z1989⟩,(R (R Z2990 u26 26) u42 42),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3881,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z761 15),Z6090,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z2009 104),Z7132,(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u90 Z3004 90)⟩,⟨⟨(R u65 Z221 65),(R (R Z5092 u36 36) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1105 88),Z6448,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2327,Z7647,Z2327,Z2327⟩,Z3175⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z5466 u36 36) u42 42) u100 100) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,Z6713,Z1392,Z1392⟩,(R u49 Z2549 49),Z3321⟩,⟨⟨Z609,(R (R Z5840 u42 42) u106 106),Z609,Z609⟩,⟨Z1606,Z6886,Z1606,Z1606⟩,(R u102 Z2787 102),Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4839 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z794 79),Z6158,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z2108 u33 33) u42 42),Z7305,(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,(R u127 Z3062 127)⟩,⟨⟨Z275,(R (R Z5165 u42 42) u106 106),Z275,Z275⟩,⟨Z1181,Z6546,Z1181,Z1181⟩,⟨Z2377,Z7686,Z2377,Z2377⟩,(R u94 Z3218 94)⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z5668 u36 36) u100 100),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1426,Z6744,Z1426,Z1426⟩,(R u113 Z2621 113),Z3395⟩,⟨⟨(R u79 Z648 79),Z5882,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1765,Z6931,Z1765,Z1765⟩,(R u127 Z2847 127),Z3701⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4914 u42 42) u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z969 u81 81),Z6270,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2223,Z7395,Z2223,Z2223⟩,Z3106⟩,⟨⟨(R u15 Z318 15),Z5341,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1247,Z6596,Z1247,Z1247⟩,Z2454,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z544 79),(R (R Z5736 u42 42) u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 Z1482 94),Z6790,(R u94 Z1482 94),(R u94 Z1482 94)⟩,Z2684,Z3467⟩,⟨⟨(R u94 Z707 94),Z5984,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R (R Z1894 u33 33) u38 38),Z6979,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,(R u104 Z2897 104),Z3763⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R (R Z5014 u36 36) u42 42) u100 100) u106 106),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1037,Z6330,Z1037,Z1037⟩,⟨Z2275,Z7459,Z2275,Z2275⟩,Z3122⟩,⟨⟨Z380,(R (R Z5380 u36 36) u100 100),Z380,Z380⟩,⟨(R u94 (R u90 Z1326 90) 94),Z6674,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u63 Z3272 63)⟩,⟨⟨Z588,(R (R Z5774 u36 36) u100 100),Z588,Z588⟩,⟨(R u94 Z1541 94),Z6846,(R u94 Z1541 94),(R u94 Z1541 94)⟩,(R u113 Z2732 113),Z3553⟩,⟨⟨(R u79 Z743 79),Z6032,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z7053,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,(R u113 Z2947 113),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z765 15),Z6108,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z7162,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,(R u63 Z3024 63)⟩,⟨⟨(R u65 Z232 65),(R (R Z5131 u42 42) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 (R u88 Z1116 88) 94),Z6464,(R u94 (R u88 Z1116 88) 94),(R u94 (R u88 Z1116 88) 94)⟩,⟨Z2341,Z7655,Z2341,Z2341⟩,Z3189⟩,⟨⟨(R u65 Z447 65),(R (R Z5591 u42 42) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1400,Z6721,Z1400,Z1400⟩,(R u113 Z2569 113),Z3326⟩,⟨⟨Z613,(R (R Z5845 u42 42) u106 106),Z613,Z613⟩,⟨(R (R Z1630 u24 24) u30 30),Z6897,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,(R u102 Z2799 102),Z3637⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z4861 u36 36) u42 42) u100 100) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z922 20),Z6168,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R Z2131 u97 97) u106 106),Z7338,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,Z3073⟩,⟨⟨Z285,(R (R Z5174 u42 42) u106 106),Z285,Z285⟩,⟨(R u88 Z1216 88),Z6556,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u102 Z2389 102),Z7766,(R u102 Z2389 102),(R u102 Z2389 102)⟩,(R u94 Z3223 94)⟩,⟨⟨Z496,(R (R Z5689 u42 42) u106 106),Z496,Z496⟩,⟨(R u90 Z1433 90),Z6764,(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u113 Z2632 113),Z3417⟩,⟨⟨(R u79 Z659 79),Z5943,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6938,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,Z2855,Z3722⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4942 u36 36) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z978 20),Z6278,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2236,Z7424,Z2236,Z2236⟩,Z3110⟩,⟨⟨(R u79 Z334 79),Z5348,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1260 u17 17) u26 26),Z6612,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,(R Z2478 u40 40),(R u127 Z3259 127)⟩,⟨⟨(R u79 Z555 79),(R (R (R (R Z5761 u36 36) u42 42) u100 100) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1493,Z6816,Z1493,Z1493⟩,(R (R Z2697 u84 84) u100 100),Z3493⟩,⟨⟨(R u94 Z713 94),Z6000,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u102 Z1900 102),Z6999,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u104 Z2902 104),Z3774⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5019 u36 36) u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1063,Z6340,Z1063,Z1063⟩,⟨(R (R Z2290 u100 100) u106 106),Z7475,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u88 Z391 88),(R (R Z5397 u42 42) u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1341,Z6684,Z1341,Z1341⟩,(R u113 Z2530 113),(R u127 Z3292 127)⟩,⟨⟨Z594,(R (R Z5779 u36 36) u100 100),Z594,Z594⟩,⟨(R u94 (R u90 Z1545 90) 94),Z6862,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,(R u113 Z2743 113),Z3589⟩,⟨⟨(R u79 Z747 79),Z6054,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z7074,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,(R u113 Z2956 113),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4757,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z785 79),Z6130,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z7171,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,(R u63 Z3037 63)⟩,⟨⟨Z244,Z5144,Z244,Z244⟩,⟨(R Z1153 u24 24),Z6480,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2345,Z7673,Z2345,Z2345⟩,Z3208⟩,⟨⟨Z455,(R (R Z5611 u36 36) u100 100),Z455,Z455⟩,⟨Z1404,Z6729,Z1404,Z1404⟩,(R u113 Z2575 113),Z3359⟩,⟨⟨Z617,(R (R Z5849 u42 42) u106 106),Z617,Z617⟩,⟨Z1712,Z6917,Z1712,Z1712⟩,(R u63 Z2815 63),Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4867 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z936,Z6244,Z936,Z936⟩,⟨Z2189,Z7342,Z2189,Z2189⟩,Z3087⟩,⟨⟨(R u102 Z293 102),Z5191,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u88 Z1223 88),Z6564,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7815,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u15 Z517 15),(R (R Z5713 u36 36) u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1447,Z6775,Z1447,Z1447⟩,(R u113 Z2636 113),Z3434⟩,⟨⟨Z676,Z5960,Z676,Z676⟩,⟨(R (R Z1812 u97 97) u100 100),Z6945,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,(R (R Z2882 u24 24) u40 40),Z3739⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4956 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 (R u18 Z985 18) 20),Z6288,(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨Z2241,Z7429,Z2241,Z2241⟩,Z3114⟩,⟨⟨(R u79 Z344 79),(R (R Z5366 u42 42) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1268 90),Z6624,(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R u104 Z2497 104),Z3264⟩,⟨⟨Z565,(R (R Z5766 u36 36) u100 100),Z565,Z565⟩,⟨(R u94 Z1530 94),Z6821,(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R u49 Z2701 49),Z3517⟩,⟨⟨Z719,Z6012,Z719,Z719⟩,⟨(R Z1923 u97 97),Z7024,(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z2912,Z3816⟩⟩,⟨⟨⟨Z194,(R (R Z5037 u42 42) u106 106),Z194,Z194⟩,⟨(R Z1074 u81 81),Z6416,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R (R Z2294 u100 100) u106 106),Z7483,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u104 Z397 104),(R (R Z5402 u42 42) u106 106),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1375,Z6692,Z1375,Z1375⟩,Z2541,(R u127 Z3296 127)⟩,⟨⟨Z601,(R (R Z5785 u36 36) u100 100),Z601,Z601⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6877,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2753,Z3596⟩,⟨⟨(R u79 Z751 79),Z6066,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1969 102),Z7095,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R Z2987 u26 26),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4765,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u79 Z789 79),Z6148,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2096,Z7297,Z2096,Z2096⟩,(R u127 Z3051 127)⟩,⟨⟨Z268,(R (R Z5153 u36 36) u100 100),Z268,Z268⟩,⟨(R u88 Z1159 88),Z6492,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2352,Z7681,Z2352,Z2352⟩,(R u94 Z3213 94)⟩,⟨⟨(R Z480 u26 26),(R (R Z5636 u42 42) u106 106),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u20 Z1414 20),Z6738,(R u20 Z1414 20),(R u20 Z1414 20)⟩,(R u49 Z2596 49),Z3378⟩,⟨⟨(R u15 Z634 15),Z5867,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R Z1736 u33 33) u36 36) u42 42),Z6926,(R (R (R Z1736 u33 33) u36 36) u42 42),(R (R (R Z1736 u33 33) u36 36) u42 42)⟩,(R u127 Z2837 127),Z3670⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4887 u42 42) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z964 u81 81) u84 84),Z6256,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2214,Z7374,Z2214,Z2214⟩,Z3099⟩,⟨⟨(R u15 Z308 15),(R (R Z5320 u42 42) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 Z1232 88),Z6584,(R u88 Z1232 88),(R u88 Z1232 88)⟩,(R u127 (R u79 Z2437 79) 127),(R u127 Z3250 127)⟩,⟨⟨(R u15 Z530 15),(R (R Z5732 u42 42) u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u94 Z1478 94),Z6781,(R u94 Z1478 94),(R u94 Z1478 94)⟩,(R u20 Z2656 20),Z3458⟩,⟨⟨(R Z695 u30 30),Z5972,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1817 u97 97),Z6974,(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2886,Z3759⟩⟩,⟨⟨⟨Z139,(R (R Z5002 u36 36) u100 100),Z139,Z139⟩,⟨Z1023,Z6310,Z1023,Z1023⟩,⟨Z2252,Z7433,Z2252,Z2252⟩,Z3118⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5376 u36 36) u100 100),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u90 Z1318 90),Z6662,(R u90 Z1318 90),(R u90 Z1318 90)⟩,(R u49 Z2511 49),(R u63 Z3268 63)⟩,⟨⟨Z580,(R (R (R (R Z5770 u36 36) u42 42) u100 100) u106 106),Z580,Z580⟩,⟨(R u94 (R u90 Z1537 90) 94),Z6826,(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,(R u49 Z2712 49),Z3536⟩,⟨⟨(R u15 Z735 15),Z6024,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z7032,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R u49 Z2932 49),Z3829⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5041 u42 42) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u18 Z1083 18),Z6436,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2303,Z7488,Z2303,Z2303⟩,(R u127 Z3163 127)⟩,⟨⟨(R u1 Z411 1),(R (R Z5454 u36 36) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1387,Z6704,Z1387,Z1387⟩,(R u49 (R u18 Z2545 18) 49),Z3316⟩,⟨⟨Z605,(R (R Z5819 u42 42) u106 106),Z605,Z605⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6881,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R Z2774 u38 38),Z3616⟩,⟨⟨(R u79 Z755 79),Z6080,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1990,Z7114,Z1990,Z1990⟩,(R (R Z2991 u26 26) u42 42),Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24274 ok24274)
