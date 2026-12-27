import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s30453 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 10805813401) (lf 138548666662936) (lf 10805813401) (lf 10805813401)) (node (lf 954873085387358340) (lf 107764957970500) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906709733) (lf 1062942977796210730) (lf 15906709733) (lf 15906709733))) (node (node (lf 756688309946728580) (lf 3244349) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 1044936279962468516) (lf 102262098051116) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12249124504285802430476) (lf 6789140486433576091660) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16846250155) (lf 8707773033276978577468) (lf 16846250155) (lf 16846250155))) (node (node (lf 14161191059) (lf 3449251) (lf 14161191059) (lf 14161191059)) (node (lf 1369155862324903952) (lf 13825343566) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 121510330785989) (lf 8117333085738890510356) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443662549) (lf 129756465823826) (lf 16443662549) (lf 16443662549))) (node (node (lf 10537361547) (lf 16913031292) (lf 10537361547) (lf 10537361547)) (node (lf 66524279021593) (lf 891817740586237988) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103322218709) (lf 8707773020082839044132) (lf 139103322218709) (lf 139103322218709)) (lf 68727732084845))) (node (node (node (lf 1597575) (lf 3424537) (lf 1597575) (lf 1597575)) (node (lf 10773096719422698307588) (lf 113260167282716) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8486466157489772093634) (lf 1044943978019749958) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040927463) (lf 127555295051826) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476885643) (lf 3359055) (lf 11476885643) (lf 11476885643)) (node (lf 3020251173) (lf 1135020364117164076) (lf 3020251173) (lf 3020251173)) (node (lf 62127843434569) (lf 765688907835981836) (lf 62127843434569) (lf 62127843434569)) (node (lf 138554371817700) (lf 909834882237677636) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 86321931657363) (lf 13087408144) (lf 86321931657363) (lf 86321931657363)) (node (lf 8929061901273685835922) (lf 16912449648) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1761367) (lf 129752305074196) (lf 1761367) (lf 1761367)) (lf 16712130775)) (node (node (lf 85837127663781805736230924) (lf 756683909751963664) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 67624059232307) (lf 1099000915631702052) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827031) (lf 101166210285606) (lf 1827031) (lf 1827031)) (lf 139105067180221))) (node (node (node (lf 10000375941) (lf 3260709) (lf 10000375941) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 92366493286440) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 129757338239056) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 909828285167910968) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 85771571798154) (lf 3391835) (lf 85771571798154) (lf 85771571798154)) (node (lf 33538124849165) (lf 116559910174766) (lf 33538124849165) (lf 33538124849165)) (node (lf 50033618231379) (lf 8117414146134136815628) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584161873) (lf 909835981749305414) (lf 7584161873) (lf 7584161873))) (node (node (lf 5838675991) (lf 92369916395560) (lf 5838675991) (lf 5838675991)) (node (lf 16443187349) (lf 1004384090159480844) (lf 16443187349) (lf 16443187349)) (node (lf 121510733439179) (lf 8560054952304818077732) (lf 121510733439179) (lf 121510733439179)) (lf 13872528070710259515496)) (node (node (lf 8117288054694580748428) (lf 119856431841296) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1548349) (lf 891817741525762098) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 1044926379995037734) (lf 876647) (lf 876647)) (lf 1056879))) (node (node (node (lf 13355901063) (lf 3162419) (lf 13355901063) (lf 13355901063)) (node (lf 57727112241189) (lf 981877085260431400) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315480645) (lf 16376127604) (lf 7315480645) (lf 7315480645)) (node (lf 1117020815994978472) (lf 9003074058645175894072) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 5435957263) (lf 3342697) (lf 5435957263) (lf 5435957263)) (node (lf 1071961176664227982) (lf 954863184077553718) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929206032956583854226) (lf 8560199054298754662412) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16309182643) (lf 8707854105766852788298) (lf 16309182643) (lf 16309182643))) (node (node (lf 1261025489527685140) (lf 13087752250) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 93696104730988573316399126) (lf 882810540257738772) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510321749) (lf 103365099356196) (lf 6510321749) (lf 6510321749)) (lf 8389615731)) (node (node (lf 1826977) (lf 10200907800) (lf 1826977) (lf 1826977)) (node (lf 1564859) (lf 1062972119954849848) (lf 1564859) (lf 1564859)) (node (lf 1925283) (lf 846770193803214890) (lf 1925283) (lf 1925283)) (lf 1958079)))) (node (node (node (node (lf 90119) (lf 3318163) (lf 90119) (lf 90119)) (node (lf 15100813465) (lf 1116976278525575192) (lf 15100813465) (lf 15100813465)) (node (lf 1630279) (lf 13154902084) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 129753781469226) (lf 16443613413) (lf 16443613413))) (node (node (lf 900812294652559494) (lf 3178821) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 90067113590792198824411146) (lf 14362001452) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100949364644900102929432590) (lf 738667310071709708) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194667) (lf 1062952873400860732) (lf 7584194667) (lf 7584194667))) (node (node (lf 14161240211) (lf 3375485) (lf 14161240211) (lf 14161240211)) (node (lf 11289920815357227327522) (lf 14227996756) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 117112149942421) (lf 103364025614356) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641205973) (lf 127558113624156) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14698111123) (lf 113260637323342) (lf 14698111123) (lf 14698111123)) (node (lf 16711622839) (lf 1004418176631062564) (lf 16711622839) (lf 16711622839)) (node (lf 1135030266232520916) (lf 115459727441956) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 68727329366109))) (node (node (node (lf 1335443) (lf 3375389) (lf 1335443) (lf 1335443)) (node (lf 10773348923200854310916) (lf 138548935098396) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486466157489704943750) (lf 945866985240674378) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 8560136028093227171896) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 3162451) (lf 1155085) (lf 1155085)) (node (lf 33538124898341) (lf 1008926169741606956) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843434513) (lf 97865930522636) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584210991) (lf 13153992772) (lf 7584210991) (lf 7584210991))) (node (node (lf 86321931657349) (lf 756694357796782104) (lf 86321931657349) (lf 86321931657349)) (node (lf 16443187379) (lf 1008916275210747976) (lf 16443187379) (lf 16443187379)) (node (lf 118211661586583) (lf 6789149506826970382372) (lf 118211661586583) (lf 118211661586583)) (lf 16577781975)) (node (node (lf 103914386186381) (lf 927820693310373904) (lf 103914386186381) (lf 103914386186381)) (node (lf 67623924949019) (lf 860288695306485802) (lf 67623924949019) (lf 67623924949019)) (node (lf 12986944728738600452128) (lf 846767994779959334) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 141304224653501))) (node (node (node (lf 13221666949) (lf 3211559) (lf 13221666949) (lf 13221666949)) (node (lf 127005338443943) (lf 100066832859176) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410416439435) (lf 990907379560972370) (lf 120410416439435) (lf 120410416439435)) (node (lf 108807751456828358694338600) (lf 8707773031077955321912) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5301985295) (lf 3375457) (lf 5301985295) (lf 5301985295)) (node (lf 1433647) (lf 136351119769646) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222074355730) (lf 7453367388276404027404) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679251) (lf 8707809067571555745862) (lf 7852679251) (lf 7852679251))) (node (node (lf 12282175639) (lf 548908) (lf 12282175639) (lf 12282175639)) (node (lf 16443023509) (lf 860285394758287372) (lf 16443023509) (lf 16443023509)) (node (lf 9224371956382669815962) (lf 8707664933691781955620) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 13872528070710125199416)) (node (node (lf 8117414157133615890572) (lf 138548129792016) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723570745373) (lf 1062954527366152242) (lf 68723570745373) (lf 68723570745373)) (node (lf 106994141370981130044981282) (lf 120957419880486) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2105591))) (node (node (node (lf 13490069639) (lf 3309875) (lf 13490069639) (lf 13490069639)) (node (lf 7046766629) (lf 837765192095219756) (lf 7046766629) (lf 7046766629)) (node (lf 7315480589) (lf 1062977068226936936) (lf 7315480589) (lf 7315480589)) (node (lf 7315742763) (lf 107764756545596) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956877) (lf 3375473) (lf 9731956877) (lf 9731956877)) (node (lf 7583686701) (lf 136351925076026) (lf 7583686701) (lf 7583686701)) (node (lf 64327672045651) (lf 1044912086343876620) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867109) (lf 14764703824) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1261038684137005076) (lf 13826023502) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 135802102669479) (lf 122605479264276) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321693) (lf 7453367401470543560740) (lf 6510321693) (lf 6510321693)) (lf 8255332443)) (node (node (lf 1826971) (lf 1134990677302935576) (lf 1826971) (lf 1826971)) (node (lf 581699) (lf 1004413780195098684) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 882798990822244394) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 8658067569)))) (node (node (node (node (lf 1106053) (lf 3457297) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 837755296490553372) (lf 319523) (lf 319523)) (node (lf 47833655336967) (lf 1044942878508122180) (lf 47833655336967) (lf 47833655336967)) (node (lf 16443547813) (lf 103366038880306) (lf 16443547813) (lf 16443547813))) (node (node (lf 5033385995) (lf 3342661) (lf 5033385995) (lf 5033385995)) (node (lf 102816082649227) (lf 16643981356) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998050958) (lf 9002749775282748817420) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727060930605) (lf 134153036005436) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46730922074131) (lf 3539325) (lf 46730922074131) (lf 46730922074131)) (node (lf 12282388627) (lf 14362214486) (lf 12282388627) (lf 12282388627)) (node (lf 134705007206549) (lf 8707754996888236507156) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549861) (lf 134155988795496) (lf 16980549861) (lf 16980549861))) (node (node (lf 1286173) (lf 123156241973344) (lf 1286173) (lf 1286173)) (node (lf 12416524441) (lf 14966620196) (lf 12416524441) (lf 12416524441)) (node (lf 1135028616763703452) (lf 134151425392676) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 114852675792889672658419804))) (node (node (node (lf 4630618117) (lf 3522845) (lf 4630618117) (lf 4630618117)) (node (lf 1026913085091496068) (lf 9298167905236374257692) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729796874311) (lf 1062960575552520266) (lf 57729796874311) (lf 57729796874311)) (node (lf 15503777959) (lf 882806687403638840) (lf 15503777959) (lf 15503777959))) (node (node (lf 3020038157) (lf 3391829) (lf 3020038157) (lf 3020038157)) (node (lf 59927477723179) (lf 1117015860944044076) (lf 59927477723179) (lf 59927477723179)) (node (lf 7584096337) (lf 828739302619283468) (lf 7584096337) (lf 7584096337)) (node (lf 16040911055) (lf 115461874925636) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295441557) (lf 13087473688) (lf 14295441557) (lf 14295441557)) (node (lf 12013838485) (lf 9150593986731289870426) (lf 12013838485) (lf 12013838485)) (node (lf 1108007568553951382) (lf 8560036937906308562980) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2039929)) (node (node (lf 121506840682645) (lf 95667175669776) (lf 121506840682645) (lf 121506840682645)) (node (lf 103916399583387) (lf 105014769614890) (lf 103916399583387) (lf 103916399583387)) (node (lf 140752589668572) (lf 882796791798988838) (lf 140752589668572) (lf 140752589668572)) (lf 139104127525053))) (node (node (node (lf 9666409167489918418951) (lf 3195179) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 6715398561535624495238) (lf 116559507521576) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1053955576127045770) (lf 1062972121699680338) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136904835899561) (lf 1062950674377605176) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13892722831) (lf 3490145) (lf 13892722831) (lf 13892722831)) (node (lf 91277957943849737030778894) (lf 7822257256844736544822) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 133605361361107) (lf 8560172032700990390284) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577896691) (lf 9003074066341757288518) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 117660831105068) (lf 12282159239) (lf 12282159239)) (node (lf 1098979476094877844) (lf 909832137485139980) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 68725987057755) (lf 828752496758816804) (lf 68725987057755) (lf 68725987057755)) (lf 136905641238713)) (node (node (lf 221207) (lf 927820695592353808) (lf 221207) (lf 221207)) (node (lf 16980091067) (lf 105015709139000) (lf 16980091067) (lf 16980091067)) (node (lf 1876163) (lf 8707908129171172032550) (lf 1876163) (lf 1876163)) (lf 2056439))) (node (node (node (lf 11342585989) (lf 3506487) (lf 11342585989) (lf 11342585989)) (node (lf 11342766245) (lf 95665028186156) (lf 11342766245) (lf 11342766245)) (node (lf 7315628113) (lf 6272559594774731063308) (lf 7315628113) (lf 7315628113)) (node (lf 7181262891) (lf 891816085681651772) (lf 7181262891) (lf 7181262891))) (node (node (lf 1812111379) (lf 3506545) (lf 1812111379) (lf 1812111379)) (node (lf 3020234769) (lf 119860189937736) (lf 3020234769) (lf 3020234769)) (node (lf 64327135158293) (lf 127552744914956) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724918087124272316500) (lf 1044956066809086032) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12416393365) (lf 15033720928) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361651925158) (lf 1004423673115541524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718556701) (lf 8560172045895129923620) (lf 68725718556701) (lf 68725718556701)) (lf 16980599003)) (node (node (lf 1826959) (lf 109961363914776) (lf 1826959) (lf 1826959)) (node (lf 1630403) (lf 1044940129527726140) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 9002893906963499352106) (lf 7047258181) (lf 7047258181)) (lf 8657969249)))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 6862972507520915324956) (lf 1368227) (lf 1368227)) (node (lf 118211393167559) (lf 1099000917779185732) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449944167) (lf 945853783786258482) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476770955) (lf 3424585) (lf 11476770955) (lf 11476770955)) (node (lf 1053944579064422562) (lf 109958679560236) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6510223439) (lf 8707610877302113878028) (lf 6510223439) (lf 6510223439)) (node (lf 138554371817700) (lf 891820483728162884) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10182981046451145187346) (lf 3441023) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 16308920467) (lf 15033303136) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269653364884) (lf 1062930883168305172) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8121147447)) (node (node (lf 85837127537679366701088780) (lf 9150287701274697891856) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1116994424628641944) (lf 1062939679261188132) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 778327) (lf 8707628905994274553894) (lf 778327) (lf 778327)) (lf 114852675792886373586534460))) (node (node (node (lf 1155205) (lf 3522847) (lf 1155205) (lf 1155205)) (node (lf 56628540203047) (lf 900812289283031080) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512069) (lf 1564752) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642341) (lf 8707746009480191049784) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 86321394720901) (lf 3424599) (lf 86321394720901) (lf 86321394720901)) (node (lf 7315234853) (lf 7822239238048180518958) (lf 7315234853) (lf 7315234853)) (node (lf 53331750363153) (lf 9002839847275296391180) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722695761) (lf 134153572876356) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1237015) (lf 819747502097350696) (lf 1237015) (lf 1237015)) (node (lf 12685090965) (lf 1135030259722092640) (lf 12685090965) (lf 12685090965)) (node (lf 67626206978123) (lf 7231889378995314442276) (lf 67626206978123) (lf 67626206978123)) (lf 70926621122665)) (node (node (lf 121506572181645) (lf 109960827043856) (lf 121506572181645) (lf 121506572181645)) (node (lf 9224227824150620029098) (lf 1062954526829281322) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140752589668512) (lf 891803991053746214) (lf 140752589668512) (lf 140752589668512)) (lf 9445872513899808129212))) (node (node (node (lf 1630343) (lf 3178801) (lf 1630343) (lf 1630343)) (node (lf 8486322024707295297670) (lf 11275206696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241787979) (lf 15570821224) (lf 6241787979) (lf 6241787979)) (node (lf 1117020816129425576) (lf 129754720993336) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13892706439) (lf 3342691) (lf 13892706439) (lf 13892706439)) (node (lf 131403384938639) (lf 123157516910646) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605092909203) (lf 8560181039900245147660) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880275) (lf 120959835799626) (lf 16577880275) (lf 16577880275))) (node (node (lf 1253401) (lf 11678277678) (lf 1253401) (lf 1253401)) (node (lf 31339772796967) (lf 1062954524816015372) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398294557) (lf 7231970443788607258660) (lf 51133398294557) (lf 51133398294557)) (lf 1153058410315284664)) (node (node (lf 1319067) (lf 1116971880479064080) (lf 1319067) (lf 1319067)) (node (lf 1564735) (lf 990896933730746424) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 101166478721066) (lf 1892547) (lf 1892547)) (lf 2023663))) (node (node (node (lf 11342651537) (lf 3326265) (lf 11342651537) (lf 11342651537)) (node (lf 15637749927) (lf 100063074762796) (lf 15637749927) (lf 15637749927)) (node (lf 6241689613) (lf 8559955859918876213260) (lf 6241689613) (lf 6241689613)) (node (lf 15906726059) (lf 909830484191166524) (lf 15906726059) (lf 15906726059))) (node (node (lf 5570453523) (lf 3342709) (lf 5570453523) (lf 5570453523)) (node (lf 1369119578441187344) (lf 138551887888456) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 64327135043605) (lf 738671708118220820) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641320661) (lf 1099005860212703312) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3959660571) (lf 917571) (lf 3959660571) (lf 3959660571)) (node (lf 1515577) (lf 860280998322323492) (lf 1515577) (lf 1515577)) (node (lf 123709890977949) (lf 8560181053094384680996) (lf 123709890977949) (lf 123709890977949)) (lf 16846250203)) (node (node (lf 6509830173) (lf 119856968712216) (lf 6509830173) (lf 6509830173)) (node (lf 5704851525) (lf 1062972120223285308) (lf 5704851525) (lf 5704851525)) (node (lf 7315693605) (lf 111062083518506) (lf 7315693605) (lf 7315693605)) (lf 141304157634784))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 90117) (lf 90117)) (node (lf 10805813393) (lf 900803495874592792) (lf 10805813393) (lf 10805813393)) (node (lf 1026930679425286276) (lf 122608700489796) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443580645) (lf 1098971775352045610) (lf 16443580645) (lf 16443580645))) (node (node (lf 900803498022584452) (lf 3277117) (lf 900803498022584452) (lf 900803498022584452)) (node (lf 1400875) (lf 13422362668) (lf 1400875) (lf 1400875)) (node (lf 44535523139655) (lf 6936714439023520940044) (lf 44535523139655) (lf 44535523139655)) (node (lf 15772246187) (lf 12617121852) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013723795) (lf 3506553) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 136353267253326) (lf 1466419) (lf 1466419)) (node (lf 134705007206611) (lf 97866467393556) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028069) (lf 134154512400466) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12550643867) (lf 1008916278633300040) (lf 12550643867) (lf 12550643867)) (node (lf 1405154423445192728) (lf 909832139095752740) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 123709890928797) (lf 11006509092) (lf 123709890928797) (lf 123709890928797)) (lf 68727732084829))) (node (node (node (lf 1204363) (lf 3473689) (lf 1204363) (lf 1204363)) (node (lf 10773348923201055662114) (lf 123155772080156) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 7896134315035445444742) (lf 1062958376529264710) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577798375) (lf 134152364916786) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624369291) (lf 3440975) (lf 13624369291) (lf 13624369291)) (node (lf 4094009387) (lf 116555749425196) (lf 4094009387) (lf 4094009387)) (node (lf 44535523123217) (lf 93467883945996) (lf 44535523123217) (lf 44535523123217)) (node (lf 16913375460) (lf 111063828348996) (lf 16913375460) (lf 16913375460))) (node (node (lf 10268876947) (lf 927831143100301328) (lf 10268876947) (lf 10268876947)) (node (lf 12685090995) (lf 138555109113976) (lf 12685090995) (lf 12685090995)) (node (lf 12617996332616565440534) (lf 134150351650836) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 16712130743)) (node (node (lf 86322065875085) (lf 783705503087034384) (lf 86322065875085) (lf 86322065875085)) (node (lf 33539064422427) (lf 12819152934) (lf 33539064422427) (lf 33539064422427)) (node (lf 1827023) (lf 8560118003799113007142) (lf 1827023) (lf 1827023)) (lf 141304224719085))) (node (node (node (lf 11074117765) (lf 3309861) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 1116985074618040360) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107553867) (lf 134153237332048) (lf 6107553867) (lf 6107553867)) (node (lf 108807751488355205487820872) (lf 111063023042616) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 85771370446980) (lf 3490139) (lf 85771370446980) (lf 85771370446980)) (node (lf 59927477723173) (lf 119858445107246) (lf 59927477723173) (lf 59927477723173)) (node (lf 50033618214931) (lf 8560136003903971360780) (lf 50033618214931) (lf 50033618214931)) (node (lf 111225898279995991999184976) (lf 13288210502) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5838921751) (lf 107214597963820) (lf 5838921751) (lf 5838921751)) (node (lf 12684927125) (lf 860277698176778252) (lf 12684927125) (lf 12684927125)) (node (lf 120410684874907) (lf 8707628904894762926116) (lf 120410684874907) (lf 120410684874907)) (lf 13872528070710259515448)) (node (node (lf 8117414157133615939732) (lf 123154966773776) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 33539064438813) (lf 1004418177570586674) (lf 33539064438813) (lf 33539064438813)) (node (lf 942183) (lf 1062940778772955174) (lf 942183) (lf 942183)) (lf 1007735))) (node (node (node (lf 13356032135) (lf 3195187) (lf 13356032135) (lf 13356032135)) (node (lf 3825541159) (lf 1008898683024703528) (lf 3825541159) (lf 3825541159)) (node (lf 5033730061) (lf 16376389748) (lf 5033730061) (lf 5033730061)) (node (lf 1925227) (lf 7305793462074738245692) (lf 1925227) (lf 1925227))) (node (node (lf 5435957261) (lf 3195245) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959233624260750) (lf 113262180548666) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056095482002) (lf 8707773006888699510796) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9224480056519836713138) (lf 8707908148962381332554) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330428900450345598996) (lf 13423108168) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 101717107957927) (lf 909832138022010900) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057749) (lf 8560136017098110894116) (lf 68725987057749) (lf 68725987057749)) (lf 8389615723)) (node (node (lf 1269911) (lf 900803493190008856) (lf 1269911) (lf 1269911)) (node (lf 1564855) (lf 1098983324787834936) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 103365502009386) (lf 1990851) (lf 1990851)) (lf 9445859000902036996286)))) (node (node (node (node (lf 155655) (lf 3350935) (lf 155655) (lf 155655)) (node (lf 15100813457) (lf 1134990677303492632) (lf 15100813457) (lf 15100813457)) (node (lf 47834058006599) (lf 13154115652) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676933) (lf 134151828045866) (lf 15906676933) (lf 15906676933))) (node (node (lf 900812294652559492) (lf 3195205) (lf 900812294652559492) (lf 900812294652559492)) (node (lf 90068884532267570048622626) (lf 14630469676) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 113813078204559) (lf 90169349013516) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389501035) (lf 120958896275516) (lf 8389501035) (lf 8389501035))) (node (node (lf 14161436819) (lf 3391869) (lf 14161436819) (lf 14161436819)) (node (lf 11289920813158002606098) (lf 136353669906516) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134704470319253) (lf 8707709960891962720276) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712114405) (lf 129757136912476) (lf 16712114405) (lf 16712114405))) (node (node (lf 12550627467) (lf 116561319690324) (lf 12550627467) (lf 12550627467)) (node (lf 101717107875993) (lf 11006369828) (lf 101717107875993) (lf 101717107875993)) (node (lf 1008927827197329564) (lf 120957285662756) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 68727329366077))) (node (node (node (lf 7158066364012550996100) (lf 3391773) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342749829) (lf 9298113862040845713436) (lf 11342749829) (lf 11342749829)) (node (lf 1646665) (lf 1004418179181199434) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 8707709980683172020280) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740152582149) (lf 3277139) (lf 24740152582149) (lf 24740152582149)) (node (lf 24741897609229) (lf 119854284357676) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223433) (lf 6936804511016068513804) (lf 6510223433) (lf 6510223433)) (node (lf 7449731119) (lf 990899676335702084) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537345173) (lf 89620398571544) (lf 10537345173) (lf 10537345173)) (node (lf 12685041829) (lf 1008919573745631310) (lf 12685041829) (lf 12685041829)) (node (lf 135804116066455) (lf 6936723459416915230756) (lf 135804116066455) (lf 135804116066455)) (lf 16577781943)) (node (node (lf 121506572230797) (lf 1008885487811002384) (lf 121506572230797) (lf 121506572230797)) (node (lf 94905178124558541550665754) (lf 860290894329774122) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450695200) (lf 103365233573926) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 139104664527069))) (node (node (node (lf 13221798021) (lf 3227943) (lf 13221798021) (lf 13221798021)) (node (lf 100616656707719) (lf 102265856147496) (lf 100616656707719) (lf 100616656707719)) (node (lf 129206509461643) (lf 1004423677276291154) (lf 129206509461643) (lf 129206509461643)) (node (lf 136904835915977) (lf 12348686392) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9731956875) (lf 3408225) (lf 9731956875) (lf 9731956875)) (node (lf 3154468903) (lf 138550143057966) (lf 3154468903) (lf 3154468903)) (node (lf 120410953392339) (lf 882782498147827724) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679219) (lf 127556637229126) (lf 7852679219) (lf 7852679219))) (node (node (lf 14429659287) (lf 1597484) (lf 14429659287) (lf 14429659287)) (node (lf 846777896962130068) (lf 860288693293219852) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1810525) (lf 6936804524210208047140) (lf 1810525) (lf 1810525)) (lf 136905775554793)) (node (node (lf 270363) (lf 8265042144118633463824) (lf 270363) (lf 270363)) (node (lf 1423171021246398492) (lf 860290895269298232) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 1892581) (lf 127554489745446) (lf 1892581) (lf 1892581)) (lf 2105583))) (node (node (node (lf 11342651527) (lf 3326259) (lf 11342651527) (lf 11342651527)) (node (lf 57728185999397) (lf 11677319212) (lf 57728185999397) (lf 57728185999397)) (node (lf 6241787973) (lf 1099005865245966440) (lf 6241787973) (lf 6241787973)) (node (lf 7449960491) (lf 8117450201319434911804) (lf 7449960491) (lf 7449960491))) (node (node (lf 10805715085) (lf 3441009) (lf 10805715085) (lf 10805715085)) (node (lf 3154452497) (lf 113263120072776) (lf 3154452497) (lf 3154452497)) (node (lf 51132995624981) (lf 1062926485121794060) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867093) (lf 15570108496) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10268893333) (lf 14228676692) (lf 10268893333) (lf 10268893333)) (node (lf 100617327796375) (lf 12819005460) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057693) (lf 882795692287361060) (lf 68725987057693) (lf 68725987057693)) (lf 8255135803)) (node (node (lf 1237135) (lf 95667712540696) (lf 1237135) (lf 1237135)) (node (lf 614467) (lf 1004418178241675324) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 107763548586026) (lf 1876069) (lf 1876069)) (lf 8658067553)))) (node (node (node (node (lf 1138821) (lf 3178773) (lf 1138821) (lf 1138821)) (node (lf 352291) (lf 10469343260) (lf 352291) (lf 352291)) (node (lf 56630687948871) (lf 1062957277017636932) (lf 56630687948871) (lf 56630687948871)) (node (lf 15369543845) (lf 8707709977384637136946) (lf 15369543845) (lf 15369543845))) (node (node (lf 5033517067) (lf 3162439) (lf 5033517067) (lf 5033517067)) (node (lf 129205167055019) (lf 16912449580) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071978770998018190) (lf 747674509326467084) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584194605) (lf 8707854098070271393852) (lf 7584194605) (lf 7584194605))) (node (node (lf 15944596496389) (lf 3359103) (lf 15944596496389) (lf 15944596496389)) (node (lf 16308953267) (lf 136353804124246) (lf 16308953267) (lf 16308953267)) (node (lf 134704470204565) (lf 8707773011286746021908) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549845) (lf 134156257230956) (lf 16980549845) (lf 16980549845))) (node (node (lf 18143888187405) (lf 138551552344176) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622825) (lf 990896932388569124) (lf 16711622825) (lf 16711622825)) (node (lf 1135030266232471708) (lf 8707854084876131860516) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 114852675792889672658419772))) (node (node (node (lf 2483200005) (lf 3359007) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 783718697226567720) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 1062972121162809418) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 107764488110136) (lf 1908841) (lf 1908841))) (node (node (lf 3020136461) (lf 3424597) (lf 3020136461) (lf 3020136461)) (node (lf 59926403964941) (lf 136347495825452) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510223377) (lf 101164465455116) (lf 6510223377) (lf 6510223377)) (node (lf 16040911023) (lf 120959433146436) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537312389) (lf 13087506460) (lf 10537312389) (lf 10537312389)) (node (lf 16443138213) (lf 9298167939321234718810) (lf 16443138213) (lf 16443138213)) (node (lf 1108007568553853078) (lf 8707610890496253411364) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 66528440393833)) (node (node (lf 103914654638221) (lf 783705507516235792) (lf 103914654638221) (lf 103914654638221)) (node (lf 138001394393259) (lf 945860936517435434) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709958095008) (lf 107763280150566) (lf 123709958095008) (lf 123709958095008)) (lf 9445872513900345131228))) (node (node (node (lf 1171591) (lf 3244331) (lf 1171591) (lf 1171591)) (node (lf 8486322024707362447522) (lf 117659019165736) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1053962173196812426) (lf 1098993770618060882) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 128108474212521) (lf 115461069619256) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11745222795) (lf 3514795) (lf 11745222795) (lf 11745222795)) (node (lf 96218744414351) (lf 109963377180726) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410819158163) (lf 8707745985290935238668) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846332147) (lf 13556645962) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429642887) (lf 10939662380) (lf 14429642887) (lf 14429642887)) (node (lf 1098981675118133396) (lf 945860934504169484) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 53332555816989) (lf 101166076067876) (lf 53332555816989) (lf 53332555816989)) (lf 141303956185273)) (node (node (lf 221199) (lf 9150512881256066826256) (lf 221199) (lf 221199)) (node (lf 139100906021021) (lf 1004418177973239864) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876131) (lf 6936804527508742930474) (lf 1876131) (lf 1876131)) (lf 2056431))) (node (node (node (lf 13490069637) (lf 3522871) (lf 13490069637) (lf 13490069637)) (node (lf 128104447402149) (lf 12214255660) (lf 128104447402149) (lf 128104447402149)) (node (lf 6241787917) (lf 6789068428839538032652) (lf 6241787917) (lf 6241787917)) (node (lf 16040960235) (lf 108864268189756) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422724115) (lf 3178869) (lf 3422724115) (lf 3422724115)) (node (lf 7583670313) (lf 123158724870216) (lf 7583670313) (lf 7583670313)) (node (lf 64327672045637) (lf 129751768203276) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936101522781798484) (lf 1062970465587003472) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12416458905) (lf 15033983072) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361651925142) (lf 1044940126843371540) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369885) (lf 8707745998485074772004) (lf 8389369885) (lf 8389369885)) (lf 16980598971)) (node (node (lf 8191210140627507527822) (lf 113259898847256) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663171) (lf 1062952873400721468) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 891806190077001770) (lf 7047258149) (lf 7047258149)) (lf 17249050873)))) (node (node (node (node (lf 1138823) (lf 3293461) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 95667980976156) (lf 1400995) (lf 1400995)) (node (lf 127007486189767) (lf 13289119814) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274567) (lf 11946033202) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624254603) (lf 3490121) (lf 13624254603) (lf 13624254603)) (node (lf 1053937981793255562) (lf 1117002666804314156) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7583965263) (lf 6789167508031340363788) (lf 7583965263) (lf 7583965263)) (node (lf 138554371817700) (lf 108864805060676) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10182981044251920580612) (lf 3506559) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 102816619585683) (lf 136354475212896) (lf 102816619585683) (lf 102816619585683)) (node (lf 1098995421161226388) (lf 115458653700116) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 7986667575)) (node (node (lf 85837127663781805736280084) (lf 756683905188560912) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1531963) (lf 1062954526426628132) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 6936804525309719674918) (lf 778319) (lf 778319)) (lf 139105067245805))) (node (node (node (lf 1220741) (lf 3178789) (lf 1220741) (lf 1220741)) (node (lf 56628540137479) (lf 927833887449907240) (lf 56628540137479) (lf 56628540137479)) (node (lf 15638012103) (lf 1826896) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642313) (lf 891813886658396216) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 702640716170477700) (lf 3473751) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4094009357) (lf 102266258800686) (lf 4094009357) (lf 4094009357)) (node (lf 62127843385361) (lf 7231970430594467725324) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584194665) (lf 8707854102468317904964) (lf 7584194665) (lf 7584194665))) (node (node (lf 1677910035) (lf 11275624488) (lf 1677910035) (lf 1677910035)) (node (lf 16443220153) (lf 1135043453861691504) (lf 16443220153) (lf 16443220153)) (node (lf 67626072629275) (lf 7305676355290286866468) (lf 67626072629275) (lf 67626072629275)) (lf 70926621122617)) (node (node (lf 121508719730837) (lf 113259361976336) (lf 121508719730837) (lf 121508719730837)) (node (lf 9224227824150620029082) (lf 1098983323848310826) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 909818389563260966) (lf 843877) (lf 843877)) (lf 9335178535360133824700))) (node (node (node (lf 11208351879) (lf 3211569) (lf 11208351879) (lf 11208351879)) (node (lf 1384489) (lf 136350717116456) (lf 1384489) (lf 1384489)) (node (lf 7315529803) (lf 15571083368) (lf 7315529803) (lf 7315529803)) (node (lf 1049465172316979368) (lf 134152767569976) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13892968591) (lf 3178857) (lf 13892968591) (lf 13892968591)) (node (lf 855780147877691534) (lf 12214730806) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206034056162730178) (lf 8707754992490189996044) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880243) (lf 127556905664586) (lf 16577880243) (lf 16577880243))) (node (node (lf 31337759301653) (lf 13087653934) (lf 31337759301653) (lf 31337759301653)) (node (lf 65424633258023) (lf 1098983321835044876) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369947) (lf 7305757420083579682852) (lf 8389369947) (lf 8389369947)) (lf 1121531563521933496)) (node (node (lf 1319063) (lf 85772107743256) (lf 1319063) (lf 1319063)) (node (lf 516155) (lf 1004423675531460664) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 8560118005998136262698) (lf 1892515) (lf 1892515)) (lf 2023647))) (node (node (node (lf 13490135185) (lf 3359035) (lf 13490135185) (lf 13490135185)) (node (lf 12416524453) (lf 1116992771199516716) (lf 12416524453) (lf 12416524453)) (node (lf 7315431437) (lf 8707529812508821061644) (lf 7315431437) (lf 7315431437)) (node (lf 16040943819) (lf 111063291478076) (lf 16040943819) (lf 16040943819))) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (node (lf 1369155862459154472) (lf 116562057658446) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 12544308438262509879364) (lf 90169885884436) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712114419) (lf 1099008059235991632) (lf 16712114419) (lf 16712114419))) (node (node (lf 6107144219) (lf 1597552) (lf 6107144219) (lf 6107144219)) (node (lf 31339772715033) (lf 860285396368900132) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103053766869) (lf 8707755005684329529380) (lf 139103053766869) (lf 139103053766869)) (lf 16846250171)) (node (node (lf 2214797329) (lf 123155503644696) (lf 2214797329) (lf 2214797329)) (node (lf 97926681115941660810297348) (lf 1098983325056270396) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 8707773023381373927466) (lf 7852564549) (lf 7852564549)) (lf 3162371))))) (node (node (node (node (node (lf 155653) (lf 3260675) (lf 155653) (lf 155653)) (node (lf 15100813469) (lf 927825093638864920) (lf 15100813469) (lf 15100813469)) (node (lf 8412670170696942895236) (lf 945863686705791044) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 120957688315946) (lf 15638241477) (lf 15638241477))) (node (node (lf 900812294115606660) (lf 3350935) (lf 900812294115606660) (lf 900812294115606660)) (node (lf 32438747504683) (lf 13825065004) (lf 32438747504683) (lf 32438747504683)) (node (lf 100949364644900102929465414) (lf 7231862344203410636812) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224444023324234301610) (lf 990895278289190972) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161207443) (lf 3187075) (lf 14161207443) (lf 14161207443)) (node (lf 32439284424723) (lf 117661971955796) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510330785941) (lf 101165002326036) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028053) (lf 9003002015344788996178) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14698127515) (lf 109962102440008) (lf 14698127515) (lf 14698127515)) (node (lf 12416639145) (lf 1004413778584485924) (lf 12416639145) (lf 12416639145)) (node (lf 139103322218653) (lf 1044925280483409956) (lf 139103322218653) (lf 139103322218653)) (lf 68727732084797))) (node (node (node (lf 1335435) (lf 3490073) (lf 1335435) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 10469900316) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 1062972120894373958) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 8707908135768241799218) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624500363) (lf 3457359) (lf 13624500363) (lf 13624500363)) (node (lf 3020251149) (lf 1117009263874179116) (lf 3020251149) (lf 3020251149)) (node (lf 62128917192783) (lf 8117333081340843999244) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 8560199085085080240196) (lf 1957999) (lf 1957999))) (node (node (lf 10537312403) (lf 1008895936393117712) (lf 10537312403) (lf 10537312403)) (node (lf 12416606373) (lf 8265069196502723313736) (lf 12416606373) (lf 12416606373)) (node (lf 12618104422856248672278) (lf 8707854076080038838292) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16577880279)) (node (node (lf 103914386186389) (lf 9664036880) (lf 103914386186389) (lf 103914386186389)) (node (lf 67624059232299) (lf 14966636582) (lf 67624059232299) (lf 67624059232299)) (node (lf 1843297) (lf 8707691956389057855526) (lf 1843297) (lf 1843297)) (lf 141304224719069))) (node (node (node (lf 13221601413) (lf 3326245) (lf 13221601413) (lf 13221601413)) (node (lf 100617059377319) (lf 95668786282536) (lf 100617059377319) (lf 100617059377319)) (node (lf 7181393995) (lf 14094426194) (lf 7181393995) (lf 7181393995)) (node (lf 108807751488355205487820840) (lf 8117477220718175928376) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 85771571798148) (lf 3539291) (lf 85771571798148) (lf 85771571798148)) (node (lf 59926403915789) (lf 123156980039726) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438002440724053245970) (lf 8707709956493916209164) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990771) (lf 1044943972181082182) (lf 1990771) (lf 1990771))) (node (node (lf 10268893331) (lf 360483) (lf 10268893331) (lf 10268893331)) (node (lf 16443220133) (lf 1004392886252634124) (lf 16443220133) (lf 16443220133)) (node (lf 9224371956933029675162) (lf 9002776810074652622884) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 13872496543863466164280)) (node (node (lf 8117414157133615939724) (lf 9664593936) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570860077) (lf 12819251250) (lf 68723570860077) (lf 68723570860077)) (node (lf 843843) (lf 1098969576328790054) (lf 843843) (lf 843843)) (lf 115457138689183988937637950))) (node (node (node (lf 10268844167) (lf 3227955) (lf 10268844167) (lf 10268844167)) (node (lf 7046766631) (lf 1116985074618597416) (lf 7046766631) (lf 7046766631)) (node (lf 7315628107) (lf 1062972122370768988) (lf 7315628107) (lf 7315628107)) (node (lf 8255283307) (lf 7453367414664683094076) (lf 8255283307) (lf 8255283307))) (node (node (lf 5436088337) (lf 3244397) (lf 5436088337) (lf 5436088337)) (node (lf 3154485289) (lf 123157785346106) (lf 3154485289) (lf 3154485289)) (node (lf 1744981) (lf 9395896332) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 14093533264) (lf 2007157) (lf 2007157))) (node (node (lf 1261038683667218452) (lf 13423370312) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 101717107957911) (lf 1004413777510744084) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555767837) (lf 8707709969688055742500) (lf 53332555767837) (lf 53332555767837)) (lf 8389615707)) (node (node (lf 1269903) (lf 83570400264216) (lf 1269903) (lf 1269903)) (node (lf 1564847) (lf 882810542942093372) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 8560136020396645777450) (lf 1990819) (lf 1990819)) (lf 2105473)))) (node (node (node (node (lf 155659) (lf 3424519) (lf 155659) (lf 155659)) (node (lf 1008894837687255184) (lf 92369446043676) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 56630151028807) (lf 14966882372) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906676901) (lf 8707908131370195288106) (lf 15906676901) (lf 15906676901))) (node (node (lf 1138699) (lf 3260741) (lf 1138699) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 15033172012) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1071978770998051014) (lf 8560027917512914272268) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584194661) (lf 127555966140476) (lf 7584194661) (lf 7584194661))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11289920815357025861650) (lf 138552693194836) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134705007206597) (lf 107762072190996) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114389) (lf 134155183489116) (lf 16712114389) (lf 16712114389))) (node (node (lf 14698111115) (lf 117660831318102) (lf 14698111115) (lf 14698111115)) (node (lf 136901614297257) (lf 12819136548) (lf 136901614297257) (lf 136901614297257)) (node (lf 9298167940976811344028) (lf 127554355527716) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 68727329235005))) (node (node (node (lf 1409392645) (lf 3440925) (lf 1409392645) (lf 1409392645)) (node (lf 15369314469) (lf 8265123215508996046876) (lf 15369314469) (lf 15369314469)) (node (lf 44535120453701) (lf 13557555274) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 7305793459875714990136) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957921293) (lf 3293523) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403964965) (lf 1135026961187029036) (lf 59926403964965) (lf 59926403964965)) (node (lf 7583965257) (lf 7231952416195958210572) (lf 7583965257) (lf 7583965257)) (node (lf 16040943823) (lf 1044942872669454404) (lf 16040943823) (lf 16040943823))) (node (node (lf 117108525703317) (lf 107212584615960) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685041813) (lf 9150593980134220103758) (lf 12685041813) (lf 12685041813)) (node (lf 1108007568553951430) (lf 747687703466000420) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16577650871)) (node (node (lf 88521223348365) (lf 79172353753104) (lf 88521223348365) (lf 88521223348365)) (node (lf 94905178124558541550600218) (lf 1004406082405629994) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106390194929471084095471648) (lf 8560136018197622521894) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 139104664527037))) (node (node (node (lf 1105927) (lf 3309863) (lf 1105927) (lf 1105927)) (node (lf 100617059360903) (lf 109962437656616) (lf 100617059360903) (lf 100617059360903)) (node (lf 1053962173398212802) (lf 1044950575089516626) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136904835915945) (lf 990893079265935416) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9731956871) (lf 3440993) (lf 9731956871) (lf 9731956871)) (node (lf 3154436111) (lf 1116988373153480750) (lf 3154436111) (lf 3154436111)) (node (lf 133605092925651) (lf 107761535320076) (lf 133605092925651) (lf 133605092925651)) (node (lf 8255332403) (lf 129755660517446) (lf 8255332403) (lf 8255332403))) (node (node (lf 12282159251) (lf 113260637044780) (lf 12282159251) (lf 12282159251)) (node (lf 1098981675520901284) (lf 860290892316508172) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 53332555817045) (lf 7231952429390097743908) (lf 53332555817045) (lf 53332555817045)) (lf 136905775456441)) (node (node (lf 270359) (lf 900799097828081680) (lf 270359) (lf 270359)) (node (lf 1423205656064000028) (lf 882810542673657912) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 1925349) (lf 129753513033766) (lf 1925349) (lf 1925349)) (lf 2105567))) (node (node (node (lf 13490266247) (lf 3359031) (lf 13490266247) (lf 13490266247)) (node (lf 7046897705) (lf 954858784151683116) (lf 7046897705) (lf 7046897705)) (node (lf 7315529797) (lf 1099008064269221996) (lf 7315529797) (lf 7315529797)) (node (lf 8255266891) (lf 8560172059089269456956) (lf 8255266891) (lf 8255266891))) (node (node (lf 87970662170764) (lf 3457393) (lf 87970662170764) (lf 87970662170764)) (node (lf 7583686697) (lf 116561655005256) (lf 7583686697) (lf 7583686697)) (node (lf 64327135158341) (lf 1098955282677628940) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306045013) (lf 15838576720) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12416393367) (lf 14362632278) (lf 12416393367) (lf 12416393367)) (node (lf 135801968418983) (lf 14966489108) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369941) (lf 107763145932836) (lf 8389369941) (lf 8389369941)) (lf 16980599027)) (node (node (lf 1564823) (lf 100065759117336) (lf 1564823) (lf 1564823)) (node (lf 680003) (lf 12819333180) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 8560172049193664806954) (lf 7315726437) (lf 7315726437)) (lf 8658034801)))) (node (node (node (node (lf 1204357) (lf 3195157) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 1008892084880769052) (lf 417827) (lf 417827)) (node (lf 47834057990151) (lf 1062972120760156228) (lf 47834057990151) (lf 47834057990151)) (node (lf 9003074085041038983332) (lf 107764085456946) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9597722763) (lf 3293511) (lf 9597722763) (lf 9597722763)) (node (lf 129204361715851) (lf 927851479636181036) (lf 129204361715851) (lf 129204361715851)) (node (lf 8781650092016033906830) (lf 91268860657676) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389500973) (lf 8707908141265799938108) (lf 8389500973) (lf 8389500973))) (node (node (lf 46731190542357) (lf 3383707) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550824083) (lf 123159932829786) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269653364932) (lf 9932767252) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298276040563618513108) (lf 9003074078436385194076) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 33537050976269) (lf 83572547584016) (lf 33537050976269) (lf 33537050976269)) (node (lf 16711622809) (lf 1004423674189283364) (lf 16711622809) (lf 16711622809)) (node (lf 794719) (lf 8707908128071660404772) (lf 794719) (lf 794719)) (lf 114852675792889672658288700))) (node (node (node (lf 4630683653) (lf 3408159) (lf 4630683653) (lf 4630683653)) (node (lf 30239724216359) (lf 819747494782402600) (lf 30239724216359) (lf 30239724216359)) (node (lf 1477237857751474246) (lf 1098989372571549770) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 66528037642343) (lf 8117450199120411656248) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 80999653353768227677749252) (lf 3359063) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4094009381) (lf 138546787516460) (lf 4094009381) (lf 4094009381)) (node (lf 7583965201) (lf 8117396131735627300876) (lf 7583965201) (lf 7583965201)) (node (lf 16040714415) (lf 127556503011396) (lf 16040714415) (lf 16040714415))) (node (node (lf 14295474325) (lf 92369915838504) (lf 14295474325) (lf 14295474325)) (node (lf 16443138197) (lf 1135026961187209306) (lf 16443138197) (lf 16443138197)) (node (lf 9076798001593970114710) (lf 6789167521225479897124) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 66528440393785)) (node (node (lf 121506840682637) (lf 100065222246416) (lf 121506840682637) (lf 121506840682637)) (node (lf 138001260109995) (lf 12819185706) (lf 138001260109995) (lf 138001260109995)) (node (lf 1153045214564941984) (lf 8560172046994641551398) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 9445872513900345131196))) (node (node (node (lf 1237127) (lf 3326251) (lf 1237127) (lf 1237127)) (node (lf 8486285992611741450374) (lf 119858042454056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8634058124478159274122) (lf 14765514844) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136904835670185) (lf 120958627840056) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13892706443) (lf 3539297) (lf 13892706443) (lf 13892706443)) (node (lf 131403384971431) (lf 113261912113206) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361377491) (lf 891789697402585100) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662547) (lf 1044946171204337738) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429905047) (lf 7516741676) (lf 14429905047) (lf 14429905047)) (node (lf 1098981675520786580) (lf 12818939916) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 6241869909) (lf 8560118002699601379364) (lf 6241869909) (lf 6241869909)) (lf 1153058410315284712)) (node (node (lf 188431) (lf 1008885488885170192) (lf 188431) (lf 188431)) (node (lf 16980091037) (lf 12819300408) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 7231952432688632627242) (lf 1925351) (lf 1925351)) (lf 2056415))) (node (node (node (lf 11342651525) (lf 3211577) (lf 11342651525) (lf 11342651525)) (node (lf 12416524455) (lf 900819985864507436) (lf 12416524455) (lf 12416524455)) (node (lf 7315529741) (lf 666609716033650700) (lf 7315529741) (lf 7315529741)) (node (lf 16846266603) (lf 8560181066288524214332) (lf 16846266603) (lf 16846266603))) (node (node (lf 5570207763) (lf 3277173) (lf 5570207763) (lf 5570207763)) (node (lf 7583670289) (lf 13422690376) (lf 7583670289) (lf 7583670289)) (node (lf 51132995510293) (lf 134149814779916) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936103172250566740) (lf 1098999263142838352) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 828750302635278484) (lf 917539) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9076653869361651826838) (lf 1062954525352886292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890978005) (lf 891802891542118436) (lf 123709890978005) (lf 123709890978005)) (lf 16846315739)) (node (node (lf 1318945) (lf 116558433779736) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 1062954528037240892) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 8707755008982864412714) (lf 7852630117) (lf 7852630117)) (lf 17249050849)))) (node (node (node (node (lf 1204359) (lf 3326229) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 100066027552796) (lf 1466531) (lf 1466531)) (node (lf 113812943986823) (lf 14966898758) (lf 113812943986823) (lf 113812943986823)) (node (lf 7047274535) (lf 1044932977064804402) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 3539273) (lf 11476787339) (lf 11476787339)) (node (lf 1053944578863022218) (lf 1008919572671741996) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5436465169) (lf 6936741460621285212172) (lf 5436465169) (lf 5436465169)) (node (lf 15906717924) (lf 8560181070686570725444) (lf 15906717924) (lf 15906717924))) (node (node (lf 10182981046450943836164) (lf 3539327) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 133603213631667) (lf 138553498501216) (lf 133603213631667) (lf 133603213631667)) (node (lf 9003002017000365523092) (lf 120956211920916) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16712130803)) (node (node (lf 85837127663781805736280076) (lf 6420223621556246741008) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064487979) (lf 1062939679261450276) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843423) (lf 7231952430489609371686) (lf 1843423) (lf 1843423)) (lf 139105067245789))) (node (node (node (lf 1351813) (lf 3195173) (lf 1351813) (lf 1351813)) (node (lf 88858040197222780681601030) (lf 963862685005742120) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638012101) (lf 122610311200848) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642281) (lf 108863999754296) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 702640716170477700) (lf 3539287) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7315365933) (lf 109962840309806) (lf 7315365933) (lf 7315365933)) (node (lf 62128917192721) (lf 846753701128798220) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584194641) (lf 8707908145663846449220) (lf 7584194641) (lf 7584194641))) (node (node (lf 1677910023) (lf 13087604776) (lf 1677910023) (lf 1677910023)) (node (lf 12416491669) (lf 1564767) (lf 12416491669) (lf 12416491669)) (node (lf 104576584825608357357961242) (lf 765702101975515172) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 66528306077753)) (node (node (lf 121508719730829) (lf 116557896908816) (lf 121508719730829) (lf 121508719730829)) (node (lf 9224227824150619963546) (lf 860288695843356722) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 111061815083046) (lf 876645) (lf 876645)) (lf 9445872510601273245884))) (node (node (node (lf 13355835527) (lf 3244337) (lf 13355835527) (lf 13355835527)) (node (lf 2751782949) (lf 138549740404776) (lf 2751782949) (lf 2751782949)) (node (lf 5436432397) (lf 15839256684) (lf 5436432397) (lf 5436432397)) (node (lf 9150634525732254580904) (lf 8707854095871248138296) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7600842263877932630150) (lf 3211625) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1071961176664260774) (lf 136351656640566) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8043744303020015894674) (lf 909804095912099852) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315731) (lf 129755928952906) (lf 16846315731) (lf 16846315731))) (node (node (lf 31338296188949) (lf 95668451278894) (lf 31338296188949) (lf 31338296188949)) (node (lf 93696104730989123407855638) (lf 860277698713649172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241869853) (lf 7453331372673524531236) (lf 6241869853) (lf 6241869853)) (lf 1153058410315186360)) (node (node (lf 1319055) (lf 92369177608216) (lf 1319055) (lf 1319055)) (node (lf 516151) (lf 1044940129259290680) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 8707691958588081111082) (lf 1990891) (lf 1990891)) (lf 2023615))) (node (node (node (lf 13490266257) (lf 3440955) (lf 13490266257) (lf 13490266257)) (node (lf 15637749925) (lf 12482723884) (lf 15637749925) (lf 15637749925)) (node (lf 7315628045) (lf 6125057699778824273932) (lf 7315628045) (lf 7315628045)) (node (lf 16040943787) (lf 8117477222917199183932) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403094675) (lf 3375481) (lf 10403094675) (lf 10403094675)) (node (lf 11216124825265393434640) (lf 119860592590926) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 12544308438262509879316) (lf 8707601874500905631764) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104664576213) (lf 120960372670546) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6107389979) (lf 16644333688) (lf 6107389979) (lf 6107389979)) (node (lf 66524279136297) (lf 882810541331480612) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733455517) (lf 111061680865316) (lf 121510733455517) (lf 121510733455517)) (lf 16846119099)) (node (node (lf 6509830169) (lf 10201464856) (lf 6509830169) (lf 6509830169)) (node (lf 125908377215173) (lf 1099000917242314812) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564517) (lf 11409162282) (lf 7852564517) (lf 7852564517)) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (node (lf 10805780625) (lf 963853890657894424) (lf 10805780625) (lf 10805780625)) (node (lf 1026937276495052932) (lf 13153894463) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241445) (lf 127554758180906) (lf 15638241445) (lf 15638241445))) (node (node (lf 900812294652477572) (lf 3547567) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 32438747488267) (lf 14227767340) (lf 32438747488267) (lf 32438747488267)) (node (lf 100949364644900102929465358) (lf 7305649320498383061004) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 1044938474622943292) (lf 1941613) (lf 1941613))) (node (node (lf 12013756563) (lf 3219847) (lf 12013756563) (lf 12013756563)) (node (lf 11289668611578869858322) (lf 123159530176596) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 134704470319301) (lf 8707691946493453205524) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980582645) (lf 9003074072938827055186) (lf 16980582645) (lf 16980582645))) (node (node (lf 12550627475) (lf 1008919577168183374) (lf 12550627475) (lf 12550627475)) (node (lf 12416639129) (lf 945860936114782244) (lf 12416639129) (lf 12416639129)) (node (lf 139103053717661) (lf 1062939679261327396) (lf 139103053717661) (lf 139103053717661)) (lf 70926889558125))) (node (node (node (lf 1597579) (lf 3522841) (lf 1597579) (lf 1597579)) (node (lf 10773348921001831055364) (lf 136349911810076) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486466154191170060422) (lf 111063492853834) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 103366441533496) (lf 15638257831) (lf 15638257831))) (node (node (lf 7453250302387237781643) (lf 3490127) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7315234859) (lf 117655261069356) (lf 7315234859) (lf 7315234859)) (node (lf 53331750412305) (lf 8707628891700623392780) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211023) (lf 8707773037675025088580) (lf 7584211023) (lf 7584211023))) (node (node (lf 14295408787) (lf 89619862257680) (lf 14295408787) (lf 14295408787)) (node (lf 12416606357) (lf 927851481917931592) (lf 12416606357) (lf 12416606357)) (node (lf 12618104422856248573974) (lf 8707908119275567382548) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16577880247)) (node (node (lf 121506572230805) (lf 900799095143497744) (lf 121506572230805) (lf 121506572230805)) (node (lf 32439015923739) (lf 860285396771553322) (lf 32439015923739) (lf 32439015923739)) (node (lf 12987084341976450695248) (lf 7231970444888118886438) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 141304224653533))) (node (node (node (lf 11074183301) (lf 3162407) (lf 11074183301) (lf 11074183301)) (node (lf 96218610196615) (lf 783718701655769128) (lf 96218610196615) (lf 96218610196615)) (node (lf 129207314800843) (lf 14966997074) (lf 129207314800843) (lf 129207314800843)) (node (lf 108807456308923179341512744) (lf 8560199078488010473528) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5301739535) (lf 3318163) (lf 5301739535) (lf 5301739535)) (node (lf 59927477723149) (lf 11677859886) (lf 59927477723149) (lf 59927477723149)) (node (lf 102158438020455122562727954) (lf 7305793435686459179020) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255348851) (lf 1062958370958999622) (lf 8255348851) (lf 8255348851))) (node (node (lf 10268893319) (lf 1335340) (lf 10268893319) (lf 10268893319)) (node (lf 16443220117) (lf 860280996711710732) (lf 16443220117) (lf 16443220117)) (node (lf 9224371956933029609626) (lf 97867541135396) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 13872528070710259417144)) (node (node (lf 8117414155484147122316) (lf 136349106503696) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570860061) (lf 1044940128856637490) (lf 68723570860061) (lf 68723570860061)) (node (lf 942187) (lf 115459861659686) (lf 942187) (lf 942187)) (lf 2105595))) (node (node (node (lf 11342585991) (lf 3277107) (lf 11342585991) (lf 11342585991)) (node (lf 3825541157) (lf 1134999473396514856) (lf 3825541157) (lf 3825541157)) (node (lf 6241738765) (lf 1099000919389798492) (lf 6241738765) (lf 6241738765)) (node (lf 7315742795) (lf 882808886426894396) (lf 7315742795) (lf 7315742795))) (node (node (lf 10035389081661512728588) (lf 3285391) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 3154485265) (lf 12483166266) (lf 3154485265) (lf 3154485265)) (node (lf 51132995625029) (lf 990868890010124300) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306159701) (lf 1044950569250865232) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1261038684137005078) (lf 13825761358) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 101717107859607) (lf 105013293219860) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389402717) (lf 9002857874867945439268) (lf 8389402717) (lf 8389402717)) (lf 8389615675)) (node (node (lf 1564827) (lf 1116976278525018136) (lf 1564827) (lf 1564827)) (node (lf 565315) (lf 1004411581171810364) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 8707709972986590625834) (lf 1597603) (lf 1597603)) (lf 8658067577)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293453) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303139) (lf 819740897712635932) (lf 303139) (lf 303139)) (node (lf 43435608825863) (lf 1004423676336767044) (lf 43435608825863) (lf 43435608825863)) (node (lf 16443547845) (lf 101167015591986) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885787659) (lf 3293509) (lf 2885787659) (lf 2885787659)) (node (lf 90068884532266470469812234) (lf 917548) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 999912930287337614) (lf 8707601870102859120652) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8389533805) (lf 129754989428796) (lf 8389533805) (lf 8389533805))) (node (node (lf 1220629) (lf 3506557) (lf 1220629) (lf 1220629)) (node (lf 12550856883) (lf 123159664394326) (lf 12550856883) (lf 12550856883)) (node (lf 121510330671253) (lf 8707745989688981749780) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664461525) (lf 129757942218856) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14698373275) (lf 119859854573658) (lf 14698373275) (lf 14698373275)) (node (lf 136901614297241) (lf 11006631972) (lf 136901614297241) (lf 136901614297241)) (node (lf 1135030266232520860) (lf 129753378816036) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 68726792364093))) (node (node (node (lf 2483134469) (lf 3490077) (lf 2483134469) (lf 2483134469)) (node (lf 15369281669) (lf 9298140883638609985564) (lf 15369281669) (lf 15369281669)) (node (lf 57729259987013) (lf 14966931530) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 7453367412465659838520) (lf 16577781927) (lf 16577781927))) (node (node (lf 1946296333) (lf 3375445) (lf 1946296333) (lf 1946296333)) (node (lf 33538124898317) (lf 123152819290156) (lf 33538124898317) (lf 33538124898317)) (node (lf 5436416017) (lf 7453313345080875483148) (lf 5436416017) (lf 5436416017)) (node (lf 16040943791) (lf 1062957271447371844) (lf 16040943791) (lf 16040943791))) (node (node (lf 10268876933) (lf 10939990040) (lf 10268876933) (lf 10268876933)) (node (lf 16443220147) (lf 1117005965339525198) (lf 16443220147) (lf 16443220147)) (node (lf 999917328870719638) (lf 91270471270436) (lf 999917328870719638) (lf 999917328870719638)) (lf 9150697582724241866934)) (node (node (lf 103914654638229) (lf 1116971880478507024) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916399648939) (lf 882810541734133802) (lf 103916399648939) (lf 103916399648939)) (node (lf 12987084341976450596896) (lf 8707709970787567370278) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 139104664395965))) (node (node (node (lf 4765048839) (lf 3162411) (lf 4765048839) (lf 4765048839)) (node (lf 127005875364007) (lf 113260972589096) (lf 127005875364007) (lf 127005875364007)) (node (lf 981897982089117834) (lf 1062964973599031378) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136904835899593) (lf 1044936275599687736) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11745239183) (lf 3473761) (lf 11745239183) (lf 11745239183)) (node (lf 7449468967) (lf 102266795671606) (lf 7449468967) (lf 7449468967)) (node (lf 118211795902611) (lf 8117450174931155845132) (lf 118211795902611) (lf 118211795902611)) (node (lf 7718199347) (lf 8707908146763358076998) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429642899) (lf 113262784528428) (lf 14429642899) (lf 14429642899)) (node (lf 1098981675520901268) (lf 882810539720867852) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 6510321755) (lf 7305739405685070168100) (lf 6510321755) (lf 6510321755)) (lf 141303956283625)) (node (node (lf 270351) (lf 8265069165716397735952) (lf 270351) (lf 270351)) (node (lf 12685107357) (lf 909832140437930040) (lf 12685107357) (lf 12685107357)) (node (lf 1990885) (lf 134151559610406) (lf 1990885) (lf 1990885)) (lf 2105535))) (node (node (node (lf 10268844165) (lf 3424567) (lf 10268844165) (lf 10268844165)) (node (lf 101716168335525) (lf 1008901980485435436) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436383245) (lf 1099008066416705644) (lf 5436383245) (lf 5436383245)) (node (lf 8255266859) (lf 8707746011679214305340) (lf 8255266859) (lf 8255266859))) (node (node (lf 1204243) (lf 3482023) (lf 1204243) (lf 1204243)) (node (lf 7583686673) (lf 117661166649416) (lf 7583686673) (lf 7583686673)) (node (lf 46734814781461) (lf 120955675049996) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676557187077582389332) (lf 16375513168) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10805780629) (lf 14631329882) (lf 10805780629) (lf 10805780629)) (node (lf 7010591510958326464662) (lf 990896931314827284) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820701) (lf 8117450188125295378468) (lf 6241820701) (lf 6241820701)) (lf 16980599019)) (node (node (lf 1564815) (lf 102264782405656) (lf 1564815) (lf 1564815)) (node (lf 1614019) (lf 1004423675799896124) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 8707746001783609655338) (lf 7852597349) (lf 7852597349)) (lf 8658034785)))) (node (node (node (node (lf 1335429) (lf 3227925) (lf 1335429) (lf 1335429)) (node (lf 1351843) (lf 85769423519772) (lf 1351843) (lf 1351843)) (node (lf 98531217821732469624815622) (lf 1098986074036666436) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 8707755013380910923826) (lf 1892455) (lf 1892455))) (node (node (lf 10403029131) (lf 3375433) (lf 10403029131) (lf 10403029131)) (node (lf 837765199679471754) (lf 1008916274136809516) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436465225) (lf 8560036924712169029644) (lf 5436465225) (lf 5436465225)) (node (lf 110016824881924623630630956) (lf 9003074060844199149628) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10182728842672787832836) (lf 3408255) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16308986035) (lf 14630649946) (lf 16308986035) (lf 16308986035)) (node (lf 990909030104334484) (lf 1044916484390387732) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147479) (lf 9003074085033454960744) (lf 8121147479) (lf 8121147479))) (node (node (lf 51131384569877) (lf 85771570872336) (lf 51131384569877) (lf 51131384569877)) (node (lf 136901614182553) (lf 1044940127917113380) (lf 136901614182553) (lf 136901614182553)) (node (lf 778331) (lf 9003074047650059616292) (lf 778331) (lf 778331)) (lf 114852675792889672121417788))) (node (node (node (lf 4630814725) (lf 3490079) (lf 4630814725) (lf 4630814725)) (node (lf 30239724199943) (lf 11274649640) (lf 30239724199943) (lf 30239724199943)) (node (lf 1477237857751474244) (lf 115461539381328) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 62129454243913) (lf 8560172056890246201400) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 86321394720907) (lf 3408215) (lf 86321394720907) (lf 86321394720907)) (node (lf 3020201997) (lf 100067235512366) (lf 3020201997) (lf 3020201997)) (node (lf 62128917192777) (lf 8707691942095406694412) (lf 62128917192777) (lf 62128917192777)) (node (lf 1076488969238724782) (lf 129755526299716) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7822122132367603810436) (lf 107213658357800) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12685090981) (lf 1117015860944175200) (lf 12685090981) (lf 12685090981)) (node (lf 1794139) (lf 6936741473815424745508) (lf 1794139) (lf 1794139)) (lf 66528440295481)) (node (node (lf 103914386137229) (lf 102264245534736) (lf 103914386137229) (lf 103914386137229)) (node (lf 7010609527555859234970) (lf 1044940128319766570) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564941984) (lf 9002893904764476096550) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 9445872513900345000124))) (node (node (node (lf 1368199) (lf 3359023) (lf 1368199) (lf 1368199)) (node (lf 8486322021408760414342) (lf 123156577386536) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436432453) (lf 14967079004) (lf 5436432453) (lf 5436432453)) (node (lf 1117020816129425608) (lf 127555697705016) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11745222791) (lf 3162467) (lf 11745222791) (lf 11745222791)) (node (lf 131403384971407) (lf 116560447045686) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410953375891) (lf 108861046964236) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662515) (lf 1062960569982255178) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026202252887867526) (lf 13087146028) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1499191) (lf 14966423564) (lf 1499191) (lf 1499191)) (node (lf 68725718605909) (lf 8707691955289546227748) (lf 68725718605909) (lf 68725718605909)) (lf 9445854497302812360888)) (node (node (lf 86441664369572614215221262) (lf 9150593946049359642640) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 138551150198940) (lf 14966784056) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990887) (lf 828755795293700138) (lf 1990887) (lf 1990887)) (lf 2056383))) (node (node (node (lf 13490266245) (lf 3277113) (lf 13490266245) (lf 13490266245)) (node (lf 128105521160359) (lf 954863182198259756) (lf 128105521160359) (lf 128105521160359)) (node (lf 7315628101) (lf 81373255860236) (lf 7315628101) (lf 7315628101)) (node (lf 15906726091) (lf 8707755018878469062716) (lf 15906726091) (lf 15906726091))) (node (node (lf 3422773267) (lf 3309941) (lf 3422773267) (lf 3422773267)) (node (lf 7583637521) (lf 136352864600136) (lf 7583637521) (lf 7583637521)) (node (lf 64327672045589) (lf 8707908114877520871436) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028083) (lf 1062977062656868432) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269787) (lf 1335408) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 1062972117538930708) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218715) (lf 108862657576996) (lf 139103322218715) (lf 139103322218715)) (lf 16846315707)) (node (node (lf 2214830105) (lf 117657945423896) (lf 2214830105) (lf 2214830105)) (node (lf 1613893) (lf 1062952873400983612) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 909820588586516522) (lf 7315693637) (lf 7315693637)) (lf 17249018081)))) (node (node (node (node (lf 1335431) (lf 3375385) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 109961632350236) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 1004423676470984774) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 1062947375842721842) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 3391821) (lf 13624270987) (lf 13624270987)) (node (lf 8633913991695749628042) (lf 113257214492716) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750412361) (lf 7231889365801174908940) (lf 53331750412361) (lf 53331750412361)) (node (lf 16913375466) (lf 8707755023276515573828) (lf 16913375466) (lf 16913375466))) (node (node (lf 10182981046451145187332) (lf 10939924496) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 133603213598867) (lf 16643981424) (lf 133603213598867) (lf 133603213598867)) (node (lf 1098999269653250196) (lf 127553281785876) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16712130791)) (node (node (lf 85837127663780156267462668) (lf 92368640737296) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33539064487963) (lf 1098983323445657636) (lf 33539064487963) (lf 33539064487963)) (node (lf 1827035) (lf 828753596270444582) (lf 1827035) (lf 1827035)) (lf 139105067180253))) (node (node (node (lf 1613957) (lf 3227941) (lf 1613957) (lf 1613957)) (node (lf 88859811120685952419553314) (lf 1008898681950535720) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 127556839325892) (lf 127556167467088) (lf 127556839325892) (lf 127556839325892)) (node (lf 62129453998121) (lf 8560181064089500958776) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 79174300680324) (lf 3359067) (lf 79174300680324) (lf 79174300680324)) (node (lf 7315234829) (lf 113261375242286) (lf 7315234829) (lf 7315234829)) (node (lf 1728595) (lf 103363488743436) (lf 1728595) (lf 1728595)) (node (lf 8657969257) (lf 9003056050843736145988) (lf 8657969257) (lf 8657969257))) (node (node (lf 3691192343) (lf 900812295390167080) (lf 3691192343) (lf 3691192343)) (node (lf 16443187365) (lf 860268902083624972) (lf 16443187365) (lf 16443187365)) (node (lf 104576584825608357357895706) (lf 93469494558756) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 70926621024313)) (node (node (lf 6936696433977169445004) (lf 117657408552976) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9224227823600260169882) (lf 882810542271004722) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942181) (lf 11140726822) (lf 942181) (lf 942181)) (lf 1056887))) (node (node (node (lf 11208417415) (lf 3326257) (lf 11208417415) (lf 11208417415)) (node (lf 31338833174565) (lf 927833889731887144) (lf 31338833174565) (lf 31338833174565)) (node (lf 6241738821) (lf 15839518828) (lf 6241738821) (lf 6241738821)) (node (lf 1117020816129196200) (lf 8707908139066776682552) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1187857) (lf 3228009) (lf 1187857) (lf 1187857)) (node (lf 1071961176664260750) (lf 138550679928886) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929188018558074372242) (lf 111060070252556) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315699) (lf 134153975529546) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330428900450345598996) (lf 12215148598) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93696104730989123407757334) (lf 860280997248581652) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605853) (lf 846766895268331556) (lf 68725718605853) (lf 68725718605853)) (lf 1153058410180968632)) (node (node (lf 1564833) (lf 756688307798474776) (lf 1564833) (lf 1564833)) (node (lf 516143) (lf 1062954527768805432) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 7231970447087142141994) (lf 1925315) (lf 1925315)) (lf 1958111))) (node (node (node (lf 13490266265) (lf 3506491) (lf 13490266265) (lf 13490266265)) (node (lf 15637881001) (lf 954865381221548076) (lf 15637881001) (lf 15637881001)) (node (lf 12249124504285802479628) (lf 6272631652368769122316) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16846250187) (lf 8560199080687033729084) (lf 16846250187) (lf 16846250187))) (node (node (lf 12013707411) (lf 3424633) (lf 12013707411) (lf 12013707411)) (node (lf 1369155862459121680) (lf 123159127523406) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 12544308434414017740820) (lf 91269397528596) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980549875) (lf 127557442535506) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537361555) (lf 16644595832) (lf 10537361555) (lf 10537361555)) (node (lf 66524279136281) (lf 1004410480049553444) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053766813) (lf 8117477209723059650596) (lf 139103053766813) (lf 139103053766813)) (lf 2072701)) (node (node (lf 6509830161) (lf 136349643374616) (lf 6509830161) (lf 6509830161)) (node (lf 1026937276696404162) (lf 891820491177246788) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6778560549) (lf 1044928579018293290) (lf 6778560549) (lf 6778560549)) (lf 3195139))))))
set_option maxRecDepth 524288 in
private def p30453 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x213e36486cb1ca6042c70748478f1213dc37948019e96354c2c88d0500663e0472d8031041e17ac113883b0ffa235c4278841100e174c2e888091c6600fc015860b1cb2172c5eb88011bb219a415688471c860fac04985c9051a186c1648e3d04b210e42138401099e3db2423c5eb0ba21734401cf7b08a520060188f4b1aa6202471985911a0a00cc10785eb044e20ec3fe88610ba6174401f802b01de174c2e6829d07360c3418a8e0e8b2300c42e985d11f02396c7a58d53101238cc01f802b01de182c72c820f0bd617345ea8bd701fe383c3658f79100620ec41e87fd1002218442d830d0736224c7c38dd9053e16446d082d31f3603ec65980eb035a02f22c8c5cd1f02396c0188f4b1aa6174c2e888091c6600fc01580ff1c1e03bc10786cb0bd6182c72c8f79100620ec3fe8861061a0e6c7c38dd9053e0b240808e530b22211c272861d0482013c7bf4f9b85921aec17e80e31c953e1e7a58d53041e3e0472d80310ba617444048e33007e00ac07f8e0f0d9603bc2f5860b1cb23de4401883b0ffa0404729859111ae13941f686690b92186c7bfce3d08721002449c5d30b9a0ab44494803841e2f545eb8e551966088c16188031c4d3de67a58f6984d2354a72ac20f005e3de22c8c3ed107621043fe8807115223d426386f31f1214dc3bf87891c4e395428781bb0b2120267c08e5b0ba217347c3883b0ffa22a44048039007632cc682846308f213e47218e551ed2114a404cf87108620244478f4b1aa600dc1f380311f02396c2f585d30ba200ac7bf8d0509f20fec2198e4a9f33118c7214f7f81de210c404888f10761ff445483e71f02396c2f580ff0202383c72986cb09da13141fd85211efd3e1e7a58d53006e083c2f58f869f2f064408e4f8b841e0aa41144f7f8ba2172c215842f084e38f27a5c60d1cb2184c7bf4f49840205d27a3c4771ca9224e14e8dd890073e440db80fb01d202ea018c893100639640188e271e8e184c7198035068634127a3c893100639640188e270ba617345ea8bd71aa600bc6598f471bb23e5414e4f479126354c02b8da104c2200c72c821100b238f430d804d05963d1c7a548038c1a182c6a980371c6500c602b8da104ca17ac7c08e5b009a015c6d080591c7a186c00e8893006237647a48d530c2638cc21788030ffa236c32386b91c95200e1588669000608442e985cf10053d261588669000608447c08e5b0bd6174c2e78261044620ec3fe8803908e213c4308243051e3d241ab839b0642383a018c89300ae368410885eb0062354c13080371c66182c72c8f8b0586088a018c89300ae368402c8e3d00aa014c0088f811cb6174c2e68bd517ae184c3068e331cb210bc01880351966341414d82c91006068e05d81a3035a07ca401c0df04ca200a7cac05500a600447c88f8d876207ca449c89300ae36847c78e331f1a354c3068f7d9efa3962472c8fb11c93e4e23d8cb29f2306cc07580ba9f1b015c6d082110bd63e327c7c2110bd6184c6a98f8d84c2089a449c0591c7a013400e88931c663e343098d529f1b013402c8e3d10761ff442380571b42084430d826104823e2c1658dd89127210c404888f10761ff4449861b07d23e0472d85eb0ba2173c217841707f6148427284ed09be394a7c5c5cd0ba6016471e861b00ae368441d87fd108e0134108826104820b2414d4f898f161bca7c0c6091f0239627c3c269044d3e1613482249f0711847214f818c1e3dfe7198f7d88da392a7bdcf7b09ee13c472a85411ca53dee45588f51ed21bcc3c48e549ef30b141144f778e5a05541b94f758866395a0b7c16f02d607ca7b9c5e30b9e101a7b8c4f101ea04727b7c5fd04513db639681550a613dae0fc81d70b5620cc48a88c89ed314dc2a08e5307da1b2407a84c69ecf04747b2c8411033239c40c4f638e961d3c3f14f61808a100a7afc1410e2e059c3a38f5d904a234c4814f5b87ba04fc38c835f0e8e21b448a88fc91c71dc42a2408b813202ea044c08b002202222dcc59d0b71237e1f98683014a1142401c6bb0bda0af43c582fd10b62174400880311c6237c34b85c10c8d37c66ea873d1be103ee07e80fb03e53d2e1538f4a9eb318143058d949eaf1eb434f4f558d6a12427a9c3e505bd1ef62d186b509291eee3dd87c70f793d4679b81f29e9f168c2484895828e07ca003c8c71129000600380010c3a09027a4c007000a3d227a0c3ef1e813d36482884e9e97001c0018669051921e60a581f29017202c43c48dd900223727a4c39d0d960c32433c80710cd2126424890710c53d1e42882409e8b241c4244f438c0e184c3068ebc9e83183c289840685b70f9416d48519092241c4284f3f920a211a79ec86510a723ec4294f3b919e204647788109e73080c05c81c08d47053c0a9802a8d3f1a8c2e6869e9e6f05440a6802a828f051c0a2802a9e6b1dc40c285449e67018c12b4f3190f624544844f2f80ce01c40154f2d85720adc1508ca69e57363c15f8c8a9e530afc1528de69e4f1b0435e8e5e9e4b076c0f181c49e473c8c71a84631c893c8e23384791c5d3c867908e4908f638ba790c46908c638e278fc1dd03ca0712112c20f04492ca635e86c11d292c965928f1d139b2ca425989cc9e3b12ac2578497139d2c9625684b109362c9278dc05b00be07ca78cc045080d3c2e67984791e15) (ReplayFast.packedGroup 6 0x1f1241bc9130f89172646b85c8906723642e441d7906e075a406c83903ad201641981d680a32034028400f900a003a3ffc7ff001d1fee3fd800ea04b0124287840687570f6c1d543ad87b60eb229ec5970a7914962cc85248a47166429145278b32149a242c59b090912262cd8488898f0fb426345ab8b2a16aa2d3c5950b4d16a62ca85a8a03b0fbc814501584e240727f7c3e12029238e2cf88e29fc71f4c7f14fe184323f8278cc3ef1e313fb61f78fee915716844554fd987c23f627d8c3f51fd93eae3188faa812719c40494fa387e63e8a7c3c6e11f613cce1f98f869cab17e472a4e0f840a383a729c3db1ca5105e1f98f3287d30fa420b4f73808a3dca7b0c3ef1ec13d663098f589e6b15fc79a42dd87ca0b72171c3e505c512562d18494852f086c14b429b84360a6a14cc21b053110161f7840488070fbc201440187de1002203c3ef080d0ffe1f783fe88ab0fcc22a444f87e6113a226c3f30899123e2d1848e891b168c24644938b46124a1b8c3e306e10dd61f1837486ef0f8c1bb44db87ea136a1dfc3e1077d0ee61f083b8876f0f841db42578432095a12cc21904b10a7610d829c89c70fd427144dd87ea1372128c21904a1109e1f884268a6b168429a45338b4214ca298c5a10a610dbe1f1836e86e70f8c1b94321843a0c8214fc21b053d10a61f88428884b0fc4212442187e21082211c3f1084511461f9845088a70fcc22944e187ea1382296c5a10a5914be2d0852e8a93167c2a445458b3e15122a3c59f0a8d16ce2ce85b28b6316742d845b78b3a16da7fac3f120493e963068fa49fbf0fd47ef4fcf84363f3a2f3c5e71fe93db62d08f6c9eef0f8c7bb4f4180923d0281cc163206f2334410c90110410b7e12882570c560b7a41ac83503ad3f067e083fa90df240443750358de240ce1fd888f11ed40c60798ffaa05f206c47b502d80b6408c12a502b8c5e189c3ab50298c16101a813c7e305b207ca812c0630c6210a23b6c21d0ee61db4190502381ae034c01543fb87ce0fea2dac5810b69408617882f31389346e68d84f109da343268dcd1b09f23ac280fcdb309f233fa80ec217007a3f842e580c4a037063406581f2a02f05e42cc9017098222fc4608915121a20a445b819b039a149280cc7ef0aca401c0fc88d5033620c64438830a02f05f43b584c10a7940563b983b88b5f16542d7501399fe36ac0ca8c94a0233ad468f84f51e11403e1f1814906dd40360bf802aa01707e42b285950fde16ac3a09009919a23fe48088fea00f16540fc85650b55401680289dd06fe2922802c38106fa27b2801cb091622130458b50018c4e19627dfc6131f7d3ffe1858ffd90c222227fdc3e7006a046c7e083fa9fe33fc44ff4ff995d2289a7fbc5a10e52107c2994ae995d22a427fac5d90042095a1ddc3e107753fce02b808090ab221442a4ff194b60dec56e4fef8096101a7f6c10109c13fae7ee8fe09fd300740404fe79b12139c6b64fe5864200ac148818b07793f8e3e586730f713f8602b82569fbf167c2d084da9fbb18bc31587e2861708541854fdb85de2b22574c3c315d13f663b983ba89bf0fd426f4fd78c1a03127eac5e90ce61ed2129c2190c4e094a1dec3e107793f4e1f0877307793f460c181c49f9f1a0c052829c85c30f941704c9d994e32741538cc4994f0af41518ca69e530aec7944fcd8be219227e5c213011e0a227e4c2dd1f8f1acc35785e89f8b1f443e3875c9157052c29840938426024c147488f918e223a40dc8c71035089e2fe820f115622a44738905108223cc1138fc387021bc27e0c891103b221440e4fbf80960312750c6311d4112462ce80d109213ef606780ec9f7717e43348213011e39541468fb99e9a20ea7dbc2310fe61f8a3a9c3f10b461684214474d8e9a1d4c3f14fb585c6027c06d84509f67024c1464861920a21827d8c10b09c50d761ee835c9f5f181c0624fad87e2017406d84289f570d8c7504fa99d5211ec6724fa78c0e3e9602180c49f47026c2274f8f8b421a8c015817f03e5215e48a88569057232c3b7c90d105508c63b7876d0bd1031610b82308183030400980c484ab086412a4f3381361142750c2191e65337666e8eaf1f1e3a8266eccdd1f43118c2308cea99bb3b5c23d8cdc9f3f19fc228844d004a1dd42f44f9d8ee215fc3dc4f9b82f614fa7c7c46908c2332a7aac5a301b63d527c3c09b08a53e061f882e10922018c2144f7f9efe3abc23c8cea9eff11dc23e8cca9ef7370c23d8c929d57339c779847b1d553de63008f4b8cee1a72468c8d311a1396e02080fb0055394e3b5817d0755383e2ce85830b6907262cf83e10efa1f8a0e3c1c703b20722682c4f901e60472449c5f3044d105e30f804f082d00c60188e570c0a38cc3008f7c909f1aec34b475f841e20ec113475b8ebe1f243ad4809837a030a401c20f044d199e45a8915103d00c63338e590c1638cc01888031c86026c403ccb308de392a401c6671cb2182c719880188ae392a3fec7b10d3d199e333845b1c95199e0188e430136164665984751c9500c67c08e5b0bd6174c2e885cd00623d2c6a9820f101238cc305803f1cb200ac2c88d050066213c4008da10c3a3e3c41d88410ffa201c46b880307d6199c2e448019f02396c01885d30ba23d2c6a988091c6600fc015884f04d22002401c8031c85)) (q (ReplayFast.packedGroup 6 0x210289dc03f087a100a89cc03f080d44de36586f0a26b04c40ba513387c60f94898c05704a144be1ed8767106d418e83182248a6b175c21285348dbf086c10c82dc8a6b136429a46db8dbe1b6a896c7670f2d44ae18c810d0daa0d42894c0330441449e3078f608e1f1bf43878fc68e831c5c3a051258f9616e2866c6790d311aae06486aa91771c5c0a08526914b07fc06390cd0b5d1f0606388bb116a229446484890f8212e2891c7f30e0a1d62890c7f70eb1033606580cd0055447e0c0817f223b01bc032802aa23705e43b383aa897307fc25c85aea2331c6c0a1835ea22f0f24142906ea22b050438b852491ab3ed43cc48738b5e442c43988d4a2273cdc015831106e5444618a83ba9cb7026410d8e5aa21f0264061482b83f205ec2a9882b0b5519860fc8660a21b0dfc87a510b86fe04fc38c835ea2130afc15c8c8ca20f0afc15c8c80a20b365415b8cf6a20705540f94f2b9e56440615c82b719e543fe3488798a1fb055429a4fbb8eca3eea87dc1fd02cd43e638b8742a1ef102c76550f5827e43c2879c17f037d0416084810503e528be2b385690a9e28ba4f4c9e90d1e2792505c6950d26282a878c7ef20cf07f483350ef8022006c06150ed83060f3c0df50a387c2060c0f94b378af216da596c1830779275e14d86ad2145274e4e98b3713b2129c59749d393a612f42548b2c93a7275c25289d2a1d71ad406d8492a17f050c85f50e98132439e33c829aa1030f4c84050b589621264597466182f21dac2a983ad216a067232fc65f0b961982872c0390175438e2658530a1831ad486050e185b607ac1bb50df8d020a7286ec1f9096241c286dc7650f2d43660b3882510e1244648881a0a1af42d40cd50d58076020a869c14d06dd434616d82911e6d433e7d9808286370c6c81150cd890e432e45288cea18f158c0fe90c6a193055429950c78b563ed43ca47c590e61f12862c24720c93eee3f58fbaa187408c17050c181b60b8285fc71b06b942f67aa8fcf1fd541a683488a2a17706240f950b98f921f2c85850b79062067285ac82f10fd42ce020808aa15f091416e82db0fb242ba858c24505c242be0f58374a15b132c7b64feb81b63faa855c045203942a67d98080a14f3ed42d550a5807e1002851c6831e9d41fe0fc811520fe401a850c0cb01d9427e0c783baa13b082c84dc7f50b71426646088caa12f418c1fd509583ba16e2849c8b5119216ba848c24d063600aa81fc7f5207d423e0bf81811e5d423605b908b81723e3a007c13d02760c2c433800ea0db05e4836508982fe06040155087830e07ca842c14b0a6541b61e3906ca10704fc0b3508183063f4a83fd03702d141f63e487d10f7141ee39287e2a0f3110c355c6ab090d1b6e36d87e2a0ef192483ac8dd107941ce4668899086941c62b587eb0b5941be0bc906d8ece0eb2835c6790531328615b8ca090f3168443c41298252048401550699172149a833c5af206e059a832c2db05c21abc14e5063908a2242830c5770b6d417e3b584430a7d41760648488a0b71df42a450598a92151c2658592a0af102c38d90558286149a829c14906e5414602080bc863f1ddc0c3831f077d413e08a8d20921f1a3c3f4857302f61d942218797121e14fa488c82d1042058a418c831122141360a48374a097015c12a4fbb9f7616b2824c62704a9411e30583fea08b06142a350438c62109a487c89b121d231641388c4a083033c7a9503f8b0a405a415c82b033940f60a48174a07705e40ce50358136030a816c6a708161222814c2090b71409e10585b6a037082c2dc5017840a16da802c40b08693fc60bd8765098214f27f5c6b51ea53f9606780849f9318141ff4fbb8f2e3ed647a88ca9f67014c02a81f29f3f180432c4f9b83ae235a7cac01b01013e462fd90349f1708747f24f8187ca3e027bfc5fb0ebd3dbe1f290269ed7156480b41a38082068a7adc5951ed53aae00d8f9485bf086416f4d0587ca3f22653c2191fd524761f98fb49237086481649199a363ae248bc2bb194d211e2fa8846922b17f47c4491386fe3d6a486cf7f1d5516d62ce85b49217167c80d4907a00a3fc2482c2c51f7524063388fb291f7165c7cd48ef80663dba469c5fd1f15224e1078892918f00e47c848c387e63e7a443c0351a090c1e10a83068443083c110428b84260a2a147c213051d0a36109828c8b5b16542d6435f87ba0d7a121c211048508fe108823e84830844120423d842208f21b0c3dd06c10b461ef82d08447083c111428984260a22114c20f04510c3610a830c8613085418444c587da1312264c3ed099114fe2cb853e890f166c243480d910e2032439c88710e5209e443882683af234c0eb482f91a620ba453c8d3114d226e46988c2910b234c44d482591a6209242fc88510bd2116442884490d72214435480f918e203a456c8c7115923b647788ec914b23bc452405192020142459c901116522e648088b89133240444c48f5921a242a460c90d118122c648688b0913f243444f4837922a20da402c915100922fe48a88be916b245445a48a1922a228243dc91510f521b648a886c91cf239c47a488391ce220a43bc8e710ed220647d888090bb23ec42e4875920e21d242dc90710b5172648285c88ff724143fd48a9920a22a23e2c91d0f89236648b87c491af246c3e248399232) (ReplayFast.packedGroup 6 0x3e22129c445170217741968253169e2f9448a8baf055224545d7821507ca19761658a6a84a7085401b825311f22114322c25d1005094e5aa832d064e2e042e785dd0bae03fc19a91590606087432288fb0e6224541298bb517da1b143798731008200dc2f185cf0bae085410888d30f1a0aa441d88431e9a223c1fd842b05962d844808bdd17b22f3c32e81b901363cbc05e4b61842a0f94165916102622b02129c037042a31ac129825f1006210c44783fb0856195a48ac3e107ca2e0a47dd159066a19145c086c50de23182322cc6109da3112222c21504c2191401b8445066a0c9c449883d11ba085430e863317fe10cc61c48c58e7a1bc2222cb6b0c8a00dc1f382150c3a09848ac8211112620ec42188411036239c48a84f9188a22a407a86c91ee2046c2e484c5098e1bc437981f7028211143b2855d11f61cf44628166922b00dc10a82611126210c447881b0c66087c8ac823307c20f8c48a8b5316b603d427786d707f6046c190842b02b2005400e832916c1245601b821504c2224c421888f122a45345d84bc986520a025d8d159176613bc1fd84331761245601b821504c2224c10f9159188a210c447881b042a187431983e107c603d4277811b07f605642158433122a0c846218329003a005410a823316c30a0404349158d8a1b5c1f38215042220ec45485c9098e19a4338853718da45d461a4645969e085413086451126088c0198b61229a0cb45e44645969e210441f883d11ce217446e8c0118261aec60982150c3a0984319821f0466191448a8c1706520a0452c4c01979a2ebc600821504c20a84602c2cb05f530063608c00979b0f841f28679170524568ac8c050e7a1b245e68323064e2f945b084f112293f3616282249eff21141114c698c361ae4218864698a71b043234be385ce2b1a5dec2ef13d52e8e07a811a84a72f8c19a8bbc842b2e8c1f183e5042a09e41294c3f836e030a611cad306fe2bda608c0f5172f0f841f1915906421b5c62943a58c021a7210acba3074a085220dc37f14e50e961389132842b106c10a83a50be617c45be43a5982217fc5cb43a3874a0e8c7cd4c218baa1a625ffcc311f992f7e1aa8b8106992f265d782a917c92f0630487150bba1a6210acba3083608541f183e500ae09645dfc5cb170f175434e4b8187c20f8c5bdc0ff06412de60a090f916e73d740b14b5d8f1a1bca5a8c6090f561c525a1c4f920611b9e15a83cc84a31b54080850b09bd085610a825118222df4609917d17fe186c899827504b62f3415c86bb0e7a088c83a864484a308545a88c5904a22e6c01b913304ea096c5ef88030e7a20f446e914284a331645c68b7904a11a2684b880284a300dc107842f0c360f9c4018f7f108620f444788dd07f6450c32386e70d12172210ad17d042a2dcc5c0805716f60f8c1f2825104b2096c30b8b4316fa304c61f918104452d0e1f083e307ca09642eb832101fe094412d915916862e6c6278b75006e224c277909696870f841f183e504b2175c19080ff0c2e094412d915916862e1c5ae84ef006a0fec8bf888a96f745f41f183e5177e2f045bd8bc9006e015c128825b1126096c30d9180970330848be8c3f085e2e0415c8c22987f305c5be8c13177e0b0c1978be4984330845e38c12984345f42178c23178f1aec5474b73982230845cb8c6b18d22f1c01b9159066a31341978b7317e213bc16182291086223c1fd842d187d085610a8c589707026414f4215842a30245c18c5c972723743234b8396862de612d9132968700dc5a1917d0572089441e88dd0d76191c2178c1a96870f8c1f2861722f108568be83e307ca2df45c08b9f173610bc89980570c36096c12c86bb0bae191c46d821508c22e0a10ac3e7042a46145bc86690b921b3c5c383e307ca11dc23d8b931686140c2a0809b09c2114c00e85d504b146161f083e523071a0c052829ea30320f48bfc8dd0d76191a20dcba308360f941f185cb22f3015c12c51779076088a83bc7fb0ebd106e20d8ba29ecb17cc83b889296a345f460d441b883630e220ec0f31ec9106e89c803f07c20f8c1f2840308362d448bc841d22fe45dc12982730c4e09dc12c801b003a11442ee832106a145fe3eb81e70a0e14342a25179880645e462a8459185945f61f183e522f718c40318258a2f3143489d91778f9e077c2dc841b0fba1d54899807d04ea274c618cbd518c21cf462c4b5188361f5c0f390250a12151420e8c5508e61164618917716a130c62388459186110761f183e5089a113c2ea801b04b1106e3f081ef07c60f94249841b083a09628bbc45903ce1f5c2a28c2d22eb19dc79951738fae1f3c3bf87b30de6182c2728406a2e3006c05e516fa12e08a28b6c5411e6545ae02c8426a2d31ec40de83d6a2cf06441eb51658322458e3bf83d6a2b7183c8ad516187c60f9455b837f13d5457e1ea8a12a2bb1b5438a4fc9887a3f228adc50d1e3145661f083e322af042c3708320a2ab19dc34c5153807e100a001c003000a0a3c79e830ca2a32c7c8a7c37f15b545361f083e5229540be1f083e520d53f0e36580f3205e0c2c4348861103623cc7e1811aa05f0dec1be811b205e1bc28a5c099052d3d9608d8f651125452630783fea28f01fc7e451458066046c7b28802a28710bc30d8fcca2831f3c3ee8758a27f08a4378913d91ce))) (q (q (ReplayFast.packedGroup 6 0x3f7a5d5c1bf0b152e9e08084dc85131b2c07983fb111222444468861103a0a225cfc3f51f0d2e5e2cf85a316fb19dc2264b7580b2108a5b7c7eb0f312d9e366876706192d8e10c821705012d86031904296bf0f447ec438b87160dd25adc04f04812d66312842495a30b045684b53858208a25a4c1951ee128ae3c68a2a967f19e434e4ad1832a3d9c1144a7f8cee1142536c5d504a923ee341845290fb17b46348867a0ea0892425c1850a91212647d819511ee206c7b8482d86c6095a3ffcf450ffd1a2e38887b48c8b028c05283bc8b7f1cb487e43ab80b210a2006c0f9061a0eac1144003800616fc111883b1e9a218400640038612000c433884104410bf612082fd10ba212a1adc25d04490a2e7a2883c850f15047d8400d86120c1c2e3800d051d08d65c68253046a3024143835317da00dc2ff8bb11086206c41d8845178a2dac1f384e501e604740cb8c550e2621841f28503188a1b3c186830b073a0f1c5da828b15950a26473830d110e0f1c379428798122e34129828706a22d54144835b16de20b422f8b4f16c50a268a68bc5006e08545ea835904be03cc10a83a7042a0b2c5da4287971a08d42728253050e2d2459f86450d9603cc10a825d05110a1e5c68c09046a094c143833b0a3e0c161f09168850f0a1c5ba846d16cd0a1e19d84e5178a0a1c636846d18850a1e62e83c10bfe00dc10a8287057208a2143c6cb01e60f9c108883b10862104430881b11ce221c379868b0b9218741438304905b2dbc23b8b748f0f21841834235846a30221d5c86110750e9e1d3883b100616fc2dd830b109208fa1d3cf3f10c20eaa144c0330bfa0e9c401423585122e34129823516a9191619d8b5a846b08d432284f516d5191611a8b6b18aa13e4630835b837a0f843d783d6846b453411a8b5f229a2e9c07985ff006e08541ad8ba906762eec3658645074f0f8442188411036239c08e91650de50d6e10a83e306b22b5a182c6cb06160c3437986f106b20d6c83787870e8e23fc43e4235846a2f12143c6cb01e620ec421884110c2206c473830b061a221c08d86f30de20d641ad83a703ee15cc3f3819d0e8e23fc416423585422ae410a83e107ca29fc5368305050e17fc01b83e7042208d411b907695730f841f183e515a22ae41428a76969f1eb45a7429f81f20a7a5a3c5ff006e08a214fc6cf098d0a265f6828916a90a2e10a821107c20f9411c823710661fec331808d053d0a265c6825318122f1401b85ff176220ec4308f4d168e0a24154914d16bd0a261448b5f230a2f345b1846116e90a261ce8b5305160a242e3800d06192d4e1658214969f18248aa4b47806e17fc5d8883b10c23d3410a80f30cba0aa41ce830d0b8e21ae165828a8cbb45345da451d861a21ac41942cf842a0f6416682cf1f350eae11f85c30615094e1298b8d0a3a0cac1d583330f9e1a1c3eb87b516aa453432e8bab0f160af4549465d842a0f94153865c8a3b0cac1998b5b17f645342228bba87570ccc1298b4f16a60eac5ac832b17ea45342228bb887570eac28e8b46969b3cfc1204b4786562d348178445168d147681786e522b20f843e787dd1f4a0cc419583250a3a2d7c5d98ba9175600d45b08f7104fa1d5c5db873d15d12d8636484f9103623dc379877f0d3d147610a83e516c214745e54b619f4a111410a82cb0dca1f3c3ee83e504fa1d5c5f8873d15912d4e609902f175e0cac5f28445842a0f9428e43ab84a608541f283ab0bf617d45be8c13065640bc5f2851d175d0eae12983ab0bee11145a7c21507ca2e7c636832b205e2fec5dd851d85461972222c33317190eae5be8333182d094e12985ff1811094e8ac821507c20f8c1298c09006e14745cb8b53167e03d427783ab16b61b5c194832117b22d2a1d5cc0904a6111428e8b97167e45645a984ef01ea00dc1f083e30d922d844018b4f1086210440d88e70236047437886f303ee0eaa5cbcb9716d52f6600a801d04be200c421881b111e046c1fd81590856020a5d8cb6110052e5e5d884ef09f22e5c5e7c023002a02fa5d8c03716c2200c421881b111e0fec21580c10322047c0ac803901062e8e00d80be8d8f005401180bc8a3b094c5b582151762097c604803704a6111410f91591006210c420881b111e239c5aa851d0d8e13bc62246c7842a00dc12f8803108620fc42e888f10361b1c1fd491581de3042363c21504be00dc1f083e3122a0c8436380ef1f2d245606f82150bba1b5c48a8c43177612b416582a105f91b1e01c83e107c60c84362c0230185147627c83fb085614721d5c37f07560f1c567451d89f2456428e86c50de21cc45e78bd902b22e8c626451d89f21b941bc83e107c60c845ef80ef0d8e147408d4bd9979e01e432f4bcf807213e4372837922b208741f083e3120e019c1aa86c70a3a046c07780f5064230dc2f184570056026c614451d89f2057428e46c789f245641f083e31ee2047461b80ef08da11ac1908c4f189217742e787b10d4114761e083e103220eac8b186f487571b948ac830307c20f8c1bf8acf15ae05e428e854b033a20a443d83ab22361b1c3794bb19812094c2228b6116d62f548ac8329006e31846228b4f969e200a5c1c6010cad2d8612e8214969f1b2427880f51076210c42088a91036239c2628f7102361bc437981f70fce3d7a47dc4f10d92) (ReplayFast.packedGroup 6 0x1566250902c856715647f8424b856630ca0a8c15104950e2e0a4838a98c70f1c88d4b37840a2cda629c1f920e124063fa85b48427084c48048ef841e23ba5e1c03d178531462cf8f34989737fc1658dc0989307640f280ec9887186c30e8db8988310c46bb4c3d92760b944a34c33811e19a41464c2b8a82114a614c09900a6015c7558c25a0ca0a5a407c5f1006e203a60fc72d2191306631086230fc53056302913a97ff15f45ff435d8e320d72607c099012a3d4a601c5ad219612225ffc4cb17f923563f8868f11aa43725fec1850a892fe610285b297eb17642e8865697df01842114535803a053c29a4beb8cf611525f4c27f01112f9e314842497cb1f843ec85a102a614cc5f0c05d03e512be25584af095a2752125c24b06e92f7e17a8a8297b710bc2198d7497a718741204bc384fa3eba5dcc5a301a207ca5d3c1e3174d2ede2a985aa975f159468e4afd95fa129458b4bad8d0602942bf845297571ab42f44ba78406070479c80b7028d2e9606384a90d4e12225d0c09905392e563e587d30f65242e103890b223a2e262cf90ba970b1dcc18783d10776078c1b74b7f8e1a1d6a5bbc17b16d12dc60fc819a96d307e40ce46ef8d960c2a321c7ef03fa424c88a40b5816a190c5ab8c2118ae119c6178b9708fa317a321c0b522b6315c61a81e1985e116461d40b5974a167c2d186330dde303432180b503c22d5c62f846116733e8c6174643981a17c45d286ef167200d41fd8891108a190c5b48bb706662dc407a8b89112609ac1948bd296e32ce42f88ffa96d32e943218c0d16721bbc2f88ffb01de2da407a80f317852da62d0859f0daa138a321cc0d16722e9437785f1006a0fec44588dd16d21054321864707022f5c19f826917212da63608c3a96cb00cc7b3880290fb0b1443e482b8fde20aa5a2c27101092d0613d80869677083c4778fb912012ce659c8b3b181a13e46314b3b967613945d74b3b967213bc6064b39967213943058bb9185e30ec22d8c5e9673139401f901d17723c646178b5708d2317a59ac1b720a12aae1ea80c093a717cc13481e920ea200a4aacf5304b1213e01a83fb11122184079830b22163fea419d13d1005203e13588028fab09d47f046f58bba173c3504689806e1a222a7c21305460b2c48041e196da078405a859f0a9e2d148ba8f4117fe2e145bf845f172919c604c829a8c2f16842d18b748a9f153c5b68f411819153e2a78c5b0be62db430b80b50b3e00dc5ab880322ea210c44783fb17fe19c42738c568ce3312c22f8c2a8c2f142c5d3454f84d2316a288c60b1ec107a62f9826918a507865b6854f0086078410f8c5b0f9a16740f487db0b3e31b40dc8511172e2fec1a18c2906620cf42c5858f018630643ab8b5f09ca1dfc00d809909863fe45d08beb175a2fa436486f507da084c33888f30b92185c30d875317cd14460f0854f03721f543e6859d0b3e162c2c785111ebd1bbe2178c0c8a9f02d45ab41e18faa1f340f086ef17ca153a3c4c61d05960d6411f454f8dde07842a783490f1231bc633878f17f91e2640787890f1a2fe2407cc650f160d0c5f7454f8dde07843e68c5b0fb60d2419e87570a9e1aec6378be10e7a2c8a2a7c80f0b3a167c59a854f1671203e6328c6717b61aec39e8b3a8ddf078405a8b4116e22ddc2d1859f1f4611945b241e196da0d241a187d50f9a1edc34f41bb81f21b3c28e40b583762e5c5b680b51722317c0dd81e108f6303220ac61d0c362e920f8c7890ddd078620a8c63082a2ee40548c5b101e1f6c20a87cd0eaa1f5428787b318b607c42ce81e10b4603b44e98c3d0f121aec59d480f867a130a20ac513177102d60dd8b97037602d45bb847516d102d662d80b5082a2ee44078c6508f23052407c47b08fa303a20acf8510760adc017820f0b42167c2d18bf5089e1134046801b0cc617543a9880f0d762a9c5558a9f12aa11f46258415183d203e42285f3041e31946288c2508f20fb430d8c151066144c3648c6e816b316c05a850f0b3e168c227844d003617543a980a903e216740f085a301da10fc5928c4108f6300a05acf85107e2394421880f056e00bc2f9859d0b3e168c227858b0b12113404681910efe198c05a80e3109e31020ddcc4916da3e246358f97186606ec3ea87cd17be1ed45d58c42837716742cf81ba9f2f11a46174c6b8a1e31aa7c4cbfb18d53e1601785f3056e3e127c3c6131fd92fe61a18bf897432e845fec34317f93dc64308308837706ec2c54f5f86861ed260cc5f30be217bc5bf834918313d1633c829c98db14145d34c6b981a118c6174c218b3a167c2868c211755130e631873d17ad105626184150ff52e962d085a3174a3fd460e4c69807605c413a8c4f80ae021a623c04920392ebe5d78c46989b17cc01782289893315c2338c2e9887118c60a4c378f5a433261ac59f0b463e8a614c59d0b3e1eac2c74baba2b616740f081e90b3e3d045d54c218f5e162260bd0090e8d304e2e6829c980316842d18c009823172c6104c0180b210e42114bff8f5616742cf85110b112fee305902497eb16842cf85a3089e11340118bf18bba138a5f2c3430f712f7e2ce859f0b112f66052868308a92f2e3d7858c97770f543da4bb98b3e168c227844d002617342034bb78b42167c5cf4bb38e9240242d34ba78b42167c5d34baf8daa)) (q (ReplayFast.packedGroup 6 0x31ac7278dc106b23872332ce4f03af0e0451b40f18b3604fc38c83dd0e8e244c48188fd104a229c0eb886d106e058c5d280f106ba1994366861f075214727afc1eb028e3d0e04c82da9dc307740d9808b81160b6a73fd0390b5d38a651b82ed14d5384e3c286bb190a08b4520826d006137ee1b98daf8272059a3c2c22f0f0a181c19b86111e2e3d0c2f5822d1cbe0d0c1958d271c4a00d427c8fc3146d1e163c28c850c22181c3ec87cb0eae369c5594dad81a21ada6d4c5810f651e1630386110f961f646428757045a1e126d3c03119871cf47894c85866e08ba488c1f712212fde53582ef13491afe0de80c08d17110c77046458f961f643aa422f8ba217341178bf70c8a1a2c15e82a719863e246b18d4b1a6e180c04c829b05ae369c64282bd054e34dc2e68f8901320a6c16a8d2b04c61afa6d3c2bd0d7a357a661c2a7057a0afc2e686071c52330c6f2809905360b546d682631b4e08b452c4da7857a1af4743468b97ee1a2c5474c17982e16ba55ac24506e91a2e3e587d30d1e1a2c549438b848a0e2a322c6450c22180c6c646458fa61f2c3da8645156a369a6bfc7190e8d35be6bf8d6f08ca35a26bfc46108ee35fa65dc0f50ff52ad615e8cbb156a1e2c6c84cbb857a32ea6d3c6451ac1366e21d8b5980b22d626ccc2f114b1359e34882f314b935664d282f7146d19163e987cb0f6a181c30985cd1ab20afc15e82a7198639b46f28ba1064a19142308e7e9abb060c1dd4d59951e32ee3478a9297ef08bc5fb8d8e990b00e43f087df06aa0d3407f8f2f005601540d14bf78c0e3c3a5e3c7ed0e322e76361874711fe23aa5ccc0cf05b52226467836591da1b0a117c5cd0c660d9411786bb178e0af415388890c223e246a58d37013209b414d82d505021afa444c22f06ca2f1c15382bd0d7618cc2e687d30f961f643da875711123e246b38d4b1a6e026439e826d0536299416a8280911308b435d888904da2962444c2a7057a1aec6e98f671b36099479a422f86ca18cc2e68b99045e18446b28f891aae0a8c1368d4301320a6c16a828114b21b046c3422f97321f2c1b286330fb21d5c1178d651aae365c151826d0e7a350c52d8b1f05020b545f5422f845a2fdc151822f14b209b45ce8f671bb908be3e587d30f6a17443f087df05ea0ba417988891f02267c5228183165a080c06783bb052207cc081822f00aa00aa5fbc6330fb21f2c3ab8e971c561cf4136822d14b52fce58f8beb85d22b225ccc3651b1e08b431987d90f9618443ab8b98973b09941368da497332a3c3c2ca370c7a2a421b2c5cd0f0a2f1c15e82a706ca3e2469b809905361ad446f8b939aba116c6af4365845a0d92446c46d08ea3212416c099017d1e163c283648f8b006c0414785845a363a39cc3bd165a062c06143658e720d9435d86bf04ca2a3c15e82a71a563d9c69b46bf8fa61f2c4468a410f6a0af43078d5908da357a1b2c7390b9a1f4c3e58d650f0a1afc3608f9b1f120a8c1b28d430f6a0264307829b1ae61ad422b88df1b011e166b282651a663d9c6a182a310591afe39c8d8686cb1ce47c485cd1aca0a8c6a18ba106ca1f4c7c0818306520eea1b2c7391aca0a8c6a185cd1f12026414d82d717422e745cc83790c6617443e987df0d4a18546cb8045018602fc0c1820314b20eec85186bf06060d943518a5d1492294c3c2871b0f8a42fa48bc039017d1ce63e987cb0c2618443da8beb0d821ce444682651b5217342e5846d08ea116c6d38cbb1b323992446cf3514811ce65f586c10fa61f2c30887b50c26173439c888d04ca2a3c15d82a3064a3e5c5f982a30b9a172c7b389171bde412c22b86b5082e37ea446c88d14811ce6360833d0c22184c2f58e6f1d2e342c219803509f21ce41fd8daf111618741328b9297d72fdc35d8beb1b530af45474beb97ee1aec3e987cb0c221ed47098f3504ca2fac6d44f358d2a299a709c6bb148209946d486131cce118423d85cd0b9632f473c8d99a0961ad420b4bf78fa61f2c30887b50b9a3f3474482bb054622341798265064a3e5c5f58bf399322e846cc4beb9ece3782446c8890fa63e040c18bea911329741e28a4a8e73184c737833d1a1600d42f586111d2e13e41fd888d11ce22244308bf717e61a941198f5f1e6a384c36580f30e713f3654787cb0c2228dc31e86330fb23eee3aa8a909f5f05048334f9180b21092427c86106191ce67c8830d06161bcc39c8719109e1d9c3e24f9b9aca2904132882d1a653e5e3e983bb03062c841e48a249ebf17341928f5e9f133e2415e82bb191d3e2664182bf1ac93d9e2e685cb1ecd3e0652e83c914192fae19283ba905b17342e58057209620b416a8f5f1a92350c1ce8a7c8c8b1f4c32283b907760a6c0c786b517d53d9e16a825500360a6a7afc7d307720eec16a80a105353ce616a82989e6b173c2e58363105a00741904de19bc20af41518e009bc33a241538de087db3eb47c041bb87da06ea006c6cf00193aae10e9090918b17bc462478984ca1e2243ec02f10f907c62fa81f095a300bc56848498bea21222a8c5511f751f0625187c0883b00cc20e48a5894e22926bad1092209329e3f490fe98df1fac8634c6d83f6420a635d133194d24761f2891c976f07e45db4b778aa62dda633c02f1f9931960198802969300b45a44c33819241e20bec17d20bd) (ReplayFast.packedGroup 6 0x35c11685cd0b960a043c290fd22860a0435a82d5084a35046438da788622bd26a6c22f0cca035c303822d007217443f087df13623534329827914c226847708f5f230d353e17a89bc9a9b26c489d82809a8b0bd44e34b59854e34d2566c1871e5d267604d848e909b00e4882460781ae1994117884d0f96432435a8acd0c0e323c7b39107133a098c8c08d4514b12b365668d75220e09b43c28a58959b366486480cf0f961f643088757065600c45668371120e081c0764acd8fb21f2c3ab8cfd0fa61f7c635905320be1a4c6d38f0e909b035c332822f0ba217343f087df00723664864884d01d203ac3028607159a2d645cc89a120e22e8404c81f30636051c043864f120d2d66303860521921ad46cc85cd0f963d9c02b90fd1a6635146a6807b22d22d6479a4d4d810e417c3278cfc9a8b36641798a4f094a30a680d8a56959b355c6a8846d1a992136117866501ae2b346cc90c901d203ac3c2884d18522964698c26d04c634c2614c7851b3217347b390fd1a8230a43078d33086645a403d905f0e1633f2614cd410f961f643ab861519fa3d6439e8d44909b0b2401c85d10bd6172c3f087df1aae35541538d351ece026461489a11a5200ac0f982650c3a05143518087109a10ac6a78647009e236c79f8bd2a3131f4c3ef87cb0fb231ac02b9112959b366407580e92192184c01c85d10b961f843ef8acd17322684838809903e6051c3518087109a10fa566d0c90d6a1f643e5832b0c2600e43e987df18d6015c8298f77010e3fd421f49d9959a0b9c4ec511b99720afc7305107a20e355a5f1ce51054e375a4d8cbe305ea0ba44d84f279e4e394435d8e4ea1ff293c2528a56a19f297c24c8a62a0df2c64512882b162d417e52c838113f93e5e02f82569e6b10b46434dad974202641e780c299fb296c1798b1e991f43fc64740d7845e0cdc3328f2b0cca035c13f90c91b321814301822f066e17442e685eb01d600e469d842b00f6193c1cc833906460d5c67e8dad13422e6418d8ba09b5b17347b390fd08da34ca69dc27f2316197a69ccdad01d9035e332822f066e035c7954c4189562c62533c04f17a5035e117833714ce1e140758f9700fa09d433285cd2286172c06b8af51b0631046c64d339a7235ca643cd3b054e35ea4dccaf505ea26e24d1c097134531f604d80be94cf08bc33283371e56199411783370f0a2f8c35a8f9714ce01dc13a87cb1dc216e44ea80bf01324342533c2750b96299a530c7c50072268c5304a67866e1e145f18af50d6a299c6ba918108623e4463e4a6793421ad419b87e10fbe1f2c01c8ee114c205b40f985b905ae2c948684a618f8a1f843ef8039118e433a4efc9df14ce3cd45318a610aa307f42a84c7d990e0afc6bd499d9a660afc63e42e585ca0bd417482f3133936666cc902105ea267a7cbd189045e0cdc33290c920be3cac039807b019e17443f087df01d63e5c1cc906f03e60d9c79b80991731417e86480cf0d6a0cdc8c680eb0072446c82f518da2d24324067878501da46041059160a317033c3e987df0f9603ac01c905f18d6015c1c78086a31308bc33283370f0a36628c3c1f301a602fa8c0cd87057e322269cc2a71a7145fe57a917985d22af28b8cb1f15b62c6438c87ef182d432686482e905e629128b4caf505e629328b2cb191b2712645804d81831e0efa6b7cd6f1b0235cc22f8d929a8335046ca50c9a19229628b1c06304a94586580849f163128ce02f8a32a28719c4884513b85aa442288dcf672213363c1538d3e991f350c1528c8e9a830a9c6a04d45854e3512882c0bf1e87034c7a150ff857e0a9c63f50fd9b0e434415f82d50ce232224ead0dd13a3274424c89d4a1bb2c042538b18a1a3361c1538d3c9f3736a424b89d09b53128c5804a478fa61f2c6d449b396322c0458f81ff018e129c3f78489219616ba4d0c1e51f360b6a172ca4713420b944d94a4785ce0bc4523431b863607ac868431b8fc21f7c3ec81f306360dda2abcb09162e155c5904be397c62712864c2e5158d36666cc90211341431e34980b30886338a426c6b50fc21f7c2148fad00362132849c17b20313c1e2608f069a33424c68c50bb9dd61aec77640d78d6a035a849c6c10d7a349a68ccd190d76345a848c7cb0fb21d72332c665151d420e009801b010d41e66c682651a5d41de02b805506ed3e360089170934706a405d499b93360bb417b89a297cb04fc8334851a25e23f2426c06120ca3e3416d40d797ce108400d80d717ca41941d882da87d321441204007909a001c1f4505f8fc21f7c5cc9071010e05b40f980a120bd41c63f087df00363ecc82fd05f173128ce1b382569337266c1778a32a0df025c0d480c2a0bf0ec4832504397be269a3e2c0130f8940c638b8ff0a05b102c8428a88a0132fdc7fec07913c13fc620590050a4e22d444b4fed97be278c03c89a69eb33d6439e8d969fbf1f2c3ec8fcd8e1619443ab4c85950a2a0c2058a88947328ec6428a3886f70dec51b4fc395222f1c53946658cca3f0a6a4d01b151933f66b98d9719fa352401a84f90d9603cc1858ffd07f53f0e6c786bd1b051e163c28d8c9f370ec405090649f2f0cec3224e1387620a72642c40b14791e1635d8d8e8ccb2a3c64287851c2608bc30386110d7a08b419587d90f961d5c54887d30fbe19944f0905314e6)))) (q (q (q (ReplayFast.packedGroup 6 0x1ad47c8808b20862a14164825b0bd606cc5318c6710763cfc6e082131d89298e35d8bf70d6a022c67441b38d762fdc35a808b0592096c16a81b2912b325c1098cd883472fdc35a808b2086096c2f586a5034618cc328827915221fb436188eb113210d444a8a619e7e45da44acbf70d6a022c8218a850592084c6e146379932084c66d41a38b962fdc35a8f910116410c54282c904b6068c1fb860f112a09d46758ef71b863b1c7c28637081e297e5a6883a91ab0074041489597ee1ad404590430f961a943ec875715221fb431d86c3086e221644288f08347172c5fb86b51f22022c0d190428427103c20682408347068c77b842f1d8d06ce6748dff18ce3ee4125408b89022a5425489a6809b035c3e5804d056a0ae415089b10d6a022c01c80c1017e02646f386bf036638042db89d4811701344d886b501ae0a8415c82f5137600e405f849b01323802026c169009a2a3c5fb807f0072194c05f8f4304ea022c79341a39d5e1b0475e408b97ee091453989e106fe3f7c548404d8ba2035c0b4804d14be087c4d882b505720a8404581a300d6084c35a89b91f362252045c6b50fbe1f2c13a808b164a40a446a4a5f809a26c435a89b901ae0a8415c82b502d2087c2e882f51376128404581a300d6084c44ac0390fc21f7c7448e0101320b5c4638894811717443f087df011601ac0b9816d042607cc16b8e0081172984744404d951e05a406b821f17ee410c35a804d034601ac5f3808a842700e404b900d21c9022e5fb86b5090200e4054821f0f96084c140865115221fb404589a5150a031c4ef85b91519277e0ff85af1e76039a476cd9f1c760b6630f8b5a81170774100808a842709e45fb82d905aa01ac35a8481059200e412d85d10bd61f847ef8223152220ec31d8f4d1d8a37fc542840b04262a2487282011f1d068e01c87e10fbe298404187c500a6091c02a82810346180c1aa48d58072020c3e2805300aa439483282052145013613f904317ee1ad4240804d072e12ee548823d8c763baa026c27504fe410c5fb86b509020b2401c825b0bd61f843ef80830f8a0134029805503463464019822510763cfc25d8357071a08f4548863b1b8112ee1c984ba912f076c2dc44bb9522278431d87ed06f229cc38c87471206209463689a4890312ec25089a88427084c046809b051a19a476b43d390b620f4112416982d2035c10f8f2b151e05a433280d70d4a38a435a80cf146e099c13483d300f612044f0464f9e1e33c423d8eb489032a1424d85cd01da07d4101820b14262a342b487f10b5a41fc4678a8711da0ff43618cdd121a1a3c226857b15250f4e71486b5146e2a1406b826904ce19940b486a5150612044f0806517ce072c6428a89093610d444b83d3114222d43df855903aa149a240ce290d6a033c5418a850d4a12040764485a07e2a4a240c49b03ea080c1058a13151a15a43f890670b5a075446688c91132228421b8fa1090d0f4e24d88971132228447584850d8611a42308cd90c0a331a18dc3f91d6d072e3ec908482d319946438168833b05ec85b90da82d305a486486b501ae0a8415c82b50cca072c1e9819d0902099c134825d1632289418d809922ca380218dc0eb0072033c35a80a90ba21f843ef88d51342419418d8dd11b4a07cc69d816d0c9e0e6246ac5d10fc21f4c3ef87cb1ece31ac02b91891c023cdc1c4802b163e2e244158afc8903035c0b490c903960f4c52c819d8d6a0ae415a80a9043e17343e986a505e643fc52b8a0d0fe207e420b85690b5a232c467876f113e23b45bb819d09021b0c52a817707ee18cc2a386150dca1ebc46a8a5c87a70a8415c82b51bce093604c80390185072e33281692192033c35a80d705420ae415a85d10b9a172c3f087d30fbe080c05b80b9049a105c1e98a71039606a40de81b703e6151c5d38f970aa2277c133825d1b49277e52f8a630932277a2a8c2f314ae293c4ee8a5d14aa12942a843d38172080c06785d10b9e17343e987df1bce2e8485181830776040c02a8f8a82d3199464380d7146e1994547825d04d2099c0548e29151a1ad43f88a85094a2ecc1e0816916d2072e06785d10b961f843ef8203016e02e40d483d303e609340e541699c521ad454284a50fe217443528168976738a435a8a85094a1fc412e826904ce17443528bb302d32a4c0b48c7b14252da650981f90ad216b4465876f16d205e41e88a7c976738a435a8a85094a1fc43e987cb0f6a1ee437287030a962ecc5484a718b9629c263dcc53119e23b463d41699c521ad454284a50fe2033c35287d9040602dc05c824d14e61a3c2b386c311d623c443788d1114e44642d68a89039e1a8c0b441cb9f2e41920cfc19f03960682538c0cf040602dc0d483cf14e2419269cc7651071321e105912498f71a3c361424d8fc21f7c79b90a303e641940bf824d005505a6643848882cb05a40e6816498f331e435d8c7a994f05e480c4c87881214ca538c7d30fbe1f2c3ec8a331edd266e2b58c531f6a329a172c2e5133629044d682eb14e119966cc8d59151d181e8b180630d6a2f9a06bc6070cca035c1168f2a988317342e58fbd1a7108be620917e81af181c06b8665045e17341168d4d00ce03a40758c870c0609e48a18f358ba217343f087df17323b865d08e5b1a830ebc1a84c879a9a181c033807d0cca) (ReplayFast.packedGroup 6 0xa8415c825b0ba217343f087df01d627ac04c8ba11cb63cbc0c3810503e6040c35189f10572280c5028a0708163b3c7638e171a223b2420e843309e23a7c3078ed0940727cc4fb84a108163b1a4f5ce0d1bea3804360843114050a2e2e9800102d201f412080d7009a0adc15c827f0515244e4fe875f85d227aa109c5d302d2000403e82410ba6035c0b48001009a0ae415b821319e609d45cc8071019e174c2e885cd0fc21f4c3ef80eb01322e84797818703e6040c1dd85cd1b59084e2e980010426035c02682b705420ae410f81690b96090435a8f9105160a0416a8e0d1bea369c700428b8b961ad47c882c904b617ac302827914c2087c13c8b990c06019c06785d30ba217343f087df01d63d0c5d08e5b1e5e061c0f9810306a109062e980d7009a0adc15082b919e617343388e088427174c0b48a71072629c402682e90ba6035c15b82b9056a05a412d80010ba217ac2e5827f16d2019c12086b5019e2e647c8875f01d6244c14580330d82200c6e882131d9d1d7e64c8cc519b60ce416c8c791e7e00cc3af428b8ba217ac07589131b863b1c019828a848301342e980d7056e0a8415c85cd133a09025b4c5d304ea05a25a6cb1b178e2b6257ec4a115fd090612086711c192bbe569863b15b92b56589863b15dd2a560fe86a5112a216a538c5d302d21f2c3ec8fcd009a0ba42e980d7056e0a8415c82b5043e00040b48a71152a0a0456a82d51c1a1b047004ad58f960ba480d8ac4952b18cc301860504f22a5457e8b99019e1ad4033821f169a2b545b4837f15ee12845814b698ba217343f087df196e38ac0758ee095ab2b4c2508ad4969b019c12d821f0bd61a945a68b1b0416033c0768f351d112d363f686c311d6226447f8b4d16b71c641bf8746969b2b4c21a8437006e200c41d8f3f05b2370a57ec5cd0b961adc5628ac9156e0344105837f01da19c46ee4a9580e2019c12d85d30ba217ac2e587d906ea103479b8427152a3d0c530cc9919b629841454a95990e2b12538c2a10572087c35281fd112a216c3198281133a0b54700499d85d245fc31d8ac8912b12dc25291790d6a2baa42dc7f1111216ba026c5d3000205a403e804c8e8315b43cc4637983e106435b4615a0ce04fc539404d809a2a3a208c10703e5013654185d302d2104413a827f06f2000403c806704b6035c026838d13c229cc09f808b151a082c31b86150d821d0231bc0df0ba217ac2e582c90d6a033c5cc82f91f222a1442c885b1e7e20f41128033005e244c44a86bb0c6d244e3f087df1cb634623a0c5d30002082c2e68a6b0c2a1aec6208dc30ce20b2c700408b8fe212dc833404d8822174c0b4827504fe0de4000807901be096c06b85eb13c22a4431d804d151a185416486b505f22a1442d84a1107a089401b8033086e022c0b246158ba6000410585cd14d631043388c4b0d7a37441658e0c809b12dc886804c8823174c0b487cb0fb23f3454180310ba605a406b821f08221f2c0008079203627845468a9103fa0dfc3f884b70c7629cc2d788cd113223fc21b843507ee102430a86e50e8223b660f8a8888231044541489d894a4432413cf21196e32b42308cae8823174c00080d702d201e40388411041609e42e68827113a1af42508c411b4a2a1435a8a6b0ce20b2c6ee489d8ba605a413c800101be096c2e5889d05921ad417c8f9110b23cfc476489d8ba6000410585cd14d631046cf86710596375a413c5d300022a440b4807913c2082c038806701be096c06b85d10b9a17ac2e587d906fe29cc1118375107e444c0f5815510ba109c17c82c90d6e2674620441184f218cc12d87d9041e174c2e885eb129227845468a9103fa1fc425b910d0b5e29cc46683751042226409c81551e6e058421a8a89011a00cc63284110c8632ec41d41b38ed620da045c827113901361c28a72800305a406b821f009a06cc32989131e5a0004538828080030ae415b825b0116087c3298d7519d610ac2f582751932187432388db1e7e000416489b080031874215800113a529c616a89b0922705a406b804d1225299e24e8a9e94c73dfc4704a61806e00bc66941b381ae05a402681b30d6a26c4489c08b151d228e41281668367035c026821f1e5606ca145c2d90516200a206c15506e906ce06b8169009a022c0d989ad15322a7c25185cd0b961adc164825b0bd609e47c888a314c6096c66a840d1925228e6e18ec7081b298416c41b381ae05a402688a3011626b454c8a9f094617342e586b70592096c10f85eb0fb23e44489828106f23394633883b1e9a3cfc0d9840d02da14cc553840b1d8510364d68a990946310c35289e5081a299c6df440d8946031c6dc840d0911244e2e58f911532173435b82c904b617ac13a891314c7319c41f885d05f5244e3e587d919aa33a4658842f1996183c3ab8ced0e7a2aca451c08b135a2a6454f84a31dd9103611f88a3104231b2120ccf70d8233aa109c28b05b106ce2e685cb0d6e3e441648ec5049637fc16a82d91b81068e3f68912811744045fb86b5150a022c329849b2175022e5fb86b5150a0b2412d85eb0b96410c0458f91034606cc30282790482319c41d8f3f081a084c7bd8db0881b2fdc35a808b08f63a62120cbf70d6a022c8218a850592298c207840d192629841204a6397ee1ad40458cd48367068c35d85cb17ee)) (q (ReplayFast.packedGroup 6 0x13625b804c800f001c16c40d7827e1fb488690fb0d8220944818d7e815b12dc4fc4091827e022a000c0d701221994056800100f627f2000c5cb012205a435a8f91015a035c000860d0c02296457a89fd1602072c588840b1aee09a476540ad8122199405681690d6a033c06b80010f962a3c80d86010c121f2c3ec87551632056467e905f0fde03dc588814122ca419a07bc7ef03fa25e44ba807300d205642e985d10bd61f8401883991eda12fc1208a2520fe2c2485684cf162e00ac5db817b0aa6023446688c9104223fc45f816702ca14f409d813d02261f0c3b487650ff61d0c47986f2815b172c04881690d6a3e4433280d70002180430487cb0fb22a3c580875515ea29640ac87cb19fa190482f901b15ea2c640fe849f153a45c460f8b108123035c048807f13fa000430086090f961f643aa80d715de024403e8b1f0002183430080f70d9a289403e89c5015a26c435a8b010c021834468840f18ca2b6a207c1fb018e04fc0b388231022127407340f7938a26c435a8b1f11a21a943ec8b1921ba1fbc83389b30272050420485331621024600086010c121f2c3ec875515de024406b800101ee1f2c81489fc83ab41a424440f78b9603dc35a8f910c16183430081d513722c7c78e8857056e3c7458c8b01138a1fbc06389de83ab01e44fe40f7936201e448940ab856a0aec645409181ae2bd457780010c1a180430485cb0f961f640ea89b10d6a3e440488755163d02464d886b5160227140fd8da90592096c35288d1153a2c4460f89c5018e166c0fd897912ea056456d8a0707ba04fc636881f104621b4450880510220d74243848901ee0244073840f05b202ac3ff41d5990e0752468c37906fe0a041228ada90af310c6c241d58002180430487cb0fb21d5406b8b1915ea000458f81d50d6a2c0424f910d11a22b6a0eac0d716322bd4577800112322c7c0ea88569233035c5638b1f0fde07f457a8aef0002182c30686010c120de41bf828115b62d345888141095616bc32188cd097e20840b0810f0a362c242778918969b17347bb830f1e722b9c1428dfd1bd610cc703485795b612ac88641d5963e18343008ac70d4a12ac1c281d485a3080c5dc41d5850208cc3f781fd21e216bc0ea88c910ae0b441508d5095df035c5474a9d8282280c52dc66702cd10d62c0851e81af035c33281690d6a000430086090f961f6421a8a9d20361d541798a5b00f62774527860b0c02182434386a514ae43fc0fe89f913d62324450843f0d4a10242448eef03aa1cf48784241840609040764a9d85e6293c30086090d0e172c3e586a50fb229347c88a9d13ba072c5298bb3110b12843f6863b0d8622148024a9d8f961f645d982f30d0e1f2c352863b11d630a221ac6010c121f2c3ec8a85086a01ec4f08fbb11db28dc31e86870f961a946a488eb894a27e221ac6010c121a1c3e587d90eaa2a1454184a1146e18fc2e58f910d4a2a443f686c311d6226447689e10396321421a48ed8c7e12843f686c311d622e41c08a0311da3f0a4fcc1fd10b51b3681f869e81af27e436682f514c21ad44dd80d700021a7c24d860d207e360c06082b719c91b364fc8a610d6a2a1400080d7153a1a7a31ac719027e0f743f6859b129225147e181670c6a207c43688a1100a20dc1ae8487075203dc33686cd0a392a764d284a9134a40fc54ac0c1142602bc6724a6193622fda4fccc8701ad18563f68b9c8a73053c27040d78002183430086090f961f6430a80d70a721d546a2453985ea270c4d886b5137612943528539132a01fc11e89b88a7312944d882f503fa44344f589b511920914450828106f243c40ea8141091231e44df40d78c2a0ba403e80d7112a2bcc56284a10d6a2bfa06bc61505d2000430086090f961f6406b8ac50eaa01f403c89fb15e61a1c3528b1b0c76234456c837f1699035e30a800114c21fc4038807900ce01f434385cb0d4a035c35a80cf1f2214e44fc89f113fe18ec36188eb11fe1d1c38c88d113d927e603e87f10d0e2a54833813f15de2346306860118c914e634380d70d6a1fc42ca860d0c02174c2e887e10fa61a941bc828105aa091454e89ed13e227cc4ff83dd0e3218ec02686c3039e07340fa81f911e223a47f889db11a2229c41b89f71f1e267424385390302152c220854713f12a763438a95153a2bdc8868ad2953b182c3068c4305421d7e6f9842f1bd1035e06b875e8c2b000430686010c121a1c54e8c670c2931e62048c1e98cf01fc4f087cb0fb22a347dd89a5097a2fdc8868a7318cb09141c282808c2b2fdc35a8b2520861f2c35287d9151a18544d281ff009a2a441cb8756953b01f400086870c12180403c861494df312c5378a970d6a128454e4c4b896e2a0a621cbdb1ad518563e586a50fb22a3454189e10fe212dc0fe885b0c762a443ab838d06f21852501c141140531061878b5e97671d5467e4ba786060d725b4c3f91d3929c60fc83c32075298630086090c89281e4e28adb13fa04fc8858a0583f64362501c40b0e2e149a4f5c7f10b5d26763f885a6883b04541e18ca6851715dc2a342418ba6174484641a38c76068a109c9b117ee2a3a0b4d0c91c522a3a06bc2e9133a2a54562404d8c76216a000c0010ba6035c880804c80030a2c2e585d3000205a403e82410d6a3e44067807100f2019c10980d7009a) (ReplayFast.packedGroup 6 0x2bc08a8c7685f309140aa8f6d0dc20dda073c0e71519050e19f87b481cf039c0e681431ff9075e12282f882871f6400086b50d661abc0a182c9085629bc0738c29086e07f44f588cd117207341c684bb03ae17a482b83f507e225421c6c0cf0fb20e346148fc709771f2c3ec8393126d0e360138943048a0e34832830f06e112e63e987d9099a1c04371443781ce07347fe800115221ad454286b3028610ac1648a6f039a1abc3ec81fd05e2233445c8a03151207fc495893483ff09140aa8f9106ee23b42df40e780021acc3578a3f0d6a2a143f882c9028610ac53781cd0d4a1f644d281ff018e12e446688c9119e22644508811174a12ec54e89e101ce290c31989f908f610da25dc14300021acc21582c914de195c25d453b89a21b8a0a1c1431519149e31c868d0c291496020813685af1b943714143839a000416b81430a4a01e435786b313c618fc32a8a428a4b410c4f083970e8d050e16b854d0a76050c0e682c90e910d864f588cb11ea1fc4347856710b61cf43cc42f986260dc20a1c7d900021acc35781cd0a76229406f87f10b2a096c16489e115220be4544838b10b21c5c5398f3f10c21a740a1899d0b4e22ac38d414382860f743e986a50fb2233446488b910de20dc2928527097e0b641b0830301f21b8c5b388ab8dfe2a4a452cc29147914ee0e686b50fb22a4454289e1071629cc38c83dd094a1fc42ca87d30d4a269454481ff018e22940a189eb0882233446488b9106e201429281770a7612fc2a48a8a8e9301f4537454d85ae15340e6807d1fd915363f886af0d661ad400086a50fb22a144f08a3f094a1d2484288ab150e102426a89a5151607fc063854d1805290e3e587d907261bec3ab4a3f928e28f251cc4cd02a714c4296815308490b5e0e682d7129a2a0a4a7c3f507e214b24a6c3930e8d24ae20d8a9085af1ad416b892a926b035c539492b95222a1444e8a7285af073412280010fb224ac857837104360b5c496c313061e3f1c013906492570e140e648ed843a0fd437085e88e8f1f2c3ec86550eb9190608a90928c7f24ac49685e883af25344a785e8839b1acc35a80010f961f643328c2911da10ac32d81d7039a255c54f8fc70e8e1084553840b0c7e2acc3aa86f907fe2a8c1fc8e9a8c7f23b435a81cd153e10ac0eb80010e8e2a9c20586b30842196c32041cd8cca075c10380010d6623b4215865b0d5e1ad43e581cd0e8e108449a8c850c7e1a74767868f152616d451f8a86926b1acc476842b0d6a075c3a384210002196c51c8934947f0ffc5b447478d661ad43ec85599f2242120e6ca3f03ae000435988ed0856196c35a87d9146e18fc54281cd15222a7452184211d95073635a8a37150a2a34476863f059210ac53780010d66196c0e68421151232140e782671af20df601e80c4863b0c4c1b941cf8e2e1fc460b8747039e240c4538558839b23b451b8a8d0fe218fc164842b14de28fc33281d7040e033c3f087df029621e418e8a7306fa1c646bf8c1711fa07340fc886d14260d7c85181810466419218ec1d7029623b42158665063a307a521c7cb0fb2052c3aa86d50a6128fe3328c290d5e1acc0008a3d929617a251dc039010d24d635780011d961aec34e8ecc863b1abc35986b50fb2181c2128b9906ee006c18e829c91db19940eb807b15051c6e2a58567172a2a4a31ec71b02861f4c3ec88b910de2eca1bdc31320a5075e3328c87151e1ad44f081d714e60dec5468a850fe212945f241d793c223b43328c290d6a000449a894b151a2a147e381fd0fe212945a68a8913d6233447f81d718ce2a420ebc1d70c7a2dda49ac9e111da1ad40008a3f147624d42528b4d147a2edc6338a42976f075c5db48ed91da2a3a63cc1fd022a40e480348ed91da199461486b5000227844a58a8d150a3f1c3f884a518ce31e453948ed91da2a3a63dcf691cad23b651b86650d6a1f4c3e589e115222a345428a870fda23b40eb863d03fa12944f588cd11fe1d1437286eb15261ed483f915e98f30dec5f24c678f961f6437d83890eb1310e0a0864321f213c473f4c3385aa0dda320c6411d95254629689508c8318ec3208a409853086c10c8b98978f1f4c3ef87cb18d61efe3df9078976f050487847bf84d21efa5d9c525217e12fc18186e28f7f09746e54749899a22aa3a2c7490f7e1d125cec6eb0d1e3c4a49bc6fb0eb124d649a89371f8d2dde38b874696e71abc5b7c0010d392d362668f6c936726cc8684aef88163b3a2d3c7eb0b4d2a76204902c81bb03740f94a95952a2b0a2d3c5670b4d2a560fc85a9119602cc3b78b768a7314cc29c852c948b2a345428a8b03fa0bc48658c32940f3bac754842f1d8526ce15c89b2933f267c88449df8572360a0eac14303a926ce70082a11b0d0756205871b03a9267e15082b91c1125e639e8eea92eb393c71d842f1c61246648c8d8504ba370248cc26904ca34b23a0c7e70dd61d020cfc0b3079204540cf48d19e5a323a418ce0f1529208e1c285ea8fff15fc822476996e61d0a366c719225d067e34a8573033e20c43cc42f18fde16ba175c99f0d9a0bc41758a6a8d9b28dc1738a448bd70c3c7bb440f82aa0dda120ce03059637120e5c1f70fce15ac8538b6e82cb12dc07b413d9e86419209dc2450501044e0898c810542326a089c2b7054a34d207bc63b178d))) (q (q (ReplayFast.packedGroup 6 0xeea336c94b0fb2039c0b483850e922a3425880010fc21f4c3ef87cb17fe10347ee85e90d5a291221bc6350f6506ce30a8c8703650ace3898a468367039c50981f715221fb40b4819b0c2a00043e987cb0d4a2a342ca838514d6252c1ef866d15261c4c2cc83d114fa0acc5448717086e06cc3d944378d4a1a1c02684368567252c0738a6b0fb21d2454680010fc21f4c3ef87cb081a0acc7ee87b30bd215ec35684b1148919b63ec80e702d20e143a485950fda00043f087d30fbe1f2c352856b0b56232443d85bf1eee0dc41b98a891fba078c38b85e9225e19f41df8a7c8ae307dc3368a930e26039c0b483850b2a1fb400086a50b320f4453e83db0dda2a2438b85710367152c2bd85ab119206cc5454571800215c23a4c219043a0dc2376c0010b320f043f687d30f963ddc18182b30f66152c2bd85ab0dda2322159c0e70d4a1a1c33982b28cdb039c0b4838503ee1fb43ec856b0b562334464882110f616fc6fd46378cfa19c22dfc303061e318c53e42b38566013454142b382aa0aca2ccc7d30f9618fa2b8c63517290ace7fb8636833700043e987cb0b7e2a445438a8903360acc38a83d50ae22a342c286350f7115c62588643097e13046288a8a856706445488a87151200041598a8d0c6a0f1c375856d0d1e3c542bc84db1e0e2a2a27ec7d30f962eea1e3c7d30f962a4c8af87b485672a245438a910962190c25f84c1151631443c08a92833716fc5448a91150e185400087cb142604540cd86e50e2a0734546820b0ade0acc260906115150ace88a84fd116222da0e6c1f702821c5c80586c10901066e0738a87142604540b487d3152216fc54483850e2e1fb400087cb039a2a340cd8a6b07be0f1c1e082b315260f4431a87488567252c4a387e10fa61f7c3e586a50fb21dfc15983d715160c3c0c78371077e3f7433e85e8878f1f4c3e5866d0b321f4c352857105662a2c1e38a7d061e427a1e3d12f0ece0f1c48487948567166415987650e1f230446c419b81ce284c08a81690fa60e1438b80010f961f64375894715261c3c5c28371060618d43da819b06561884140470f9526252c4a380010fc21f4c3ef87cb1fba1c3c2f483c107a219cc3a4ca7d0f663dac2bb8a8a839b2a1c509811503ee2a442df8a8902821fb40e690068e8b188432c45bf81ce00043ec85bf02d22a345488a87070a10343a28749207e1c523a4c7490efe1e06375868f0d3e3c4a3a4c70f07aa2a4a3a2c0e702d20e147bb8311061e0c0c3e587e10fbe1f4c3ec840d1fba086454385bf151a00043a28715065e252c2f48fe30aee13847b6474594fa284c0fb81150e8a1f2c3f087df0fa63f7410c819b0e1d1d162b88c63078e05e486b419b942604540fb800107820f5c2b787d30f96252c53e85e902f219cc0cd87b3105215dc376c87b1ca62a2a346c6210cad16fe07380010fc21f4c3ef87cb0d4a1f643f881fd15222a1c3768a13096216bc46488cb114223d4346840d1eee08647ee830f062229ac4a58a7d0bd21ab433d8a8520ba10242df84e10ffe2a4c2b0868f0dd61d9c3c8471b8fe21bac2b1835f0e8a1f0c35d87908e1f1f2c3f087df0fa63f7410c800112963f5454946ed81ce1f2c54381fd0fe200043f087d30fbe1a943ec8565022a401c46688c9119622cc43d88a10ede1a342068f7704323f74181830f14d6252c53e85e918c61ab43398a93150a05e4252905d033610241e085bf0f6a12fc37284fc8d1b039c1c281688cdb2a4c31fc7b50c6b19cc34e461581ce29822d3c70d0eb1149e3588baa89130c5c1dd435f8fce1bac3a14007920623f4453886d0912001c1af40e781ce2a3a240c565022a16a40e6d03702c103c63f087df01f604da073c1cd01ce03c435786b300021f6451f83930df64482078c6b30002073407380f100fa195c10586af0d6a1f2c240869d15222a0c31d85268a9b091429ac92d06e1149e2db8f0f0b0215d4347844d155a2a842218eda89030734078807d09022a6c55280010d661abc32b869d07fe0fe424284bb8d763ada240c001039a03c403e83ff0d66195c240863b150e12161fc8eb489030734078843780fa2a0a209c6b50fb23f1c29a8f2e871b1c3c52340f1839a1acc35a86a50fb20e342158481150a03c44f0838b14e615644d280c703aa2a221d4c18316bd0e3682181cd01e201fc4f041bb9cb23e4c719416388863b72078c0e7039a1abc35986b500021f2c35287d901e22a1451f8a91134a2a242cd87ed0e2e075c4958a7307ba058c5438e0f0e02284c060869d0c7a291c0578839152633cc3c08cf482c703c43ec81cd00021acc3578a3f15222a240eb8a73125626944a286b5150a039c3528163022a284c34e81bb15261bfc2c28b94837712a438b892b0a4e031c0fd868f0c69058e1ee87170282031c0fd84a90fda166c0b18b79103e1bb443688a1116a20dc402835d174a121c88a866d0752104c0dd41d7870a075a078c6b501e22a1425489a481e3039c0e686af0d661ad400087cb0fb22a1451f8a91134a0be44958a730e3210dc0788831150d03c638c86b5150a269406381fb0fda25244a286af00021a941c6869d1cb2149c35d80f0886f1fb437286d50e8614b44818409114e2e921c6c0e70d5e000434e838d173a1214060438d934a039c35780010fa61f2c34e8b9d152640fc3da8a130672) (ReplayFast.packedGroup 6 0x435980e70fb21fc4178897d12fe351457b8b03019e16bc46688b906262b7482b8b131f22104c29981db01da3d0c04c863504e226ca189c6b5216a1abc35987d90a9a07fc1bc8faf16250bc667e80e685af135432082d70e8612ac35a8499164d0b5e16b82f1000214d216bc64109aa1ad4073831305ae1d0a189d169093e2c0216bc00105e230a4073870f1f8e1354320905f019e1f6418982d720ee080c043803901d91d0e8868ada85af1fbc16b8b11144a12e483f8b088c830bc400084d50d1a039c44a86410e860de41bf854d047a2b4a3a1c00101ce135432088950d1a1abc35986b50fb21da411e87428ed307fc8788eeb02822b522a6cc29019e1f642a6474381ae2b4a320c1fd05e61a9452685a58d260132178c1fd0002135434685a50d6a039c3ec8b2505e223344108d9913721da411e81d715b60dfc63689c489ab13544fe879501ce1d0c32047b38dfe13f23a1c4d50f2a1d0c35a80010fa61f7c3e5807d00e61d1482f80c50f6631ac6c9891914b11ece00080e700fa01cc06287ef0d6a1f6418986351b26419c4d981391865178e2f182bd054637722f1cdd3054e38aa18cc5e50bc60c6418b90c500551e4e37f87b48e373ca464e44d581ce13543ca864180fa33f22a8c3cf0c810d9634887f10792314c4cd88cf0e7a0d9226ac79501ce0bcc26a807d13b9135626a80e705e61e5435a807d0aa1190e63c81d10f31190618b8d5c8c7f13442dfc3170dc51546527889d1491135607382f30e861f6426a81d713b913563f880e705e61d0c2d285950d6a1f4c35287d903fa075c18990ff05e2232426a837906e20c747bb82d503c6294c1df87170c86292c89784bf14ba1bfc37144d583fa169407382f30d6a1f640eb90ff05e2232c47a88cd11fe0c4c3f880010fa61f2c16b8a53169a294438d8a5d0dfe13541e0863e89ab0c4c3ec81d701ce0bcc3f885a50d6a43fc16b8a531eee07f417888cb11ea23242a884d514190b5e0fe82f1119a23fc3e987d90c860b5c87c455181ce0bcc3e986ed1496039c00086a50aa21bfc3c045518fe20bcc2ca8a5d1ace44bc3b3885b0e661e4a26ac1fd0b4a039c17986b50fb2075c87f82f1119623d418987d30aa20cec37184bf0c86294c5a684d514a2190452a455181ce1ad400087d30f661fc417985a514ba359c2a8856b225a16fc5254799822a40623cac799163e1e644fe87950f32169435a8adb13aa44323d9c6ff0b311e660738d4501ce0bd43ca86b5132a26d444e89ba8f2b1f6433281d70e871d0c03e87688a6b30a406787d9048a0e1429a476981ce00043b18fc70ec2039a3b1c97705ea247a3b0c97b05ea24823a1c0e7000219946148fc70e1f25ec179893c8dfb086c10c821d21c11ba61d5843e8b5340dc2d446b78c42196a336c01f08490dee1c3837a8c7b166c0be876b0e1d185609f87190ed116fe18b909e859b060c16645a783160a6a2b8c85121f113360f580ec85af12fc16b44858c7a34e2073c0e7151d066e266853081cf039c0cd900902d10f1e1ff8484839b18ec242419b81ce1f640cd8169039a0f1c1c9870d22410f1e07387cb03360f1c0b487d90a3b0e4c21bc7070eb108e6105807101e107360e6819b00021f4c3e5851d0472161c38284368473039c549851d151a05a4258819b0f961a943ec83930e1a08e228ec1cd033600041e387070f010f1e5438001152606cc1e38a8307fe1a3c18d43c781ce05a44a6819a859b1f4c1e78b2d0c6e06fa0e6c1cd01ce05a40cd87cb0fb20e4c2d342398eae18cc34789f8839b284c54687f1150e04542b2900711961dbc0e683790472039c0b4819b0fa61f2c35287d90e0e1d5c3198655150602b434387b507820f445b8817914f908e65468a1315262a1c3f89007119a208408a81fd04720b345394239839a0de43f89007119221ec4668821022a07f43ec823902720582166c13f02c108e62df8372839b1fc483f419b8c2a1f2c80d8a910fda066c00087d30d4a2a342ca81fd039a0644258863505e2232411c837908360c4c3768f7714fa2a2438b912f15261bfc1e3423981ce2a445468169039a12c4000819b0c6a1a9411c8a73059a1474549868f13f218cc1c28f268a3b1f4c3e585870dfa1eca166c0e715222a3411c8a7303fa05a40e684b105e2233447f861504061fb40cd85d70bba1adc2f285e30fc22a1c6218a8902aa423c5dc41cd81ce2a440b4861503361f4c3ec82cd06f2106c1898f771512073438086e3097e190c03e8c4a839b0b341bc8a910836066c1898f771512284c3f687d30fb22a1c80381cd119a1b9445c86e3097e4452166c0e714262a443f6816903361f6411c8a73070a0c4c2b88373150e04e463c419b9522066c4958a7304722a34643861484731c643f680010fa61f2c0fe823915260b3450984b105e2233447f83d50e861b9431f42cd81ce08e4549813f0fda000463c8a870e2616641e88a7d02f207f409f83dd0fda12c42b488731eb60b34535423983fa165438c813f07ba1fb407386a509620bc473f8873119a2324108886f11fe44bc41b835d14d61d0c3b0876301e608e437489490a3906ce339869a83371f2c0cd81b31c1e06cc548819b000219b454987130f030f542cc466d81ce1f4c3768a7d151a07f43f684b10b5e23242ca86a514d644bc336871715111bb60c183cf061e)) (q (ReplayFast.packedGroup 6 0x2b240e8800701ce0ba40e68a1b219203dc00087d30c6a0f541c286ed02c6178a0e8c0d7156d073607382e9000e2b243f68ac501e22b0407b80010e2616641e0863502cb2e5425885690af62a5207bc00701ce2fac00387cb14c2406c07b41638cfa0a6207bc0010366001c07382e90fa61a945628acb03fa03dc1bf8ab709620d841b283c514361bb455d40f7a1921a4417480d7156e0e1472c40f183fa15943218115200e31e415d88cb03a21dbc0cc4007800e27f400381650d661ad4073800105e60bd44ee8931125e27fc4fd899500fa3f1c34689f10c7603dc31a838d01e103de4f989f10c761f640d98a010d2203c451c83dd13ed03c64f883c713e9001e0038c8701ed001e0788b1f000e059458c80e70ec61d84000840f0fb2039c33280010ec61d847e381cd0d5e1ad44e28b090c6a02c40b18b11028208e415e81ff0f66289211cc239018233ca11ccb010b0a2e5436a8c51162e113418d41ff822a15bc4884163938a039c05880010c6a1d8c3b08fc70cca1f6481f82f9144a030456d81150ade33cc09f82bd1221001e07b8c8701ce03c400080f70366058c00341cd83ae453a0b1cb210f96383c51280c101661a5467940078d6a03c458089c5018e166c590800101ce1d8c3b08fc72042199458f81b30fa61a943ec8b0902c6127434a81cd1622001c4dc83ff07f23aba0e6c6eb0fce1c5c0eb8551229e15c4573400788561ad458082c90d4a1f6429082f9229e2b6c38c813f000e0d7a0b1c0f116122c8400080e70ec61d847e38665163e1f6451281d7229e07fc56d40f781e2059458c40f18f96058c189835d041616d4000831302c60d7431a80e705e603c41ff80f716162bdc1fc86931d6d03de00080e705e6058c189835d0c6a03c4346903f01ce000431a83ff093e30a4067823901ee073434980e6839b413c0e68a1e81ef1a4c07b40f18416033c03e903f141a294403980f1022a0bc21aecb7300020c4c073816505e6295c349835c8627058c07382f502ca00043b0876313860c4c207c63507190c4e07382f51a8a00043b187611f8e05944e186b51376058c35789bd0626265c2c28b73172a1b5462889c1089a1a4c18dc5550d150c4e07382f5137a00043b187611f8e1fb435a89bb0cca1abc3e987cb0fb207dc08a8b7306261ed45ca85770d7e270422690c686270c4c37286d70c2a2de44da89bf048a103a18cc0010c690c4e1bf81d71369058e07382f302ca000418983190826058c0e7c7cb1c1d058e18c800101ce0bcc0b18b2314ba2c3403e868d07fe073457c41638f960c4c18c800101ce0594179841303661abc35a8691082e0ffc0b18b0b06362bda0b1c0010f960c4c18c80e702ca0bcc20986b50d5e06cc348841707fe1a340b18aeb039a2bea0b1cc290d1a0ffc0b18fc712ca07344b5416383661a3435786b50fa6073c57686eb0ada058c2bc8bfd0daa3c520b1c44d02c62bc224fc2f314a207348b444178406033c03e80ed166e293c20b8a55090b126c2218ed6882706cc52b8b1d0d220d7603e8b1b0d1a073c57943198626039c17a81650f96270c70787d301ce0bd418989c900021d8c3b08fc706320f142a889b68633039c17a89bd13921a4435a89bb0b3600043b187611f8e35143f686650fa61a943ec87411212075c2a889b50d9a26da189c0e705e60594000831918520c4c643835c87bb1084577435d8d6a1f4c3ec8b1b144625cc52b8aff163a1fb41e48fc70b361a4438081d715b20dfc09f835d0ece1d94572863f16290d7638c83dd0fa61a943ec883710722424437879706ba157c181853b16290c4e18c80cf000206cc07381650626104c67e8b23144e2c2c3488239209d104e00080e702ca0bcc18c8313019e06cc2098a5d14522c3403e81150d1a08e468c44138002039c0b282f306320c4c61480cf03661f643488413090a01f4346823901ee1bac8278a1f126618ec7e38f1703ae0cec50e837f1cbd03de35a86a50fb225ac5768afb1f8e12840eb8ad706fe03da242c7ed141a067c5284413800206cc18c80e702ca0bcc18986910d6a104c7c083c900fa287c510868d0c76128477b4413819e104c03e868d04723a54685863b15da045450f44138e8a2ca474443139636288c58e8313160d0c6600081b301ce0bd40b286b50fa61a943ec8d450cca1d843b189bb138627244cb87ed1f8e166c34883c90626353c38081d7136a0f7438c837f027e104c18c83d7062e1b8c25c84d1137e12144e043199d2e0c6474944138aea243c4e043198e320f743e986a50fb2157c3c189c1107213444378ba70dc50c4e3f6819e85e301f43a28d1885af0cdc79541ff8fce07dc08a86eb0c29073e31d8f0e833f1bac0cf416585ae27fc16b89fd05ae000426a868d01ce1f843e987df0f961a9417982f5112a277449889f1125e26547e380cf039e27b438c816503fe104c17889db04061544033807106260c64015906501f609c41a544138c761fbc2ca87d30d4a104c4ed855107aa27bc5008691225e23a436144138d4a07e42d2431393e218ec17a899505e2276c05b8e8d057633c2178c1f906ca013450086870f2507fe4f8863b1cad05964f687190c761fbc352837902ca305c343869103f228043d989da839f27c431d86b513e61abc35987d90a9a07fc1bc81cf13ed0b5e16b8b1f09aa1ad416b90b503fa) (q (ReplayFast.packedGroup 6 0x339476984631d5109867468dab04c23582355cfb10afe0b32176ca4d15ea0bb455e46a5885a10cc73a468d8c16454a12ac05704a91a2e01b916e8c7f277483f8a508a3b43fc86744fd8fe222242d641438a3a0c6427e81431e56039a0a1c7d30f960cdc0a145a788ea116c66f44fd89fa14762d3800689fb13f4383800689fb0c6428e87d30f9613f43da83d1000e05a41c486b3019e18fc09e4643968e17fc01b90968c830d542b1834c86c70d541b183528c7f43bc12b463d8bee17c46ca46218be617e42ff8ebc84ab18ac12a4615802a1b122f1c6c90de516fe31085b58c02196a2d7c5af130612c44c245af895612b44c845ab8d5a3ccc11c45a78f961f6421b44b9843a12e2251c6e1094516968c082b919d60adc8c0459b91a2039a2ccc4ad092e2a7a2cbc92b13c1165610b822b005515ee65b845d1c910ef61e883bc8aeb39cc7418e8d1d1e32fc43e8d60839f25d421984311c59067e0e7819e89bb041426e41a193fa068451245598ae22bcc2ac8af48ae3458425b8afc8acb08b434e451d8f961f6428e80068ac703fc09b4559894a2baa2aac115175d153616686e28a973fbc2d38fd88a773a4439e8e8c88b314ec23584591cc914ee73e84571cd514d6085851a875b0eb4190452186420d4a0fec18903f90bf630f82fc83ff07fc83644d58b021eda24ec49d165513460fb8996899b392c265c9791ddd12e61d6802a8947042c270449f8072020a23fc9c7132a0dfc4da444183b216da209c9c308262c6220ec9c71fb62c7a20bc9fd177a2652209c2ef1589103e7548eed08c23b4a1efc017004a02f21eec3a1106d0bf602782fc87b71eac5e043c78c121a621d6c7e10fbe040c208438d83162b321c5c20b01a203b21bdc37304ea0dda18dc03700663432189c21d020e3cba166c101026d0ace3148428850b3a2435d8e8683fb07f42a4423981a2123a0fec54709a6164a0eac4cf0a61074685d86c10d7a3c3a0e7c1f903fa276a0a8c1512225073670282cb1b91072e314842083430454584419f93f607dc511419d9da63aa422f8ee883074594258849b15fd0606300868c81ef1f843e987df0f9603da0bfc67b08a105f63f087df018f025c04a81f2800f001c0638d9901cd001e00382070f9616e4003807b0002031c0bf874501ce0bcc003806f018a05f435a80cf185233f43879169149e295c0c0868705721e120c0c2070fc21a94026888503f2294c506911f10f105fe00380c701ce000403780c502fa30a43878fc70fb2001c0638a5900021d141bd8bc682fb031c0b44177819e05a20b2c0a103e5031e003807f02ca001c07380c71a8a1f644d882f50d6a26ec359800113721a342ac863b137e108487b40c7800e1f64073816513620e2c56d807f138a26c435a8b01018e1acc35287d91372156425181d51621059603c800681ef3f7412c40c9840204ac1c881c300ea01ac0bf81810056085c10e834a800f039c00380c9122503c62f284e08193001c0b4831301ee00043e987cb163e25dc4bd80c901e20f543c086ff0c6a149c7ce87b916022c5c2a5858508862c648b286ab0fde07f486585aa81e30744064820301ce0c4c07b8b1f07be001c0008b210fce03c409a82cd15ce0f140e78b1903fa159c34a831b1f6a44b2078cb1f16421f9c0d982030fa62c2437580f1163207f42b182f10b562b9c4668183079e2cb437688210cfa453c0bb40f1963e2c8458486eb0fce1f4c35286950ada059458b85970eca1e4448480f1106e0f1438c8ae70dda2b6a0b2c57917fa457478a40f190f61f9c3e986a50b2e1d9441b87170e322c4456d86ed070a3ddc57383031ca50326073831301ee074458f800700021f6451280c9163203c4584816516421c4c2cc83c107a22b9c1428635172a02cc2bd8661162d059607387d9163203c458487ef03ee25ec4bb80010fa60f242b582390b562b9c46688cb1172227c47a8165162e063c0be8549088202cc34a81cb08fe1b948b285bf0a4d05f625f84cb222a2c42078c0f106f2453c0be8b21033210745734199861e2d7c0f1837282fb1fbc80388cb0ede159408a81f707921bac0e582bf0341032607387cb144a07dc000820b019218d415980b316421f9c1e485730d2a067458b85750b6d032607387cb144a07dc4bd897707be00043e98b09022a067c5908635016615bc0e687b90f6a15dc37f8b170a4e165c0bd8b0103320324414876f106a22fc0a0813f02fa2c4456d882315cd07360738a25161215bc059811503ee0f041e881a102c62b9c414828502f221ec0e683ad06ca1dac6808577162d0d9602080c306c3008c09b435d89062baa18dc7e70ace16aa0cfc7e7033d0c4e07b8007158d0be60ed84cc85e31d9c1e28c6e847315ac88b823910fe0afc4178a7084730f2488b81ff9e6244b20e8c0071362039a0e6c0b3022a15bc6388ca506861ec446841778fc21f7c14d80cb1b5e07ca0b2c56b0fde20ac15f90da81e31fbc07840f7800e298464380e7000e0ba456480f700022b140e6817715821c4c2cc87810c6a0f040b28a1a82ef039c174837f156e07f43f6895b12b200043e987cb0d4a05dc50d83d50dda1e0455d86ff0c6a1a4c1ed85271f3a12c42b08abf1586216c39b863c82ef07f42b29007022a232c3b781770f320aec0cc417782ee05e46208aba839b001c07382e9158a) (ReplayFast.packedGroup 6 0x26c64384909223080c0e1490fa2a22822444c03b1111241e6c584f71b21240e0f183ba89131ddc2444165852e02740b248f18e0e1d6a474c47308e2334a45fc0f910fd229e33b84528d2b39b473384311cc5167632686510bd1160e3e883ba8af311bc2318c268a6714cc6568cb108ae32ba299cf991c62117471744c18bb6174c32b420586fe2b5c3758ade82ef11b478540f197f203c40dc859d040a15e42dc87c90f9e23c434a817681e315e45fc8583040a16e43e488f102ee253c3e78119207e167447480f105f206f4453821d117e0d4a078c69f0982253c298853300b203c40f98bb9019603a447dc44f0e8123a681f820517f2160c47881770af216e43e484c10b3a1f3c4a78217114e1a7c4818740914f03a405b81ab1f66422a078c10901e2422234ac1a705f214c434a85e5114d1a564a7853103e6040406645398bee17c42fd8f168a5314a40f944c1a14a101c21c85cf0a7105de81f869f02ed0eae775846f19e105de26088f1040a16e43e787cb0f8e1f245fc8579023216740bb843907e201a403d807d0d2a0de4483874921120eac3b780e9016e3d421d5c3f11dda3adc22b846f1dba33cc1d580b71e6e229234ac43908760fc403d807d11d23bb475b8e5908ae11bc1cc8edd19e61bb41d58695217a1e52474c07b00fa1dbc07480b7037a06ac0f988e91c9605a41cc836705c123a62368eb51c6639a435c8399057a254c79b476f9f5211d42368ccc87570eac2ea844c8d2b214403e80e905c605a20bbc2050b721f2c5fc85790232160c260859d0f9e23c44648177087e23341f785cb0b9a174c22686950b4f1dbc2d38ed308d233923b7ceed19e6117476e469580d2422403e80e9016e07cc79b8fe1122105de0bb80b72141179e7548eef09da3b920bbc07d09ba179c464844f02ed179e2ec85d10cb113762ed85d30cb105de034807d211213740bb81f289bb01ec03e8f370732241c3b78e58898323c410285b90f9e1f2c5fc85830af2046481f859d214a23ec07480b7037206f40d5869f09ba3ecc0f988e91192179c26086950056040c4878bc304fe0d2a487c69f03a22bd4503849716011a5610d85db0ba6085c32b81d1133e254a260c69f17ea07444c984c112ae1a5478045e7947605140a4890f0bce24461708168921f1fb40b449098bc2174c34c48fb840a15e447d89038716428422748ff8baa173432b48fb97f240fc34f8583214a1d023f0c21b0fc123c610280b91f7a23c247acf6d1d4123c6038816891d3108c21384910baa114a208c3e3029a10443918372919f0c441b74237842a08441f2894914d608dc3fd48998c3a191a419cd211d6e13bc7804779809622622ddc2cb0b751c262fe88330bc501060208c3e8b7b1eac3d68cc08b77023c38485bd0b760fa61f4828c8e130894384883b0b823d34146470994be089237cc7090df217a20c6c18d0ef1228601c88a08b67082c2d948cda27210fa45fc5d30bca1c52411c3f30c1222fa3bcc18900551896312916a88831fd4411418f831e416a145c7f50aee110414547758eea1de42f448cb8bfa13a43c685e29193034424948c1809210121b0c01306c122fe33b85e8916f0b248bd48b5816e22ce10180ec915700f45a0408780b210e404345798af22fe2442c0411109229e2828fb0850f141414348a581d62ee2450c09b0055227e04b80c702de03ac24f489d813200aa44cc6130805225604a809b1e9d2226080802a910b06dc81a487f8d9e0c2a2d6c2bb073a0b2c7e5435b8bfe0d6a110c7f10b59000e12f83590442000c41d85c71ee121f601e80571689058e0b191831e9d21ee1f187230fc5214605288fa80c7018c428487987aa1eea439c017004a02fa437cf1b04b1216e6668cd7085e33c2428c63108490ece1d990de906f20dc16e48498bfa44fa36ecd251a1e117c68946d98dba1b643f140d381a63d4a41bc0d305390f4e1e982fa8da71b4c36887e2906b0494099902289b70eec086877d0eee136a418cbd717aa07ca38fc71f0e3a17a2417c3950722197a414c38f2099208e2c085b090431c8429948118c5a1f8a402cc190cad1ffe309840483972d8417086b503951fb636f802b2046015c17047e984ba099c6d147e184320b8a2abcb0920062c842ab86eb1e09017602e848c8f87189c32b46c39372269c5ef8a988cdb2a1c6a78b08890f2a446a28b1e810b176c3364053810a014c02c849280bb109c02e8f4e823f012420040b5816a316a08cc7f70b71001608f80050231074e22186a70fd21a3c2ad87650d8623c444d88a70a7e074c24347b984da09946ce476987e21da212ac2d504a91ece3f887eb1641073e4ba81cf1c6e10b471f4725805a212231ec5ff0c790ef63b983bc89a307ec268419b8e4a066a145c77105150c76393831c83af1c9c0eb47998fee406a2a8c7770aa11e5e3b887fe881b1cb420647958c62458a315c6e522e5003e09f800e8c0f18ac303479385f244d23c8c34b0f5a0d423c1c7b10f560d523c0c47508b632ba3b7ce4b08b6390a3b4c6290bd11d0666e874108da11d422d8cc88e2f1ad41f9871702fd1d8e22d8e2e8ec33acc67784631db11d1601e8fd6898326344c784c113151d0e33d844c8e831d0422e846f1d4d1d06669845719c51c5e0128fc68e0315c450346e19d521b3623c8ce48d8b005c00f80868d7f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20c43ac8175176a0ac42cb42118d9213c4108411b8452023e08d819318c200345e29159188a000c6048b5504a631745fd8b6b01ea00b45a48813205e2ed4157808f046d094e0c98c61001a2f148ac8c45000630243928b6b04772e042e79024832700345e2800318120f841f186d706420054498411b878200345e280031812077c0f383e30326456c19a811b16aa094c5b5419383260f040018c090fae1f3c0ef81e707c61ed45fd8b6b04762d540df8253832a287211dc7d707821f3c3da8229979a11145da42118bfa00cc379913d1761064e0c983e107c62b3c1e28a7283270f8c56f411ba2b60cd40df400d8006302408d8b8d0c26064c812821503be079c0f681ef02362e340c9833d10620d643e7834918c200345f687d707c631543db878d15bd064e0068bed07c2077c0f383e516d6064c62a81c3032e08445da9183229a30b42338b54842308541f083e50421064e5b580f30006302408d8b8d0c2600345f68215032645348ad8f19176a31842728501073a1b2c622830d10d221944568853053e21ac29b8c5d22ea153c616419382362e340068303000630240c9834f04f63efa108c39d059628620c9cb6b001a2fb45aa819503be079c0df80031812046c5c6804b042a07b40f783e3067e1434418901d06b231741638a0e82370f841f2811b176a40bc8c1914d18ba30b42348b54823700345f6800f042a0f841f2839d059629a2007c2c305520f6462e400d8006302410a81ed03de077c0f3800d171a003c1a3833910620d6412f819318ba046c16282ad0cba2d520c9c00d171a08540ef81e703da07bc00783391062097c1ac83470006302408d902f05422ed208dc7dd0f9e1d641f18a7b146a165c6188131228d003e0018c09001e2d541148c5d0c16046c1f58c2d0cee1a843d88c3908e6315208dc00f16aa00345c6822918ba40bc5da82ab011e000c604860b16d603cc0198215042200fc08d833b18c223bc41d87fb009e064c60d4229801e2d540068b8d16d600cc10a83e107ca395416285f9107608a45da918305320a5c6168663002602341f5811b04760cec6304229801a2e340078b55042a0b2c48241938872100a007c003181201145b580f3001a2e3401983e1001e046c19d8c610d9623bc2fe883b1086210440d88e703263174855830509ca18ac8b3811c83271b2c8a68bb5000630240228215108e19a462a81bd206a030c616808d07d608ea08dcb8d0606000c604821503da07bc3e781df03ce0f8c3ee883102ea0d441ac825f0b2e183c51a870d0eba1954202400fa29a2ed400682a1171900360018c09042a07b40f787cf03be079c1f187dd068a0d0c19b8c6116d620c40ba87590d9603cc1ac86ef10c2165c479800d16aa45345da82a718ba42ac27288c517863162006c2a5176a40bc15f8c5c800707b40f787cf03be079c1f187dd12863174001902f176a0034007811b068a0cdc41881750eb20a942cb411b82362f140078b6b001a02a44a18c5d205e2ed41f081df03ce2fb40df82af032a0e74508411b801e2dac00680a912863174001902f176a0fdc0f681ef0f9e077c0f383e30fba0ccc8ac83250656318428d8d1b106205d43ac8bed037e2c2c15781950836276a007c94318ba000c8178bb50686003a006c94318ba40bc5da800d001f11145f6400d87ee094c5e28003128631745aa902f176a08540f681ef03be079c1a28343066e0c146308b6b0a3e20c427c83591571000e5c6894318ba000c01b800f0d162f141a38b6b01e640bc5da821503da07bc0ef81e704ba0b2c1d38359067620c2001c00f171a1a2c5e280370bfe0f841f28bed0006064c08d82c1045220ec4308f4d011e0e74147800d0126171c6228c2d061a1b54281854101de1382001cb8d0d162f145f6894318ba003c01b83f7042a07b40f781df03ce0f945aa823521d22ed41ce82a900060d04418419388f23152007cb8d18c22214007819317d90f668178bb4832700dc48c883b1e9a1a2c5e2821508c630b48c285ad1769046e5da91830af1003e3458bc518c200dc2ff894318ba08540f681ef03be079c8178bb5055608a441d8861001e13e45b5833910620d6412f86ef001616ea007c94318ba17fc630868b178a00dc8178bb5055608a4421847918aa1ec442088e7103620ec04786cb07ce08541088b3d07b2212423186f3185a1f9c33b88d318b230c430e88c50e660ce42e48b6b0cd619bc07988870236235c0c9800f1145234e3008698910b2e344a18c5d07ee2d5411a88d317da0c144428c5508be30b2469c94318ba0f948748bb50d162f1436580370bfe0aa4469839d107621040068f4d11ce31140498c2d0cee45d48b6893d16ba3152345d159188a245463086c909da0fdc12980370bfe250c62e87cf0fba25145c08327065a175c3ac8bed05821a2c424842b170630c24a2d159188a245463084ed07ee094c2ff894318ba07b40f787cf03be079c1f187dd16d603d45688bed205e0c8c5da883102ea1d641558596922b456462283f704a617fc372833516d62454277832f15a22fb2435c669042a0ac41ce886a84970b2c125423b90c2084436580f30b921fec11d86ee928711b461c493d89da13cc622854118a916862d0907a926f1b6c19049358c121a72499c51f1856146a498c50d0c1e101a496c52b085124662fe8b528923) (ReplayFast.packedGroup 6 0x65c64a42af800a1cf41368051045210e4157876f05860b0405280a3058a11ac2378cef19e633d464587ab0cee184435042c5845210ec2658d831bfa0ccc15183b71c360e7454042c388ae118c67242c19da611bc66f42af804a008c2f8842b00b20fc44508099055e187432388e110aa217c1608df905463012160c4570a9e37f2157c2af08ae11846df8eed1b0609c47d242af9dbe35f46de81978c220442002c051045210e421d842b00b20fc40cb821d1dd6363401e833306560cc47888e8d1a3e17ec27c800506fe0aac1d5845711423b6a155c10b0622146c5704005806a3fec00280ef032a00ac678809b08ae3b6a11dc07d179d065e21d8e2100a210ec215819704760aac2fd86cb1a3e00d427c80f316860fec1bf8ffe8557363478883451d1908ee6c683431d19065e21d8c5b045201641f883c1055e00ec160834d042e065c52c82631b9618c43ca823b1d4209547bb8ff507da42f4052802b222603f42c1419787820d3410b82af007608a421d873100b20fc4138822d000e0aac1b7837103d63cdc3168727032d0b06157843b06923632158c2951ea50abe1e08229087601641a7834b042e00f43088111041e0aae6e5835915b5014621c843b1d6a10e40288e32855319e4147829f9e8a0a6404e82e0851f0ea434d4051845210e402c873d1d7201446b68217007a0ccc3088e15022236cc1ac8adb041f0fc41b7837103d63cdc3ec862d0da2065e49685e902b7112c7a74111807a09c406240e5863a17a2028c4390e7a3ae46058c071d521cfc39b826d045210ac02c83f10be601440cb8e15043a0cbc19a8e690636343415a889313a60f4c41d8841107e187430c82c91e9a21dc42e8db30f2a45ec180811100ee0c4407280e301c20e0c0158ccd02b6228404c8ea31bd60e8c04941978be61cf475c8ea904da0c0c0cb8223051e20ec41f883d1d62218442e88dd03d2170c30e8db302220c2c0798d0d0a1609447bb8a76832f0adc15a82a1057233347348deb1d6e0d1c33c8ba1063634341cd889313a603cc41d85c3109d014621c873d1d723aa439f873708561cc4272829f00a238540cb82b5057239a475b87ad068e1824686871509d61b5475841978be61cf475c8c0b180e1cfc39b826d04460a3c41d883f107a218442e88dd03d2170c30e86191b660444184830b01e6343427f8347115e0f74734411186ae45ec16482fa80a317cc10784391816301c754826d0856016420483f1043a0cbc19a8e690636343415a889313a60f4c27581971076210441f85c50c3a18641648eb110ee220c42e8db30f2a45ec08583cb079a0c0403b835700561d9c0708383011a20e40ad811100a21fea14fc4e50be610e439e8eb91d521cfc39b826d085601641f88eb3053e3adc15c8223107e20f447288dd08b607a475185c10c3a186423a86971b66333410c88a101de0aa470a833506220c6c8bd82c907a50aa675c84e51d660a7c75b82b9044620ec4308c0b180e0a3c5b384fb1162236214fc73107b50a3e07c8223107620fc430885d10fe0d5c1ac82fb116e36ca12fcc0f0fd9097613385ff0d1108ee3ca8ea11fd63ddc7fa4229887210ec215825d0452097c0e8842b047618343988ea909960a3c67284791dd21eac23191551da5097e215843b0872097411d81d10d82097c75a428f9f4a01f400380bf181e298212fc3ab08ae3e9476d82538cee159211dc1d104a608dc11d825f0d823ad42ff803708d6115c4018f091db6210c33b916d111e3bfc1fd84ed1e221eac1e3425f84a607443988eeb1d52132c31c880f006e210c420888f11060fec2728bc10efe1eac3d68ee91d0615bc373423b84a60744398823b19ca3aa426582b70c8611e42728bc10f563ba2114c25d007200ec01e822884bb392c3608e5684a7360c3608d8c84530744114823b8d8233c42378eb4845308a426585dd0b9e1bfc34c423784da099c6c642298e62360c68a8ce51d52392c15b86430996139427a8b511dd1089e0a08a5b1175088606782e08423020c01e8280840b1c8429841d38936074a0f6c6791741023e3b5808e83cf12dc83989ea832705247cb40059f8200120bdc8f51fe9058e2298a6d02bb21447f5844e8237091417040f58e4620a2047c1f90aa6088484c853c801f0a5c06a8162801b070c8ad81be800708540f681ef03be079c0068bc522b231140018c55011e2fb407a8b6b06620c9c19a8b8d1062318412f88cb0bfa23e4422800f044503d60478bed000631540068bc522b231143eb87cf03be079c087819709d6070c07a8b8d066631843db8519145503d60068bc522b231140018c5509d6023c5f6819701ea08540f681ef03be079c019811d1032206c42088f711963184194883104be003c894408f83ce00345e291590fae000c2a28c5503be1f3c2db8c45042a07b40f783e30fba0cac197832d06462e346308b6b0a3220c43ac85fd006613a407a825f0e1245145b2877f0abe15ac1028b30800700345e29159188a2cf410a81ed03de077c0f383e307ca064c63086c900062fb4195832d06462e345b588310bfa00cc27880f504be200c384914516ca21040ad815d044e239c26386f10eca05ec39d873506fe0b3c55b4003832631840068bc522b231140018c0903da07bc3e781df03ce0f8c3ee808f023631743c5823b16d608445c68325229a)) (q (ReplayFast.packedGroup 6 0x10ac111883d11ba191c30e8db281c710e421d864f087210ec02c83f100720a24015821b053e0b7416d8c290f9607742dc80e31d5a3af435e892709662642071c5e50ba61c5c071429f853e3c3c2368eea853f086c7568db51d7a37b435e82cb12b9038e14f80e308ae3b8a14fc29f1ded0a2604d82891dee3ab414fc4611da90a2604d826581c63c3a114c43b03a1065678782bf19e1038e23682ae806b10ec3df8229087210ec215829f04ca0aac0ca8ebd1ba2098c071833d067e0cdc1928d271e2e3a5471280350511065621c843b04ca3ad40ca82c108da3be419f8e4e8583098c6e54195887610e4114829f04ca3ad4155842b05820654131846d1b810b0619e8337064a11b47438d171c3a1e2c01a86cb20661bca155c2c10bee17d415542c19d7a374429c8263067e038a132c229087209946d98dbf08da3732157c45b1d490aa63918376853f0aa4157829f203e372c19e826d1b410abe15482af1b6a407c19e87b8855f099475a42a985520aae155826304ca38dc19f8ebe855736d46db833f0f710aa614f8dcb1b9e09b419f8da0853f098c132829f05523c4419f8e56855313e468f429f867a395a114c25b0e8a08a20fec1fd0b1d08a621d87be81cb19e414f405192ee0bdc48f4005800a0144114843b08560aa4039807d1cae00c40628d53100e09a40728f7c85530014028805907e2392c4038457179e21cc4508e42851f11b472c425d81a2032c228424387e2107c0a7824284a3393c22b8e46848714c426c85e8847f303c05f40e59cae17fc01b8803107a23741f886471c9600c430e84571b42390c10c8ea1013619dc79b83f1043218c40728ea08477083c69482651aa9083e13487e8832b038c2368e4f04ca367a071ce5f04ca3692005cc0f018500160288439087610ac002825d09ca002c0ca87310756038c08b876f0e7a08ec237820f1dd108ee67a8cf30b7a2f02107c73109963bb43d78bc0832b002c028800504ce08a4107807f00f625040ca420f800a099c114820f00fa2962107c0390016014421d805901022d8c0cac05907e22f3c450820f15560652107c69f032e3b4c2368edc832f115c2308eec832b3a0c22b8e7a823b0b0c160411788d61b32079c6d51045038e741846f197d038677588991b7d002e1148005056a2a3a002c229000a09b439e80f3022e002c6c88cfb00760cd408e861d1a5e065c0708795032a0b2403d80e281c3065c0058005023a187469782190b861cf46c880f319f60cd46a3803b17162e3c6c18117078209b4114805908120fc403e80e3059245ec1ab8f7704a2362407c830b10c621d41c1820f0056444c07e81250fa20eec58889c515ce134445d80e1073e22f40a0880c841f001439e80f3022e0f0415741978016001408e861d1a5e18642e1873d1b2203cc67d83351a8e045c39f873700a22164430820f032e0c2a107c00b000a047430e8d2f043203cc67d803b0e7a045c1e0805907e203bc157802a832f2164454886104322e2c5c78d830872016420483f1061a0e841cf839d1072235c69f88b91136415422b8d7d014a22246c484c509923f9c29f411d800a1cf40058d9101e633ec19a811704da01442f882290856191c46d88e110c2202c42f811d032e0d5c750917b00fa0b2407141979a8e00ec1c18159032a01f407182c922f63ddc12888bf1b11038e6c182ff05f6038c15e82a31916363c69f81ed013241443048679051d065602c879501020b2406f82fe823b0014136822900a217c4215864711b63cfc005873d1b2203cc67d83351a8e00ec08b83c108760fc4697828106b21e245248d3f06de086c1578f3680170014079826d00a217c4114842b0e62016410b803d00160d2430883330222083c6818cff0c3a0d643238a731492236c03f807d08fe3cfc173823e8017001439e80f304da01442f88229087610ac69184cb0662388c2368f130c1a04446e7861d06b2191c46d8f3f0486002c0ca4117822e047469183431d2104761a483451a11045e6c88d61068e33ea079c00500a2045c0798d831ac204742368d8e823b1cf46c88d8308ae2d3c6be40f38e7a03cc199832b1d2103ce028873d0be208a421d811d1c46132c079846d1e260656711826d085618340888dcf0c3a0d6432388db1e7e21843c4823f060e382c164839b20d5047613685f108560d143088e111d0604440798dab0c3a0d6432388db1e7e21843c4823f060e11b46f182c9073641ac7474117800a09b40288229087210ac02c83f107820abc08b811d0072085c015819501de043c39e85f10666042c78184ef1ff60dfc155419587e2016410b803d0056043c1a786110476031208bc3f100b208a4028800504da0abc08e8217007a00ac077810f0be210ec21582c50c220ccc088820f022e06548098ca90c3a0d643238a7311b60f0c3c3411780b208a4028800504da0abc08e843b058a0ccc10b803d0c22044410783f1005603bc39e842b0e62045c15e82bb0546001c67981971952328c1ac82a91439045e30880350be21cc4539837f1ff6045c27284ef102e205444088dd079a191c3bf861d0e2a1b546e342c58e7a132c2378cf4823b043c6c1834b023a11bc645411d843a00d42f8842b00b20fc401c802b01de042c1888d8909de0fec448888b103a237408e8647032218746978ea100fa02f20cbccf51916) (ReplayFast.packedGroup 6 0x1fc45278a0d1496277483f84a502f22944871808f14a9068634383f1144a27f457383c303fe2c8410281a1161203842aa87b11a1108161e190e3162e02cc33041ff8fd615ac0ff41d596320bcc52b417d9ac20adc65f41519d1a09a46b040e39eda12fc20c8379151e284c5468a8514fa27843f8907f094a05e454390e3011e2a2a004c22900122a3a070c02b116a04da05eca67135902d601989d2806b43040bf8204801302f405a83e5006a0544071805907e2038403980cf001218c4519817d0d6a42f47a78feb014a00ac0c388a51e5505f605a80e1019e00243188035017a28cc039815101c610e402c83f103aa00ac160904111a203ac0be41fd852a1abc82041d5817a02d407080cf001205ec02c86310ea60f94071810501d63caa004c0b502a2016400490c105c21f6415986af0002090a070cd99017b00d403e827500122f3c0718f2a816b10ec0e8816900fa075201ac035016a01f40fe843b01c602d405e8280816b00d4071843b01c202d40028b1e81c310ec0e8803501c1081646f82dc83fb001420e40bd88760744122807f006a10e4002890f051d00d605e843b006a01dc03e81d1212208fc0eac9b1151d02f621d80e303a23cac547403583fa00d205ac78504ce3c9a01ac1d5006a3a843ca843b0eb608cc05a909100b202040679041017a080c20882aa817b00d43ca843b212201640ea8081019e1d6c11980b51f8a3a8443d87f70179075603d8664806b10ec0718281006902f60a880bc8313133c0a74151843200a400440bd817a05440ea86310311075621d80bd006b00d40e88a58829f053c1024189887642443ad83f10f2a3d4c341830682a310ec3ad8fc5212202f40a8805907e23d3c0c4875308521c843ae87cf03aa3a8488981fd80e619920eac439006a002417082eb029e14c408280eb0e8106267a784390c6200d428e840e82a310ec1f880130046009400482330c621e5475080b512363d4c148887b014a028414a90bd0fe60fb482c86f902f61b5427040bd887642447e2875b01c60fc403f807d16c60a04106823322fa18c405a81510df202f40ad8ff5031207547a9868522f6028c88141d5a2fa028414a82ff03e5062604e809f0d0902f621d80e3050218c43ad8b6307e2054437c807f00fa01dc21c805900561d6c3828233016a45f410690911f8a02f40c480fb082204148bd85171ea61a0c0fe418983d606247fa872103a90626245874082a310ec071828116c601f403b807f087201641f8818903d60ac401580bd0602036c8bd872302a10c067fa87210a62135c47d42b185020c0406a8ff483131d6c1408233016a18c41068b6321223f141f8830b06220624158830908920c0c2c441898c6245f41f8802b082204148bd8f5302ba1a0c0c485450606164a188c30b0eb60a0411980b5041a2d8c84883f11fea237c1808f53005610448bd430b850242447a78ff5060202f43a04301841a0a04158830086130d8404d80a511a23fac3368bf7082e104c2aa8a1686030fc43ad8b63050218c41818593046602d48be8fc508321d1c1808741089a028c04f85290a890ac63ad8233016a0834158875d0f961fcc2c9815b1fea0c043278741121a1b0405288d1135a12cc557415b81aa056a158c6310fb21c8c390917b1f5a0ac2183c6fb0e1617a2182c6210c7a35cc2f68d7086071bdc38185e8860345f460780c705ff05548bd42fb806e0bea17bc4bb05ed0bee83183fa85ef3ab435e8ebc85e3330c787428f851e392a167cc0f21c90b16091817484ab082c07640e38452038c0028b1f0876038c12a822900fa0b12147c28f1c650b163ad8611022200d452c425584aa1992146c1dd02e909560718005042e10ec1f8807f04e208b4243875b16fe3f1437d87070dca0d14199866d03a22a3c4d88fc705c207940ee83bb02322b9c4fe8b1905e22c82071c27b01c61992112d0c111bd038e071833f04f610ec1468ea106d20954112904084ab038c13d828d0c6228cc1628fab007a10e402c8255066e03142e68c490c621d4c1678ff507da42f405283bb0efa114a167c419058f237c3a041418282059c3338522858b01643188753019e0f9401e821707e203ac06381f300560b0e0848187217a05ea157c10505570a7c076428596520a12146c0e3019e0cfc21d82e105131f64112c7cb0eaa001a071c27b02d103860028a648013002407182890be200d421d842b03a208947768d8301c20ae401b8866844b10ec0e8800901c60a242f88035085611b46c78dcd006e1874323828d11c233cc422829f133e0892004c289055611b46df80e305561aec14485f1006a10ac30e864711b63d3479f8009055d0b0614f80a50e810abe21c8dfd053e1dba004c2a700110aae77683f100b2085c144846f19e6228422b8edc851b07a483a8f8485130a2421c8eb68513038c21d8035087201641f886bb05120a3415f82a7057a0aac6998c9f1bbe085c01e8345066e00ac3ad8df11e86299403e89d8855710e4666829f843601641f8803911390a361448439051a086c14f8d6b0556116c6b4429f851a086c21c805907e200f40158ea9014a116c751428d806a038c35d829f0bda10ac30e864711b63d3479f8009087237aa004c2cb0cd22f4c004828c855710e46b5805907e22284446429f887236ca144c2b901c61aec2f680350872))) (q (q (ReplayFast.packedGroup 6 0x25641ce83ab076e086c10c82db03d61b7c3e987df0f96037c1d083e50ba62d8c6cd801700fe258c40282ab104225b200bc01f002e24bc041910d0caa25f21dbc391072624bc886897c87570e844b343a7874226221cec39d12e101464ac8c2900a10e8e1ce895907420e9c1d18924874f0e744ac83a1097a12a44c343a3894a248a1d0c0db0d6a1f821cec21b0432256416d86df03ba1f2c614821707420f7c2db839d0b0224242cd439d802e174c203895918521b7c2f2871707420f7c1ce874087431f2c80b82170436161448488730b350e7e64182a51a6d0e762e985e10d390e6e3b887b686f7082c4804155803203441f181550e5a0dec5dc83130707025c0764377844a2e621b4c62704f23f8219dc3bb076e1a0433843258a1a407218ec7d30f6d0c6e7918cb486231f443db430d82860882185cea91da61a740cb411b819e046a049c6cf01250c2614d88d0860f081c7de4301894a1a9c27e42ff85420adc65140f98e460dc2049c0f9073a0c3479e809285f7281c21684331d950bce08e86bf1d46117466642b18ec20ac4751846719990ac622f847919bd0abe0a19040853f0c3c1b8836f0fa2240a0e9c7d10f8e1d620c7c7f3086d009e68d8eb91a4613bc78140218b0e1c4c3dd401992f600644ad82e91295006615883f307de009c00c802101861d02010c2af0042033c01381d3048a088483287d30dd900864a5829f12d217442ef897b00421a7434983f30f2e0bea010c97b004217442ef89810d360a7c4b4894b0d220fcc1fa82f3078a25840c782fb890a25ba179c2af053e25a401385df07e60fd474082fb053a41043e9884b05e50bee14f896907e60fd40c782f3888625ba0e9c70f1295008615780cf0042009c2ec81d304ae0bae1e7906483a7009c2ef81d305830f3c14e41d3855e0fcc1fa90410fa6212c4b787cb0fb225ec4a5829f12d217442ef814313021a6c34881d3000e0e4c160875683a718cc0e942c187de0fd43868347106625aa159c36904ad0ac62e885df0d390abe4bd892105ea252a14fc6b5053d0aae20587c120ad0a7e1f883f301b6125214acefd1d6613b4786424381b61ef20e5c38f207907260558d6082c735041aa400580b200140b482430112033c14a8ea103960e241138a3b00c60e2c7f5860721063d540b18fcf1892072462087f8839700140b482430112033c0e58059052a3a8403185eb2179090e00281690c2e0fc414f90c101b63fac35a8b611d42090c332429f800a05a402c8063052a033c332424382aa090c7b64295a1822f9c17042838f4e1e7c3f140fd8c1203f2121c3e5040e01bc0f9810501421fb211dc70b0eb508a636c84e0844f18b4396916a841f3aa477784f91a290836316872122d507561078d31047500267998003171100160b480090876075400286651852033c17087d90f9619cc3aa86090df61da2102c6730cea1f8a08bc1170dc211cc66641f5827e0dfc87d40dd818e03720eac00502f305e40b4417b8bfe0bea0bcc665000e0882084c2d3210e3d12002c0050cc903f67e385e90cf23d4a079c30f07ad038e7778d151da6360c59d8dfc800b0fc402c821922fa18c43a9807300fa3a843ca80cf000a0386844820303e603b405b8f36800b002403e8795019e01cc03d805904320fc4071800501c20b3407f80fd02f642f4047cb5f0d3d0016071808f00fa3a843ca80730432002421c805907e204240798007208200140528fcf206a2224755877318920eec3d687b10a29001603e87951d42023c08480f3000e410407180590c621d4c10c843907e23d541f6817b1eee133c4448505053e0a44002832d1ff211647428e6708f232f2084c69f0011038e047800900fa1e5475080590c621d4c8be82190872038c34f81ff07e203cc0039041021205043f187270e5a17a41f68609014a24ca0a0c79b0f3e147a084c7a30f4e147a079c7232245038e047800900fa1d1475080730876016407180f30e4604063f9875c81e7016421d800900e601f43a2808f01c61e5475086310ea608641f88007208203cc0158f45030e3102079cea10f2a18c414880a5014242f41f6817b1eee128c3b887830a8d038e750879504320fc4079875b000e41040718f771eda042c015829107ae0d52079c79503fe0f1a071d0410c621d4c1f88ff507da42f40528eab06a1023e004807d0e8a1e540ff80cf1d4201ec02c86310ea645f410c8439087610241f883791f5628cc1b4808f0046038c8208f45030e07cc0fa820b040604241f68101021a12fc0798c411266136c1d987e307121f940ea820502f205048088269120e33ea102cb0f13f6089c58d414193ea050458241d58a821632080c0230f2a0fc410c86311d420da40ff80e320823d141c48101030e3eac1bc8b5f024e0d0419c83bb0efa163410281d50f6605e41798557163d08165468a1313c22a1c3d9907e821301f43ca808f001210ec08481ff8ce619e4820410980463a847b6810906d21e54318821907e2038c0d0d0411e8a310434f41798c7e2832047c07d1d420da43ca807300b218c43a98219001210ec1f8802b03fa038c82080a5011e0fb2071c7cb000e00040d983030ea9023e03e8ea11eda1e541f8805900e6086401583690c6228cc1bc8009019e01ec3a9917d20820a0c14882af0416080c07181d51eda12fc20c81a105e6) (ReplayFast.packedGroup 6 0x6ac0f94557894e07222a2c0cf03fe155a253c1ff094d098e13185451ac1154e013866c89871f643e58001000e19cc0d983030ead0ad6607891681fb0f9430480fd09861a6a131c2b9056a098c747448382ae07ca131c2630cf205f424180cf0aae154c055826302fa120c2b5869f013207b41f283a101d60e341e9810902063f622b5c2d501320f941d0803901d6015c51d842d028e04222a9c17d0906033c13186790aa6155e5b782e08aa7120c03e8263015605f4241809903da0b5406783e5074200e40758073030e04241ed81031f2e3f6460843df883e0f7a261c7a309dd120e055856f04c50e7e0ff869c8677072431a8c0e8393011405f417d83920e7c2a9833b02fa3e2424182a3057a350c5cd84c289070cec24144c38c6e19c42ea85cd0d02130c32b439f86760e7c2a2833b073e120e6b282a71a6e11b45c9439f867643242a98653073e43a424182a31a7d0e7e2b5839e8aa7157c19d81c91f12154c15182bd1a8619c42ea863708da36542b7839d1b0e45fc7c884311af5154e19d81c91f1235941538d370ce2175431b846d1ac6157c2a9839d1abe45fc7c884311ab5154e19d81c91f123594153856f1a6d0e7e1cf82a3057631fa0b9c17302da07ca0e4c48305460cec0e490e91a7d072619d81c88907358419dc0ab04c643a415c82b51d1d098e15082b51bc505f62ab82b90af2157c2a9846d02fa098c05590e90c6e19c4740839d0baa3a247c88e7709060cec527457d8c022cfa2bcc553015615be01c882c8ad72cfc7c4455f936201f486445538aa6155e0be8d608aa705f41508de28a9f2e1c32b417d85460ad40be8d3e8a83031c05f435d88620d720bec5410cf20a64873801b219205f434f87730fe61a742e5865100020a04275825882fb15048748679057605f415a8bf30d3a18043048c8d0e7a32422a2c2bd1b1d0cee04c8297074200e4033838d06760c540154541857a0ad46c7417d8a820ad415182bd057634d46ab90e9190102ae055817c84db10a40f9426781fe00aa131c54104ce098c1368d2b03c2358a2a0cd4b05420ae415b8dd31c5643a465540bb85ce14f405d453f93be3bb229ec1471e9107be0a183de83bf077c0f780ec8627028418945398206055a29bd15113f914a63c7878d1df5149e89e85e28a47087418983d30a3b040c0f941538e42054a184c3090b2d14660a183d681273b9470d8dfd1d06024c7694517830e00aa286c20100ca0fcc0f980cb01d204a40e0450b824604bc1db4503840e033c0f942098412052c0ba405b80be016c0f941f58fde2d6c7ae81f4890b1f64316839d084902d605a848481c302d40704109816a042206ec0b501b9081605a8204845302d41144283816a0a0a00cc0b50031059605a816489ff02d449b44fd816a227a208c0b5082113ee05a8804818f02d406344f1816a1b62277c0b50da513b605a886e89d702d443d416f816a05ba26dc0b51831135e05a86da87df02d41f74105816a0412264c0b51f65131e05a8fdc898b02d463544c3816a1d321efc0b507bd12fe05a8f6281f702d407d44bd816a1f8a0f9c0b503e512e620f875888e702d42398424882b0ebc1878954816b02d461d846f0979078602b8279209102d661d87cd09721f6c60684c5182a1d5462d85a30b3e2df46008c1d185e120c25f80b517223e9413d86c109862cba05ac1e118ae303401f84c5182a316c20a860b080610ac5fd80b516d912fe25f8b56898b317c61d845b185e30d423a8b56897312e460644bf8b3e168c23a845d18be2df461744bd96ae167c2d18457167112ee2e78658897307846108c5688ab2fc422a44a9805e212224ac5dd0b9e1a720f0c1e1172e1252253c60b0d3912960088ba2892b167c2d18fa318be11f45ab448b8fb21f2c35886ad05de1d620ebcc65048a075c115822d07960fb42284485807242a2177c70b0df60f32108c21101110b9e00b891f05de0b9a240c7210eb1007e10e8219003d0b9e173895288e701845f0446d814a1a0c14d40d981b200aa0c2c387207904b62be8185025911ae89e822288b3182c7a544538fb21f2c3ab40e18c52204200cc01901c103f600c80fc8607006418144518032430a226c0191111112e00c859c888b006437c44438032228221bc0190ee9063600c818c885b00643f644298032422220fc0190e3d106e00c88348833006425c4417803216521c6c0190719104e00c908e8627006418940c980320322205c0190a4d0fee00c890a87eb006488e43f38032447a066c01901990fc600c91128253006409443ef8032396a1f6c0191f8d0fae00c8f8a87cf006468243df80323eda1eec0191f1d08c600c823087b7006479b41478032051a1ecc0190d450f4e00c8f2e8057006401543cd803217a20aec15d054232820aecd3d054a3222069c8df02ba1d0c069425f9892029a039c01900e6097c076435b85aa166a154c21d04320aa206bc37f01ad00de01b835a8797053446743c5987a005a1d9c0990765056e356815a8097012c3ff43b780320b2400b902283ef07dc24043ab8a0a1aaa1d3c5ab11910e8e35388ea8743251c028c05112ed0e760688f4e855725dc2588970825b080409681c280a30ba400b401f9252403c49c401792b20e7400b8c2907460e9c2538926802f256400b8c29123d005e028893b12b21b7c3ec86fd12be)) (q (ReplayFast.packedGroup 6 0x303c12482450faa0fbc1e9815f224e0d420d1c0fd1e5503be07e80ef1e55057e189851c81df03bc0af41918b661c020afc2c9002e167c82040ef81d603f41828067019e096c164801707ca00d404c83b307de0f4c077810502be06440de8bfd10a235bc15c86dd10662d920afc09900e2030a089c2c9002e0ebc14982ef06a103f615b815f05760a04123824504920b2400b84c3022610ac01a80fd1ea607740f581a30a1605d20d1c2c9002e130c7a981dd085600d424f83b10fee068a07ec2c9002e19e416980fd04120c9417f42098f8a020c7a2803b1a81057e15d8281048a09241198113056e057c03a823302be0b2400b84c308561a7c01a87a907ca1e8425e83d5059e0c947a983b103ca07ac1db850b041244ac397432587a21ea41f280ab05a63d140b7802309fe1e4217fc2c9002e0f9433c80ab05a6433407e816f0b9e0d4420a832100463d120afc4870b5614dc0af42b7894e0aec1408249048e044c34f82c9002e130c01a87a907ca1e8425e9041019e07fc07e835f07a23f3c067842b217a0954242857110ae0adc66a8ccb085e33a216ac85b056e36345ed8d6c85770e4c16a41a38ffa16da0afc37d0346442c09f8a051389044e0af860b0226454a131c0e505b9070633c83cc8227057c30582bb067600fc1648017006a15e417f82810492044c131875b1f8a3d4c3838325065e0d1c0f281dd038213461df83d6822700d40af860b05760cec16480170af20bfc632807f0a6e2cfc08942ff84ea0c8c34f89a105ba2d7c07242bb894e057e0af86c305fe0b2400b80cf03fe134414084c304920aea268c2750a890bfe0af82ff0d850ec67f58b2502b90bfe0af800705fe0a04123824918ca0b2400b83e5006a033c0ff904100f203f42e1835f1aa60adc659435f81d607b41f7841506a10bfe13a82210d850aee07e875a82bf057c1c980350d3e1eb43ad415f85aa01f4036807f05760a04124824502bd07ee17f8c8b054a34fa0afc0070592005c2d58537022619e416980fd0466121c1be910b10da23f443888250e3204fc003803503f619b40af8351082a455c28d415f821e04d4268815e83f70d7c0b384d103f60f544e4437d936a0bd456d42d5800e09d416e80e5006a0ebc13a89a1011d0aee03e80770592005c15d8393098608fa15dc07700fa001c11f42638592005c1f2867905aa16b2055c3b101423d1201ac2bb074202ac1318035057a02ac01a826307ca00f443e9015189e0314067824f0326140c2e680011ea6028414e818708590af601e80c500021144170801d1fc90aee01a90c8854718d4170425386fe27ea0d9c6af07da154414e409d95b60ba455b403581562f0c04e80350b46027415e80350b8105960f1838d02c9027601a837d0b1200d4151837d057500d604e80351361027604e8585006a098c05585bb22fe37842ec84330ef2171a04ec035136216141318511013a177403380ab04f608b412981b3000e098c28885dd073a2e1c7c845dd8d2a1a94743842f1ce1160e2c189128b0b00d44d88585013a0af4151803504c602ac2dd8e0d1bc210cc3bc8dee8b77019c1d080990ce20a5c340838d0bb9161601a90e904c6144404e82a3015608ac11686350aca1a7c2ea86770cea0e7439c8f910b0a40fc2b885ba8b0b030c04b85848b771d7c6ff41b3890a040460881b3073a3e422cecdd51bb610cc6eb409d806a098c8bf40358156098c3bc80ab0b76177c1d0822d0af20b8416e809d0b3a00d43a045df874208b42bc822104562f3c22845c3984627c22cec3a1015608b42bc822b0b76170a1bec0ab045a2cfa131c2630b3a4322131c0ab04c616746cc80cf05c200041be459d81562f0c2f180ab045608b42ce826300fa26c41d085790742177c09284508bcb441410945e380fa178c4d8453b8a76389a2f1c0ab0456098c03e91048bbf0e84170845103ba43ca2eec41722220a5a2eccde5054e3a522cec0ab178616722e3cddf054e39ba2cec55f0bb2098c2e3807d0b9216741d081d700fe14dc5bf871b218202ac46f8f870e810aee15d8ca28bb302ac11582630742171c2af85d18986170e170845103ca0b742e180e5062a2d7a261c6b3098517267a190e48b8f09ec05545c5874207940ee841b037d170e30690cc84c716ec1318d98856718bc15945c1857633ca2decb7f1f0d16ee13880aa8b3b167415e82bb196d16b61ef869a8b57265417a89fc8a6f14dc17a847e8b3b32ac15f8e2a8b13378c1528cbe8b07162429b426384c602ac03e837d0b96412a131c2630156160c2ce85a3997e0afc747458380fa010c0678233042a0e842c145858b0a0ba42d145858b0a28922d1cabb0786286a2c4cbf305d21622276c233042a07cc1ed84ec8b3f00042bc459d8c1a0e7a131c2630abd166e489858d0a6d16567308e5d09ee341a2c6c2e91e4e2b242c4c37f156d16161e483c316423f4c573426384c60aec15e80ab019e1614675825504e2001487581828b0b033c119821501560e8402182710b074054075837d0b9a0004607842d20820f6c5d08581830e07ca2bcc00714860fb2131c0ab0c1a01f41be417d84ae10a41ed81f28213007421640ab84c602ac0be81090a8a213218cc63505b9070e0f281dd03850426055817d0632303c48b8c0f007210b41f280eb208207b4084818702063f6434f456b836a) (ReplayFast.packedGroup 6 0xa5c170405b8c4e016c0be42b983f6014400e82970072002a14bc0010d6d07ee02890c883eb000c25e411381d203ec1e9409d877e1ddc169405180f20074089809d00fa09fc00e8bc305721804028803503f619e48668c37083e1ea43ac40e1840a1a7204ec113003a18041cf801d0226180401a891304fe01f403880eb0d3e1ff43d487a10b6e027401a87ad0f521d648a0872307a20f5414b835e813b038400e863317e613ec0fa83e301390ae600e82b58c02153a113cbc31e55044e08981199e562f0c00e4113803a00d45e1827904fe019c07580e902320f945cc8221027a0fbc00386b302250466075807d003a2f0c113917f02320384255853e844f01f48bf801d04fe09e45e18007044e23fc20686710c4a26cc46482a4854f06dc1b242a5892e12b458042a18ce226ca14bc61521de0f5c0ab8721031d09363ec87cb0eb108be22682350209089e00e800711fe08843388583054106463e882c082cb051c2c040ab81d203ac01c83f3016e0ad200ec0ab003a432205dcb350175057e01c89a30f8a089c24f40ab803a084c0b280ab003a00d4033815f0eb60d141408f2b03f60df43d487ad03210656102869a82cb02ac12680eb023205920c8d02b0eae1c8c12c416582be02ac01a875b068a3d5c0af8b63003a09341408165052d057e1c980aa81c32c641748ac4815700d411782a5068a02ac0708191163e057c17882bf067506461b6801d22fe06440ca42a581560384795422f8156038416b41918c762fca055c01d015601e410940ab85722d8c126819100ce038401a82a504e20cac11682a7003a00d41e8914b07aa02a400381d101561dc416a859b045e2f8a16ac3cb06e2110c160c68505750ae601a8337054b09340c880e1054a0a9e075909a854b007401a83d122960a5e4d982eb045d093600e8212844f231c2644191832200d4113827b00ce0384195824d01e203ac03383d7054a0eba126c21701d200e4054829707c60064126429786da00748bf89130b3616343bc822f0b3a0a9c728424d806a0f5c12680aa8323089c033801d006a026414b8191082d089e0708227003a2d8c140899f02cb08cc10a80e901d600e40b2867101320b02113c0e1006a0c8c11382eb13660ae41eb80f1045f0db400e822e85730384175897701d602a401a83cf049a02ac1c683bf054b1f1c2dc40ab803a02aa126c77d1b01089e00e80350436026414b83d303230f3c30a40e1803a084c1b6868d06da00740c880350d3e1ea48bf87a10f622d8c0708079044e09c4306832b07a241ac126801d05ea160c15d86770561093600384bd06e2160c5a582a51751089e03382810466085400384bd06da007414084c704b2089c16a419186da007401a869f00ce01e445580e107a241ac0fd40ab849a02aa070c035003a0ae434f87b10f521e841b6917f0a2201c40338079000e0f5481a839d0762160c1f180e103210ec60e780e117a22f742198c08857300d434f87b10f52409c3d0806706da01e4455801d22fe14440548071000e0f5419c9035046a0e74070870085430ae46ee82a11aad0ae615c8b58875f0cac1df818b030e105a1bec60921990db600e855e85af0b5c01a435f818e030a19dccf10e7a33d2175c9b30f0a1af436082a11c190b062ea84ec849b00d41e082e9049a2fcc562882b158509361748a1a815700d41e0906f17e5007600e80ab0592005c332904117321f643e587d3000e1acc35784c507120bbc3ab401180360042055c01d049a199406788b3015509a61348f64849b0264055824d003a199406782eb0069093604c801d0cca02ac05c82c9002e080c1f280cf006a06a40f983db1f2e175416040ab803a02ac12680050cca033c12a90eb0306237c2d28fbf0e81064e3918389020103963f984ea815700d4055801d07ca1a7c1e88665167e050c19d85cb0326039219dc03507a23d140098fd70046006c7e780ab0f421ec42a383d50f5a1ea433c82c9002e0f940a180e5097a131c12b836d05661cb415d872706a2182c271851506c1064e0c98502864b001421f4109898e095a008c01102110c4e2d087290799094e1a3854c81df2b641298b1a803b03bc00e82c9002e09c42cf82dc85a71dec1e64211808620b200ec2d301de0b2400b8035068608b42bc8337068a075c00e83d504e20b8411085c903ba07ac0ba8210860b13c4167c10509bd08463ad853702bf32cc15f8e58803b00d407783370592005c116857904560d0c0af827108a20b84110801d03ba07ac0ba821082bf0b2400b803501de0cdc0eb8345045a15e4115832b06860b4c138807d00fe43044d0845105c2057c0f5810d060a0b3c3ad84870a6e446c375866d09a614045ec8826859f06f416743058eb60b2400b8451218214dc41683050cda134c5ec85a6860b165415f8cb918e613dc65a42ff89f213dc75942f59bb20a9465940e181c21092169c0ef0592005c01e827104f6174215dc72b0e4e0f3215ac14703e50a4e2b782dc834706342a340ef81de068a11fc4b1052503f6222864481df03bc07e82b50072424411f42b78cfe12f215ac0ef007209d488242938966274207ec0fd1e56001c07782b48413147c336415f93920bd459040ef834603bc03e815f0412449c3ad420980fa09d4110800122a5057e07580ef00ce01f406782c9002e0f9400382212082)))) (q (q (q (ReplayFast.packedGroup 6 0x8de206842117de18b41ba41db87b214e20c3c6b501b60b8a0bec2bb06e105de33e8681097d053607d852482330ee41dd82910a2d02d63548abe81033f3c7aa4057921a05dc02b4069896a127202bc8e91d7611d4667401388de0a32006c1e303b5002e0058013049e28ea005c003078a004c05a83c100d2003402b800b0ea2004c040864b05de046400680570822050e1b48136823300e401581fd02d1002e1e08069002600347d38119026e00e41b4800b03c1046602b83c100d2004c040800d0c9600e405b817d026d015e0098057016b03ac1b64057802600340a6808109ba105c02b86032002050a02bc05702f102060f280e90169015e0068013029a13747d3803900ae0da40f08119010105361f2816882870f6c0b44119819e0064005c0cf05ae030c00581e306ce0dac04c87d3028604641a6400d8782003409bc1690213039c1104107826e01ce00180fa801b08dc009803900ae020407480eb226600348488fc5020e44c416f8fe100e6303c2ea8103053a061c1dd801300720f3c0054107846e015c006909122663f1408487f3002600e404080e9029a1d6c21f8fbf01d6086400c84110056025c04c80c702320dac7a0834a801b004c01c8057010208dc0a6843f1f7e03a4075913304320fc489882df1fc2041c04c85d500560a74081818701860f3c006414d81d203ac02b913300723a843ca82c306ce0534848807285871e5410c80c703e60b0c015400d801a0d4a11bc23702f10a5e1f1810321a508de0008013078203a40758069064a00e47df816901ce0a5c607855707323c9c11b8a4087330f141e3839883231f640c8410781d203ac1f283ef06ed040e081810681c3038434f43f184320f1e1b382d687830db4009431b8ee6136a0c9cf230636064c22f8cae873f1824102879b0d350dde16f8b9886c71fcc3ab42b78cf60ada07ec67b0d6203f20bfc17f06c50d6e01f893085ab039c14142bd8be6219a159cead07823b520ffcb7522d61ac41ce410989d604220d0c7050eb5021e07f853480b71a7c3f980e10ea9004e0d0801300b6021c07381ff208205a2127c16901ce00420ffc43108d906860d085a68377339476984671dd10686009805b0c160e7c0b4401380b600fc00941939e4632b202dc24f034205a4127808900b6064c1bb87408327093c02d8089000a0d6c21d405b849e022406781bb00b60f1c0ff82e120820e9434f819305a906ee127805b0376039c841808902f205a462781ff208200ec34e83f10539068601e8c4f0d8a0af202dc24f0112016c002844c80b7016c1c4824f01121a7c0a181690112088416a904080b71d14127808921060e64073816902f20684008904103fe31a402d82b28343039c0d0816888a7000454143c78ce616fc0a183c708a511463f987b6849f093c0028665089b039c0b4843b887641020ddc001052e06ea21dd0eb058d093e3328001049e1a7c073816903fe08841d2869d0b963f840c9829700610fce3f984b887e318240b143c188c633a2127c24f000a0fc421f4363918612f2127c00501ce05a4332817920820e6412788c9087e3e7c16342b38d3e0f8c159836287031c8c1c0401380260f0407383f2886717542e6865a886343ac46f40f386aa03cc1a842bd857a05a2134c61b04d110be249842d8fb210a63e986e30815105e2eb84ba882b139c78142538ac6094a1f9c42d05c90b567f08c110fe60b521f8c0e707120da4332822102d108de11b8c7a87cf102c24943db87da0b821b1c36301c318243d180e085bf44cc02b9131019e0b7a1e0c0151fd1076e0ed81be83af0e140eb425f8196097a00dc09500350bc621d82f0877f1b7c22843b3872e0f9a1d8c3e50a0500de0008036875f10ec312439798520b9a149c2330525006e00d84fc87031d241f840e78002039a1bece331002390a009c0131f290db601c8ba301010d7e3b78eb719e611bc7764297852e28da1a2cf831c92115c728433b9d663ae427b8d0c8177142c05d4337963a15b4583432b88c23912083c10703e50c8e1d080cc822f045c6778ee908de3aca18cc3d90a610c4e21b905885fb07ec49f42fb8ace158458642f58932103a178c1e1081a1892175c2cb05f90ba618984bc85af0f8c076801906bd0b5684184c50ee63d12169c003097d0b060928133005504be097812300550afe08284e08573061c1fa429795220e044f04293842a131a0b2c0391476059401541c5874207140e3803b0851029e0f180a707b50a3622b8ce0844f132424141fb940e0bec74d84311d69021e01f8086822706dc089414781f6041428d411987ae0c3c1df4113865a1342028c147005603ec0ba40358f0215ea00ec0eb022500060008d99003a00d402882790c02046418c415f85ba084a08cc0350afa007205dc1eb0519016e0508e12806b00d40008664806b046401a801d0002014402d815f072e09e47a180390175057e08c8035003a016c32a800100a20f940af405b823200040038051003a09e414940518426000600e80510002016c8644001803a000411341b381420a7202dc1ff074900060fd80cf07ca01441e2801d006a0a5c10180b7035202e402d82e1173200040d94297852e07ec02883c5007201a488790411732000400386b307da319c12b429783f6033c1f28051078a007401a82b9040602dc0d480b900b6) (ReplayFast.packedGroup 6 0x175c0a1814a82c701ec41741598b160dd402b414988d23b520a3c5db0ba6196a040c081030d050e00f820707f60afa077c60f118103161038256803f058c10382df02860f8c0a480c700ca01bc03c807b01d2056432f801f042e00ac0778103018a075419f814683ab0dcc137836e82b305241f1838f0552014200fc2df01d2050c0a4820707c6031c1c3806f00ca0f8c1038051043201e41ab820702b20a5c0ea801f07e9050e03c814302620e2416f80e900f601e403283a1040e05b41cd809901de0ae4612439b80f2058c002807b00f20ddc1764399800a075449f438985be01e41038175028a0f141c0c07907ea02641c0437f9a7a0b2c6964005800a07ea17ec1d505f90dbe1b783730c5e412a16fc2df040e1e4a0b4c07902d10b7e1c3807902da0dfc1d0807902da062c16f43378fa21f1c1cf40a38146150c22a425785f205d20b1c07b0ef2095c19b813106a2454c2e78079040e06140ba81450642058c1c0c37702d10d9e2f985ef0bda365a0afc15f15510cf634f8495167e0d9a12bc07900f601941c391530b96095c19e437f876205a219ec079026d0b7e09b82b980f244c47f082df076217540d9418b83160ae219bc07b0c1e454a086c1eb021a0352198caaf1566279487a8a78811f039c332807704ea084c0a082e1077e079418a808e85f7008c267831885471eac15142eb848a4302174c2fb066d0ace0b8800a85471ec4034401380260aca143c00309dd09be3ec8f5284cf0a4c12c41d983b228bc518855b1459004e009837e846317cc5318648845f19543ad420f9f1a0f1a0ecc5690781075e1c4838083830e5c1ed417b872e075a0b2c3850731047610e82668233086c0e040ef87c20592053c029045d00661f1801881270004175406d862e0462034c06900fe1992034c66500da0474198833d012601a462380010182159433b82310b2e14ca034c06d023a024c060860d06622cfc2b28677067a08ac5df84950d3e0b9c20b8127081601a407780a702f6030429b843681df2efc173869f082e125433b806d024e102c03480c1167e40940d8820f01de0a1a0bdc0a70b2e392a053c0a71eee0dbc13986e8812718341988b3f0aca19dc115869f092a0b9c81f8135024a1e5c2058fb100d20004049411d80da00ec34f811d00da0a8c22083610fea16e40ee81d90ac619045af827520ca084a08ec2a3018201b424a869f05ce04740d8817b0c16012462385090d3a2cfc093867708160004034826f0b2e0a1c1938092850f32c472084671c9909be06082e7070a029c55a821282f7047412d842b02f5047615180c104b601b424a842b17f60004218826f1d520a1c08e42a384b601b434f842b207e04d462382a302f7000421882e902f50a8e0368135188e04cc34f903f04b6125421583ab000209be21885e702f508c630682a30425083e053837282bf157450a414181ce098c10940e38cf2152c83540878a5607ca036c665046201b4306826f0c6a2cfc0af406d8d3e01b43fa8231070a2efc24a82e7010e182c59f8417080e109c1de81d90b71021e1a9869f00da0e6c21a845680db08c424a806d0c162cfc043826f0765021e036860b0d3a19dc59f80010862038c109406d84621254036860d04de2cfc1d9406d84620e1424a869f06a609d40368077042643040348087041e19b2043c141010e0faa22fcbcf01824204190445da182084a226c0e702bd08c61aa8745177e0b9c34f83550c1a08c41a7822b089a1fd426a839b080e115e2518552889b0d543068b3f092a11341aa860d167e115c03484cd090d115e7f58212889b09cc1d9c3b3042510ee7a98212886f3904718846319610a8e122836f03d60a8a1cdc7f50aee0e6a112c22508d910c621884b1096626b2218c9ab096a2aba1dcc7c907710d9e1de832081df03bc23f8367096610c42b48ce6883b14ec20e443188fe02bc1b343c18ae60f02213c01500921482210cf4f091e1ac4213440b81aa102c7a7402f8a5a14bc3e48896805b00bc0168033191100be67c802f18e9105e3fa823109a90c76257831c81c70b240714415802a2352208c00302090eee1c983ba87e30354249418d831a0dc20bdc17b1b050f9606a8443091d0f1e17386c708850c7e03e807b00150b6e1d9831f05b50f062ae8b3285b70edc16d431d939a12d425889ca84873fac4288242847f01cc2924069847e01a20dfc1e503ba06fa06cc3b71ea5027e04f8a7e80d301a44e7849b13a1035606a80d882f705ec75443118f960c720d8c7c90621069e0d881a703e50a0e311828286ff3a9422e8cd085d33ba477784f31d510a5614a82e909e60dfa174c4151d71052e0a585310f921f443ec82e887770e5400543b98fa21f643ee82e8830f43ac750818687330e1c005437f89d23ac21bac8a70b160ac20d6c0c1026606b42a040dd836a06ac06e40c5802a008c60980c486e310dc2a4432b98fa0caa1b6c9ab015e28521b5c0010b2d0da67338e7908c23a221b3ca1d13b60dfc51340a783d6029a192c32506ce11e423d8e5c86cf32dc23b8cb4868b284c05789a486570d9c1a2847706550d9e71c8e5d08be39221a2ce3508ca38ba192ce391c6a11f465642d7869a2dec1aa42c3868a38e43b18e3085771eac34f4047808e3f5a14ec4691c810a3680d824f8fea1a7a11bc063046d05de10d817705dd)) (q (ReplayFast.packedGroup 6 0x3ac07480a9001e366c002800b00f21944326802504f209f413f8017046a0d4402b8103012e026c04c801b004e04da00dc35111da09340e986850d3e039419e4017813a005c002800b00e2074c07480eb013a45040a6850501f6019c1f7801b00820e841a6844303462e7a020c005001603ac07480fb00ce0cb407c8157044e031c051801d0bc20c2a00dc1d3081a1c84410818f03c6006c089834c80370cb439c9156802f450418f81530002001407480eb029a1394005806701f6043c0cf8071063e005c10e811d0886025c00d837100a20194094813902c201bc2d44017800203ac07480fb000a002c03383ef0e62096c07c8157018e007400b837f0082090204ec31f0ab1015e07580e9015208d42918350808317f4111884111ce1bc489b86c91c31008e002800b00f209f413f8023016e03ac07480a900ce01c400281d700ae01040d4823506a207cc10e81da80af0e841aa834d01fe0f4a011c0790e9e1d2c007831f004a156407480b701d602a4002800b0ca2193413e827f013a0f4c0928235020605fc1a581bd0339003e002800b00f21944033827d00e2034400780a901d6015c3a580f3004600a40538319075e1bec1f340f380f2003c002800b04fe03cc1e9848b112903ce03c80050016194413e809c814b005c10d859305d2073204ec5e104361a744cf894680af0014005827f00f2003c02b807100ce02741d0802a813b093444a4057800a002c13e80d100ce003c07580230152029c03c80710ca200a402b88c9029e0eba02bc7d9083210a2007c005001601e413f81df001e015c1268005001601e400780290046009446483af0312027426c814e813b0e7406880ed0406112c223815880af00a43a5874f00ae0e7427782b70895015e014848a801f0014005827f04fa009403c864d0ca209e486080f307a6056c22580f502120bbc002800b07a6056c20f806700e20c7c06880ed04060be46248005001e0f5c18b8777013a0d44052825303361082007c0d101da080c6248489001e097c224858f00ad0426002800b07a6056c0ef83df0606093207ac15b074903ce10d82ab02ba251a078c01f00a204540324079800a002c13c8109063e23fc1d28c15004a0014005827904fa01e40668559133e11b407a8740819b0a842d24079863e23fc002800b04fe30541d2835f051e03ac0748005063e0094260800b04f2019c038827f0252165c14b82f108860f9417a8a84809f187c02740258f32009412a80cb182a0334002800b04fe09e4033827d00e20c7c47f84c100560f2c0658b99000a09741d2830905850096002800b04f2033413f820b063e18cc07480f10922025c04d80b7182a00941b289010f32406c34f87c70f9e000408981f3028a2a0c14f8139081a01e2012c79901e6180c0788097041603a4002800b04fa0c7c2488c15015208d40f98139016e026c012827904fe18cc47f83a500020514206817d15060cbc18780798b3201941b48ae900f240c45444145800a0512079d09d000a002c13f827d01e2026c05b8c150d3e03cc3cc8001028b165c16140f1800a002c03880f101850336002800b04f203346438220819b033418f86710f3223fa066c31f0f32197c26080cd004623fc1058fbd0535033603880cd07a6026412a414384ea0aca017c3cd06362e82009c02f04ea11741c887c514fe0c741c9838506f200043618487066218ec009402f87220e4c1c282750d3e00bc3fa82d50b6100be24a8bbf0e5e11743ec869f177e1f1420a8a7f1f220a2c3fa8441045200ba062c0490241020604080c481eb034486080f4826f146c00f412980022a32090c605080503d604c89d6818b2a642588a9681572c8c1e48a26810b33a40a48ef6810312ac2568aae80c301840ab407b800a282a03cca8514420f0c571406f8ad2057a032c00114250146000800513c1013e165804f07d1007e0008a86800b001403c8215046604da002c0050256020403d800500a202dc05c801f0a7a01e40a34051803e081c03c807b028e019404080ed000a081c0f580cb025205d200fc005003e01e403d808100a202ac8528219042e0e62028c08100f601e40378065000a007c103808502d6048402881c50a1a06942ed82190ba6085c5dc847307fe0bf2042c20704ae02060028081074202aa040c16d02e200141038387072a43b403c82b902f1014619181a680971f2c3e987b4800b000c02580cf040e01bc03282c9002e00140b8808100a100160258005019e0b2400b807900f6197c103806f00ca072c062808500a10316002807900f6197c10381cb00960b2400b843302da0ec40c581b306ed012e062816b028601ec0028079028e01bc103804b07ea03340a540c5828600140f0807b00f2197c07a8147040e05d40a28381018a050e0b18004809705141624005840e019400280cf00de012c164801700a201ec0a1816b0297006c0764143800a081c03280cf00de012c164801700a201e40c28085819e0ddc07681fd05222e82040c38302dd001603d801f214a01e4002814a809701ec03c801f040e05c40b68143070e05a416480cf0762005c0c58081010a07ec02583ff0b9617342e7860f1fc206cc17183ad0a320d4a0a1c16d070e052c16480cf0762005c0c58143060e052e03c807b05d9050e15c813c810b01ec7c885cb00f62dd47c880850baa) (ReplayFast.packedGroup 6 0xf5401a801d0b2e015402183410386012c09e8212809709d4021c0210e0e0004006859700aa012c022803507aa1bfc00e805700860caa02bc59700ae04cc195405786962f3c19040558096008401a83a90652015a025c04500421c4478c4045806a0f5483e80210e221c1c00681c71e4a00041a0833502660dcc2cb8407064900d600e80350096084c022874080970d6c0104035803a00843ce800d01ce15fc3d28bcf006a084c0d581b501b6090c175815f010e018201ac0210e2200745e784a501ce1e943ce81f5050e15fc00682e71f4615bc84081910d0a05b41dc8149014500361ea80c9025600d401087af001a06fc03540358072007405f8095105a05aa010c0b9006a02741ea88790622008411680231e3e0152010c021013a00d41ea8311036242c443c80c9003a0b9c1aa834d083604943b682e108a2091c16080690f8900d60738045003a02741ea802105ce012c1aa805f037204ac3f987a7217200042cb803480bf0d541a6841b026605840a982e11ea6017c12280408097011400e809d07aa161c7c3804b045a1d042e28055967e3d4a025c043179e008c10883b700963d4a022c57f175a3fac069402187aa00840228055038e06fc00e816b175a169a022c02100aa071c2c380cd013a007403480b5208e004a010c05507aa04e404e8385003a01f402280cb015a008203ec01d00fa03bc2c3866c81df01f402a801d041101f602a83d5027202741c2801d09ca032c08a805507aa01f409c40cb808a20b47b9845e80fb03ec013405580aa01f404e801d04ea0f543dd804b0afe032c81285cd0b4e084c428891c8197084c16e90c1058d02e600e821280ab05c400e80cb011e027405c805521a903361c9809c819704d462340b98726023c07c82b5002502b6077849508bd0276332801d813a080c00e80ed01960344056857f089e0bca056c203003a02b4076409d84060074076801700e20c7c04e80ad87aa3c7a04ec587080101f60db80ac803b03a4101801700ce0c7c03e80b701720e840a784230826007400783d51222161c20081fb08a501f604e801700fa05d42f085d3042e0e5c34e80cd128d0276101903f013a04dc00b807d0b5e05d60bb81a9037a019c06880b70172080c1e9814f08221084471817482ef019c06880b70172080c1d0801d0826053c48884210afe05d679983a70baa45aa09bd03f0305027607680d10139045619d8115026e34720abcce90d7633aa051c1570145056e3018635177e056c1698b8282e71fdc240416f90fa09c400b40e18d3e03841b1414782123bda03ac3cf1fa101ae00282e700ea01ac0a3416d8526099c1e683ed0d0905ae073843a82d309240a44003800605ca0b1c00305a1021e0018086816b000c05a40a38006028a017c003005d004e001801282c3000c0d3415f800615aa0aec00302ed040e001810282b7000c19b405b8006016a070c00301c10566001816e82a7000c26b414f80060f720a6c003060904de27a81368297279c31d89e4829320dc0e0414780060804136414580060e8400e80e901d60f4c08181388277000c300874f0e9619341028303032904e61a98113069d04de2798d22823b0354247411586760bfc27a8f0c822709ec005800504f61992087c0170cc9042676d845b1dd5041604c880881f7161c2bf84a280f701ec00289e8803b000c00e40f9800606b200ac01505f503d618f81fe81e7000c1f74079807e01e2077c0dd105903960078be881bb0c7c34680050d3e03740058275044a039487482f281cb001400582750619037606e800f0eb62cfc10d80ef01ca0e3400b40ef8c1a0c7c00780050cf20a647a2908302760dac01840e5967e183424a8bbf0d3e003c06e800500160144038806718820f44020825881bb182459f40c784762dfc20240bb807231f205ac6010302195c1418c10815b06e43dd40a98a2603ba053c5f30002298c0f44087810e12f2052c597032500d601a8e51053a32c2051c4a501ba030204dc275001501e602c8439010501be00082bd03d101b605d82e080cb00043608a9880af38cc7a38e5880a30a04005404185ae0d3418a83b507d500a646683fe804b1834012863504c50096012822b0cc900963068b3f05b5008e30683971f4a010c34f802303da19e404c877307a2009418680be804b091c124806d0799008e021860d055e2f3c31a80d8803719dc49a4017800a002a007c00500160c7c03880790ca2100c002800b04fa09e4012800f002e18cc00d868700462e64014831f0ab205745464029863e15640ae8a830052057400289e1015a0e8c05a402982ba2a3a011c01b000a002c03c801703be1944326821b02321c740f786f480370d7c00bc079002e008c07580e9000a1c3411f8079002e1c3437d8707004603ac07480a9001e366c002800b0ca21934012806704fa08d400d8105059e138441081e30742110c189401b800a002c13e80a9046a03a403c8651002e1c343a7874b004603ac007864d004a019c038827f063e006c014810305de0d2c15b818d179615640ce401b863e001400580790c9a003c00b815300461944012806700820874221801a80830014005827d015208d403c8279002e1c34383802301d60094033807104fe03e40ab80c7014a00aa00dc707000a002c0338071063e08740c6858f03b2156477440178046))) (q (q (ReplayFast.packedGroup 6 0x124404040378006003c02080370002001434f909d0095001e001800700c901061288e36806f09940a3400784720c7c00780070a220a940a34007801e07ea001c633006e01040fd8003006e01042158007073a3e445df80010b32103a003c03b0006087c3198037008203ac02383bb000d011e033842b039e0a0407a8063073a3d540aa80f68007010421580390005010603280c0806f013c01b80c1063e000435d8a98806f00e42158037000743947c68083012a025c0018030806f10ac893804f008200ec02380df04b600e401b827508b63b0c6df86bb012611946fe8ee9013204140a2404788563d842e985cb0c66011c7c8404f8c66014c21c8f610b96174c7c88047009e00c2029c04101820c7c11c85111d9a0c7c2888eed063e0d72020c04101820c7c2888edc809f439403c8095012e000a020c6330082013c8728079012a025c0018e42809f10e47b085cb1f22174c023c39d00a6001a020c039221e00ec01c80c101860c7c6fc8239011a0ab402086b90b322a62020c25b1c8237dc76082750cd2013c6dd403b802e0302008c69f008e0034109803b01ce004406c86c7024e043c226824504923fac0b5806f0002027c62380410026023c02b40418c821c1c3d580a480230034109810f01ce00ec33c90b30d3a12541d2860b0e2205ec00980110081004e047801280df084c08780e700760e84091850b01b20efc123812f01420562023c21301ce00ec306804702462cfc06c40478c1a2cfc02381130061011e023800102260d24109844d215e09cc3ad859680a7191435686b1088a452201fc0011521009e08780270726121a013c0010252043c1c8838500c2014c06b8a8e803b019400e800d019e039c1108005021e10ac01f820b00de0dec038809b214a041c383802680df039c0878005023600042cb8221013600c201fc01d001a00fc07382210466043c08d8005001e026c0cf88f10002165c030813f02ce207c436910b1566022c55840618002278200ec00501ce088404d810f00c2000400e811b125600c200ec06101ce0884087811b003a0014000800f063e026c4f1814b0b2e01ec72f4061800a00044f0800501ce088404d8061001e2dfa030c10f01ce08841239041019e0184037820301e603b2037c10f019e018400f803f027e00141cb800114260d84037820b151e0c7c5468a83096e07da037c07307a50186030806580020c7c5414061803e0004215806101020fe48528ea880c310ac852810f0726007c1fc810f01ce08841249041003a0004013815d05ee2a3a013c01f0fee082c07380cf02e605340134053800229ca01fc00101ce043c08d8a72806b269425a8a8e80670004549400b800a002c03388aa8013002460a807d00660c7c1428e83000202f2019ce8300120a94229400980c20e84004843d087200cc2498035000d00ce004843d0066044c2de803f074203540308009087a0c7c21c80330226014c032850702160d3a032c033022607940308009087a0c7c21c83a1007e014c875810d06661072029d0eb0a261d6c20e403380120c7c21c803300fe43ac1724035891e03f42494033801200d46848439063e10f4215803f1d063a346b08e730066186c037825b1fe6098201ac061001210e41d0803f00a6144c21e83fd0a1203542178035063e01f409a8327041e0192029c12700c100d6246811d01fe10b2004c053012200247b0860505110026029889500c200fc1d091530b9a027402c803500560f640e480d1073a03ac004409d8742123446483f11e66083c09684148123449c029c77900a63a0c043c0010101014e8a9860f00c200fc043850f06aa024400290290f960e440294091801609d41c5845c810f01f40438e8b08e23a3a043ce891d0a11f465e407d8d1a3a0c18f802f00d700042184061a14a10e42158fc9007e3a34739861b1d06101c309806080cb00c47468d6104d615d2030cd611d1a0544053405f863e454a025c1650776012c02f831f13c62a5c53a8a9b01ae2a6202fc04b011e1b0a025c42b01ca012c04487c5122e004a025c16500020de40258a8c80af16d41c98b8280ab02bc0588a128097001453989e101222a3a022c3d301d2040a018c031008a38ca018c03122a6000402580370862392a025c02f1cb200dc725845b009602ec721404587ee00dc725837d08de02ec6594037863e00dc72b8e4b00620114032404b8b223962022c04522a638ca022ce4b1eea00de01b8c151c6500de00780451b42043c12d827d1aa600dc41d8f3f0426368416490c105b2366c71e404584f2043a01ad1530b9645aa017c28d011e00bc01a875b051a1a7c3fa80230b6100d601a869e808702ac54840358fea1eac2d8402f8c02093c80d8b3f005e093c80d80230caa043a017c5b703ba05aa011c2a30d3d0086779878b1de9007606e9040801b0274010801d001a1eac3d6802f0692071c0118212805f00d4021802f003a05aa021c035004200343d687ab003a07ac07c81c2806b0074010800d0f561eb478f816b004200343d687ab038e0cd400680210c121eb43cd87a3003a0b9c1d480e3006a07d437f83ec806b19e430487d90da205a408c402f8042003430487a3003a0b9c87481ed0cf20ea436b8119005e09245e4400d80421c4c01a80e7003a0f5483e800d070a42c4109400d801a00843838001008a) (ReplayFast.packedGroup 5 0x26089800302de00040738a8f00da2982001c31f0005001e34f806b005e1104823400583f610fc2294003803a00045478003002e003c00284530012001c009800b0136055c3c28393009e00fc41d863b1e9a3bdc6e08085049611b46ff400788a6000c003800980022a3c25b84a102520e2c013400780022a3c00b8071001e114c00381fb1dd618ec063803e800f00c4204800500022a3c00780071f2208dc3168597020230440e84007800e00140008a8f0006312417c800f08a60e2c0b18129033e079c68a804101e22dfc0104007800a00045478003002e312417c800f08a600241fb81fb00621024003838b02c604a40cf81e703a20104010820d00b5001e0008f9100c608dc028859706920052001c3a100022a3c087845300e2019c00780e90006003434f80b7003200cc25680070d1e387c77b863b007e0e4c0638f2703f645ec53983591b85000e007810f00ce01c4073845301862254001868d177e10940fd400380022a3c22984ad001e0e8408780670c2a110c023800300e2051c76b863b007e031c0cb82f680070de4009800b0006361a010ca83151a29ac354804d007d0056326875a8013015c7548037002a0024062802500a500560548013023e143c27285091d06031401280011dde008400a83671b063b942938222802b3614024801508d5012677c8ef111963b9a010c529004100260878009002609dc021c0010095002602484010152012402f80010152143c0328131026a00244f380431ff200c449581b10331015e754803700ae01bc05483391dde047c272850f0a123ba477286c900ca01cc2888eed03e223e442283431dde3bb42fa8d830002088a039ceef1dca1b246728001068612a46c140658e620192037cea9006e015c21e802508720d1c7758ec30c36360c215806f000208c2037c1430999019626686050f85017e090875a80af3aa41a18c150672014e140810e809f39546268ef6804b184c02f8213182a184c0888001004a012e0e88a8e804f000454240138026009c18f800500261a34000804a8027013c34f903f051a030430586010026043a027c28d167e05ac34f87f5212900e60278039001e043c13c85e4809f013c00782e7021e09fc02986550ca2056c02b8c1505e5015e33b83f322a9014e60a800f009e045c01180b4809f30541af404780820422022c4e5059a0a52020c6bb00022a3a01dc0c10561001e003801680170c7c005403784b6043a015c055135e02cc4cc40158bfa17e477d4003807240d4001400781d6087402240038182000c01d8039001e0c7c033800701ea121401b851108023d840a385cb0ba63e4400a802b0002)) (q (ReplayFast.packedGroup 3 0xb41344007800e0aec34f8005021e01fc000800d142604a42aa8060800f0d1c00840058d3e00340028087056a0054000845319ca2a3c11e802a800b004c0878009000e03843908b61000a182c0d0802880131fcc087800d00261a1c319802f0c02193404386351ef200540008a8f19ca1204509801900aa01740fc85690602003a003c0090501000e0018006806b000c01d401180060042015c003005500ce00180348047000c011402f874204ea013c003028100860018430803b000c034401980060db200bc0030689005600180c0801f000c4d44009807a000c004808300b2022413e8453004a07ea005c0030425) (q (ReplayFast.packedGroup 2 0xc467280350056006c7bc84ca80071a7c0068007000a000c22c8015004606ea003c10f000e0014009822f0e0a1a7a003c01f021e00140098007045e01dc03f801d00620024011810f0002045402282a7035e01d4013800b048a165a004c013006210ac1fb80032156305421c80251b0601bc77584cb1d86) (ReplayFast.packedGroup 1 0x72010c001869f207e00540008033002e3392001c69f001a000c00380050046000401080150026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30453 : (runProg 6 (evenMask 217) (s30453,get4 s30453 0) p30453).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h44 h68 h86 h88 h90 h96 h102 h104 h108 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30453 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3320,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z785 79),(R (R Z5011 u32 32) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1760 u102 102),(R Z6542 u104 104),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2568 113),(R Z7472 u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u68 Z188 68),Z3601,(R u68 Z188 68),(R u68 Z188 68)⟩,⟨(R Z1018 u88 88),(R (R Z5360 u86 86) u120 120),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u38 Z1950 38),Z6905,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u113 Z2744 113),Z7710,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3861,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u24 Z1208 24) u32 32),(R (R (R Z5729 u32 32) u96 96) u120 120),(R (R u24 Z1208 24) u32 32),(R (R u24 Z1208 24) u32 32)⟩,⟨Z2167,Z7078,Z2167,Z2167⟩,⟨(R u90 Z3001 90),(R (R Z7835 u44 44) u108 108),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4552 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1414,Z6198,Z1414,Z1414⟩,⟨Z2386,Z7270,Z2386,Z2386⟩,Z3182⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3434,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z885 u26 26),(R (R Z5140 u32 32) u96 96),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1812,Z6590,Z1812,Z1812⟩,⟨(R u113 Z2621 113),(R (R Z7624 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3680,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1077 24),(R Z5396 u86 86),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2036,(R Z6939 u104 104),Z2036,Z2036⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7741 u104 104),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z486,(R (R Z4008 u32 32) u96 96),Z486,Z486⟩,⟨Z1287,(R (R (R Z5751 u32 32) u96 96) u120 120),Z1287,Z1287⟩,⟨Z2189,(R (R Z7165 u44 44) u108 108),Z2189,Z2189⟩,(R u127 Z3050 127)⟩,⟨⟨Z697,(R Z4781 u120 120),Z697,Z697⟩,⟨Z1454,Z6232,Z1454,Z1454⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7338 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3212⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3493,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z940,(R (R Z5205 u86 86) u120 120),Z940,Z940⟩,⟨Z1871,(R Z6648 u104 104),Z1871,Z1871⟩,⟨Z2667,(R Z7660 u104 104),Z2667,Z2667⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3735,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1093,(R (R Z5457 u32 32) u96 96),Z1093,Z1093⟩,⟨Z2084,Z6988,Z2084,Z2084⟩,⟨(R u24 Z2878 24),(R Z7769 u104 104),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4242 u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1330 90),Z6032,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2326,Z7199,Z2326,Z2326⟩,(R Z3092 u44 44)⟩,⟨⟨Z719,(R (R Z4854 u32 32) u96 96),Z719,Z719⟩,⟨Z1500,Z6414,Z1500,Z1500⟩,⟨(R u49 Z2514 49),(R Z7380 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3234 63)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3553,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z974,(R Z5304 u120 120),Z974,Z974⟩,⟨(R u38 Z1930 38),(R (R Z6686 u44 44) u108 108),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2699 u120 120),Z7687,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u24 Z363 24),Z3800,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R Z1180 u88 88),(R Z5635 u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2134,Z7013,Z2134,Z2134⟩,⟨(R u113 Z2958 113),Z7813,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R (R Z4472 u32 32) u96 96),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1367,Z6130,Z1367,Z1367⟩,⟨(R u38 Z2359 38),(R (R Z7243 u44 44) u108 108),(R u38 Z2359 38),(R u38 Z2359 38)⟩,(R u63 Z3125 63)⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4941 u32 32) u86 86) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6488,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2536 113),(R Z7437 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3326,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z791 79),(R Z5054 u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1765,(R (R Z6550 u44 44) u108 108),Z1765,Z1765⟩,⟨(R u113 Z2572 113),(R (R Z7481 u44 44) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u68 Z192 68),Z3632,(R u68 Z192 68),(R u68 Z192 68)⟩,⟨Z1044,(R (R (R Z5367 u32 32) u86 86) u96 96),Z1044,Z1044⟩,⟨Z2002,(R Z6910 u104 104),Z2002,Z2002⟩,⟨(R u38 Z2756 38),(R Z7716 u104 104),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u65 Z450 65),Z3873,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1257 u26 26),(R (R (R Z5735 u32 32) u96 96) u120 120),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2171,(R (R Z7123 u44 44) u108 108),Z2171,Z2171⟩,⟨Z3005,(R (R Z7843 u44 44) u108 108),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z657 79),(R Z4638 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1424 90),Z6212,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2395 u102 102),(R (R Z7278 u44 44) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3194⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3451,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z889 u26 26),(R (R Z5147 u32 32) u96 96),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1817,Z6606,Z1817,Z1817⟩,⟨(R u113 Z2632 113),Z7640,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z247,Z3697,Z247,Z247⟩,⟨Z1081,(R Z5408 u86 86),Z1081,Z1081⟩,⟨Z2040,(R (R Z6966 u44 44) u108 108),Z2040,Z2040⟩,⟨(R u63 Z2815 63),(R (R (R Z7749 u44 44) u104 104) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z496,Z4054,Z496,Z496⟩,⟨(R u90 Z1318 90),(R Z5783 u120 120),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2230,Z7176,Z2230,Z2230⟩,(R u127 Z3061 127)⟩,⟨⟨Z705,(R Z4791 u86 86),Z705,Z705⟩,⟨Z1466,Z6302,Z1466,Z1466⟩,⟨(R Z2476 u44 44),(R Z7346 u104 104),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3218⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3500,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z950,(R (R Z5236 u32 32) u96 96),Z950,Z950⟩,⟨Z1912,Z6658,Z1912,Z1912⟩,⟨Z2671,Z7665,Z2671,Z2671⟩⟩,⟨⟨(R u15 Z320 15),Z3758,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1129,(R (R Z5462 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2109,Z6993,Z2109,Z2109⟩,⟨(R u49 Z2920 49),Z7785,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z544 79),(R (R (R Z4271 u32 32) u86 86) u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1334 90),Z6050,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2347,Z7225,Z2347,Z2347⟩,(R Z3097 u44 44)⟩,⟨⟨Z723,(R (R Z4858 u32 32) u96 96),Z723,Z723⟩,⟨Z1520,Z6442,Z1520,Z1520⟩,⟨(R u49 Z2524 49),(R (R Z7388 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3249 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3560,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u24 Z983 24),(R Z5315 u86 86),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u38 Z1934 38),Z6702,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2707 49),(R (R Z7692 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u68 Z380 68),Z3826,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u24 Z1186 24),(R (R Z5661 u32 32) u96 96),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2142,(R Z7019 u104 104),Z2142,Z2142⟩,⟨Z2976,(R (R (R Z7823 u44 44) u104 104) u108 108),Z2976,Z2976⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R (R Z4524 u32 32) u96 96),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1376,(R Z6144 u104 104),Z1376,Z1376⟩,⟨(R u38 Z2363 38),Z7249,(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u63 Z3136 63)⟩,⟨⟨(R u79 Z750 79),(R Z4951 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6504,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2540 113),(R Z7446 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3395,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5076 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1774,Z6558,Z1774,Z1774⟩,⟨(R u113 Z2576 113),(R (R Z7583 u44 44) u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3641,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1063,(R (R (R Z5371 u32 32) u86 86) u96 96),Z1063,Z1063⟩,⟨(R Z2027 u104 104),Z6916,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2768,(R (R Z7726 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨Z463,Z3879,Z463,Z463⟩,⟨(R u90 Z1264 90),(R (R (R Z5740 u32 32) u96 96) u120 120),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2181,Z7143,Z2181,Z2181⟩,⟨(R u90 Z3009 90),(R (R Z7847 u44 44) u108 108),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z671,(R Z4710 u120 120),Z671,Z671⟩,⟨(R u90 Z1434 90),(R (R Z6216 u44 44) u108 108),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R Z2399 u102 102),(R (R Z7286 u44 44) u108 108),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3198⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3458,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z913 u86 86),Z5189,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1824,Z6622,Z1824,Z1824⟩,⟨(R u113 Z2636 113),(R Z7645 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3708,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1085,(R Z5413 u86 86),Z1085,Z1085⟩,⟨(R u38 Z2044 38),(R Z6975 u104 104),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z2849 127),(R (R Z7754 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4080 u32 32) u96 96),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1322 90),Z5864,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2238 u108 108),Z7185,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3071⟩,⟨⟨Z710,(R (R Z4802 u32 32) u96 96),Z710,Z710⟩,⟨Z1481,(R Z6322 u104 104),Z1481,Z1481⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z7355 u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3223⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3519,(R Z113 u4 4),(R Z113 u4 4)⟩,⟨Z964,(R (R Z5261 u32 32) u96 96),Z964,Z964⟩,⟨(R Z1920 u102 102),Z6668,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2688,(R Z7671 u104 104),Z2688,Z2688⟩⟩,⟨⟨(R u79 Z335 79),Z3762,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1155,Z5591,Z1155,Z1155⟩,⟨Z2115,Z6998,Z2115,Z2115⟩,⟨(R u113 Z2940 113),Z7796,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4292 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1338 90),Z6070,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2351,(R Z7231 u104 104),Z2351,Z2351⟩,Z3112⟩,⟨⟨(R u15 Z731 15),(R Z4880 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u90 Z1533 90),(R Z6466 u104 104),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2528 113),Z7395,(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3253 127)⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3578,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R u68 Z999 68),(R (R Z5324 u86 86) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u38 Z1938 38),Z6886,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u49 Z2719 49),(R Z7698 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3831,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u24 Z1194 24),(R (R Z5712 u32 32) u96 96),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2146,(R (R Z7028 u44 44) u108 108),Z2146,Z2146⟩,⟨(R Z2989 u26 26),(R Z7827 u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u68 Z605 68),(R (R Z4538 u32 32) u96 96),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1389,Z6156,Z1389,Z1389⟩,⟨Z2367,Z7254,Z2367,Z2367⟩,(R u127 Z3153 127)⟩,⟨⟨(R u79 Z755 79),(R (R Z5002 u32 32) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6522,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2544 49),Z7452,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5090,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1796,Z6568,Z1796,Z1796⟩,⟨(R u49 Z2595 49),(R Z7612 u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3654,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1071 u86 86),(R (R Z5379 u86 86) u120 120),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u38 Z2032 38),Z6930,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7734 u104 104),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R Z482 u26 26),Z3883,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1271 90),(R (R (R Z5747 u32 32) u96 96) u120 120),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2185 u108 108),(R Z7156 u104 104),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u63 Z3025 63)⟩,⟨⟨Z693,Z4766,Z693,Z693⟩,⟨(R Z1445 u96 96),Z6225,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7305,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3203⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3467,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z935,(R Z5198 u86 86),Z935,Z935⟩,⟨(R u68 Z1848 68),(R (R (R Z6634 u44 44) u104 104) u108 108),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2658,Z7650,Z2658,Z2658⟩⟩,⟨⟨Z284,Z3719,Z284,Z284⟩,⟨(R u24 Z1089 24),Z5436,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2048,Z6981,Z2048,Z2048⟩,⟨Z2871,(R (R Z7762 u44 44) u108 108),Z2871,Z2871⟩⟩,⟨⟨Z512,Z4202,Z512,Z512⟩,⟨(R u90 Z1326 90),(R Z5870 u120 120),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2303,Z7192,Z2303,Z2303⟩,Z3082⟩,⟨⟨Z715,(R (R Z4849 u32 32) u96 96),Z715,Z715⟩,⟨Z1495,Z6342,Z1495,Z1495⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z7363 u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3227⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3545,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z969,(R (R (R Z5265 u32 32) u96 96) u120 120),Z969,Z969⟩,⟨(R u38 Z1926 38),(R (R Z6678 u44 44) u108 108),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R Z2695 u120 120),(R (R Z7680 u44 44) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u79 Z344 79),Z3774,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1174,(R (R Z5604 u32 32) u96 96),Z1174,Z1174⟩,⟨Z2125,Z7006,Z2125,Z2125⟩,⟨(R u113 Z2952 113),(R (R Z7808 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z565,(R (R Z4326 u32 32) u96 96),Z565,Z565⟩,⟨Z1343,Z6094,Z1343,Z1343⟩,⟨Z2355,Z7238,Z2355,Z2355⟩,(R Z3120 u108 108)⟩,⟨⟨(R u79 Z742 79),(R Z4901 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1553,Z6478,Z1553,Z1553⟩,⟨(R u113 Z2532 113),(R (R Z7429 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3587,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u68 Z1006 68),(R (R Z5349 u86 86) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u38 Z1942 38),Z6898,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2733 113),(R Z7705 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3849,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R u24 Z1203 24) u32 32),(R (R Z5716 u32 32) u96 96),(R (R u24 Z1203 24) u32 32),(R (R u24 Z1203 24) u32 32)⟩,⟨Z2156,(R Z7046 u104 104),Z2156,Z2156⟩,⟨Z2994,(R Z7831 u104 104),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4543 u32 32) u96 96) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1394,Z6174,Z1394,Z1394⟩,⟨Z2378,Z7262,Z2378,Z2378⟩,(R u127 Z3164 127)⟩,⟨⟨(R u15 Z762 15),(R (R Z5007 u32 32) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1723 38),Z6528,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2548 49),(R (R Z7463 u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R (R Z3316 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3322,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),(R Z5018 u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1761 u102 102),(R Z6544 u104 104),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2569 113),(R Z7473 u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u68 Z189 68),Z3602,(R u68 Z189 68),(R u68 Z189 68)⟩,⟨Z1023,(R (R (R Z5363 u32 32) u86 86) u96 96),Z1023,Z1023⟩,⟨Z1978,Z6906,Z1978,Z1978⟩,⟨(R u113 Z2745 113),(R (R (R Z7713 u44 44) u104 104) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3863,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1235,(R (R Z5730 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2168,(R (R Z7102 u44 44) u108 108),Z2168,Z2168⟩,⟨Z3002,(R (R Z7836 u44 44) u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z647 79),Z4574,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1415 u26 26) u32 32),Z6202,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2387,(R (R (R Z7273 u44 44) u104 104) u108 108),Z2387,Z2387⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3436,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z886 u26 26),(R (R Z5144 u32 32) u96 96),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1813,Z6594,Z1813,Z1813⟩,⟨(R u113 Z2622 113),(R (R Z7626 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3683,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1078 24),(R (R Z5400 u86 86) u120 120),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2037,(R (R Z6941 u44 44) u108 108),Z2037,Z2037⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R Z7743 u44 44) u108 108),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u90 Z488 90),Z4018,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1315 90),(R (R Z5752 u32 32) u96 96),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2211 u44 44),(R (R Z7166 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u127 Z3051 127)⟩,⟨⟨Z702,(R Z4784 u86 86),Z702,Z702⟩,⟨Z1455,(R (R Z6274 u44 44) u108 108),Z1455,Z1455⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7340,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3214⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3495,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z941,(R Z5206 u86 86),Z941,Z941⟩,⟨(R u38 Z1873 38),(R Z6650 u104 104),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2668,(R (R Z7662 u44 44) u108 108),Z2668,Z2668⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3739,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1094,(R (R Z5459 u32 32) u96 96),Z1094,Z1094⟩,⟨Z2096,Z6989,Z2096,Z2096⟩,⟨Z2880,(R (R (R Z7777 u44 44) u104 104) u108 108),Z2880,Z2880⟩⟩,⟨⟨(R u15 Z531 15),(R Z4264 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1331 90),Z6034,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2339,Z7200,Z2339,Z2339⟩,(R Z3094 u44 44)⟩,⟨⟨Z720,(R (R Z4855 u32 32) u96 96),Z720,Z720⟩,⟨Z1508,Z6428,Z1508,Z1508⟩,⟨(R u49 Z2515 49),(R Z7381 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3237 63)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3555,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z975 24),(R Z5307 u120 120),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u38 Z1931 38),(R (R Z6688 u44 44) u108 108),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2700,Z7688,Z2700,Z2700⟩⟩,⟨⟨(R u24 Z369 24),Z3811,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1181,(R (R Z5655 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2135,Z7014,Z2135,Z2135⟩,⟨Z2961,Z7815,Z2961,Z2961⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4514 u32 32) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1369,Z6138,Z1369,Z1369⟩,⟨Z2360,Z7245,Z2360,Z2360⟩,(R u63 Z3126 63)⟩,⟨⟨(R u79 Z747 79),(R Z4942 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6490,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),(R (R Z7439 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3328,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z793 79),(R Z5055 u120 120),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1770,(R (R Z6551 u44 44) u108 108),Z1770,Z1770⟩,⟨(R u113 Z2573 113),(R (R Z7482 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u68 Z193 68),Z3633,(R u68 Z193 68),(R u68 Z193 68)⟩,⟨Z1045,(R (R (R Z5368 u32 32) u86 86) u96 96),Z1045,Z1045⟩,⟨Z2016,(R (R Z6912 u44 44) u108 108),Z2016,Z2016⟩,⟨(R u38 Z2761 38),(R (R Z7723 u44 44) u108 108),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u65 Z452 65),Z3874,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1259 u26 26),(R (R Z5736 u32 32) u96 96),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2172,Z7126,Z2172,Z2172⟩,⟨(R u90 Z3006 90),(R (R Z7844 u44 44) u108 108),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4664 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1428,(R (R Z6213 u44 44) u108 108),Z1428,Z1428⟩,⟨(R Z2396 u102 102),(R (R Z7283 u44 44) u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3195⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3452,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z904 90),Z5177,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1818,Z6608,Z1818,Z1818⟩,⟨(R u113 Z2633 113),Z7641,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z259,Z3703,Z259,Z259⟩,⟨Z1082,(R (R Z5409 u86 86) u120 120),Z1082,Z1082⟩,⟨(R u38 Z2041 38),Z6971,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u63 Z2826 63),(R Z7750 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4058 u86 86),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1319 90),(R Z5832 u120 120),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2235,Z7177,Z2235,Z2235⟩,(R u127 Z3062 127)⟩,⟨⟨Z706,(R Z4795 u86 86),Z706,Z706⟩,⟨Z1470,Z6306,Z1470,Z1470⟩,⟨(R Z2477 u44 44),(R (R Z7348 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3220⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3501,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z951,(R (R Z5247 u32 32) u96 96),Z951,Z951⟩,⟨Z1913,Z6660,Z1913,Z1913⟩,⟨Z2681,(R (R (R Z7668 u44 44) u104 104) u108 108),Z2681,Z2681⟩⟩,⟨⟨(R u79 Z328 79),Z3759,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1130 24),(R (R Z5463 u32 32) u96 96),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2110,(R Z6994 u104 104),Z2110,Z2110⟩,⟨(R u49 Z2921 49),(R (R Z7788 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z545 79),(R (R (R Z4272 u32 32) u86 86) u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1335 90),Z6054,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2348,Z7227,Z2348,Z2348⟩,Z3099⟩,⟨⟨(R u15 Z726 15),Z4864,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1521 u26 26) u32 32),Z6450,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R u113 Z2525 113),(R (R Z7389 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3250 127)⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3561,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z985,(R (R (R Z5316 u32 32) u86 86) u96 96),Z985,Z985⟩,⟨(R u38 Z1935 38),Z6706,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u49 Z2713 49),Z7693,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u68 Z390 68),Z3828,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨(R u24 Z1188 24),(R (R Z5709 u32 32) u96 96),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2143,(R Z7020 u104 104),Z2143,Z2143⟩,⟨Z2977,(R (R (R Z7824 u44 44) u104 104) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u68 Z593 68),(R (R Z4528 u32 32) u96 96),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1381,(R (R Z6150 u44 44) u108 108),Z1381,Z1381⟩,⟨Z2364,(R Z7250 u104 104),Z2364,Z2364⟩,(R u63 Z3140 63)⟩,⟨⟨(R u79 Z751 79),(R (R Z4955 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6512,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2541,(R (R Z7448 u44 44) u108 108),Z2541,Z2541⟩,(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3412,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5077 u32 32) u86 86) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1782,Z6562,Z1782,Z1782⟩,⟨(R u113 Z2577 113),Z7586,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3642,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1064,(R (R (R Z5372 u32 32) u86 86) u96 96),Z1064,Z1064⟩,⟨(R Z2028 u104 104),(R Z6925 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u38 Z2769 38),Z7728,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨Z470,Z3880,Z470,Z470⟩,⟨(R u90 Z1265 90),(R (R Z5741 u32 32) u96 96),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2182,Z7150,Z2182,Z2182⟩,⟨(R u90 Z3010 90),(R (R Z7848 u44 44) u108 108),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z682,(R Z4728 u120 120),Z682,Z682⟩,⟨(R u90 Z1435 90),Z6218,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R Z2400 u102 102),Z7288,(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3199⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3460,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z917,(R Z5193 u86 86),Z917,Z917⟩,⟨Z1830,Z6624,Z1830,Z1830⟩,⟨Z2647,(R (R Z7647 u44 44) u108 108),Z2647,Z2647⟩⟩,⟨⟨(R u38 Z267 38),Z3710,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1086,(R (R Z5415 u86 86) u120 120),Z1086,Z1086⟩,⟨(R u38 Z2045 38),(R (R Z6977 u44 44) u108 108),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z2850 127),(R (R Z7759 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4148 u32 32) u96 96),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1323 90),Z5865,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2240 u108 108),Z7186,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3073⟩,⟨⟨Z711,(R Z4810 u120 120),Z711,Z711⟩,⟨Z1482,Z6326,Z1482,Z1482⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z7357 u44 44) u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3224⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3521,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z965,(R (R Z5262 u32 32) u96 96),Z965,Z965⟩,⟨(R Z1922 u102 102),Z6670,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2689,(R (R Z7673 u44 44) u108 108),Z2689,Z2689⟩⟩,⟨⟨(R u79 Z340 79),Z3763,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1167,(R (R Z5598 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2116,Z6999,Z2116,Z2116⟩,⟨(R u113 Z2943 113),(R (R (R Z7798 u44 44) u104 104) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4302 u86 86) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1339 90),Z6078,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2352,(R (R Z7233 u44 44) u108 108),Z2352,Z2352⟩,Z3115⟩,⟨⟨(R u15 Z732 15),Z4881,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1536,Z6472,Z1536,Z1536⟩,⟨(R u113 Z2529 113),Z7423,(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3579,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1000,(R (R (R Z5341 u32 32) u86 86) u96 96),Z1000,Z1000⟩,⟨(R u38 Z1939 38),Z6889,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2727 113),(R (R Z7700 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3842,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u24 Z1195 24),(R (R Z5713 u32 32) u96 96),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2153,(R (R Z7029 u44 44) u108 108),Z2153,Z2153⟩,⟨(R Z2990 u26 26),(R Z7828 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u68 Z608 68),(R (R Z4540 u32 32) u96 96),(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1390,Z6158,Z1390,Z1390⟩,⟨(R u38 Z2368 38),Z7255,(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u79 Z757 79),(R (R Z5004 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6525,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2545 49),(R Z7454 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3418,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5091 u32 32) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1797,(R (R Z6582 u44 44) u108 108),Z1797,Z1797⟩,⟨(R u49 Z2597 49),(R (R (R Z7613 u44 44) u104 104) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3658,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1072 u86 86),(R Z5380 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u38 Z2033 38),Z6934,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R (R Z2801 u86 86) u120 120),(R (R Z7736 u44 44) u108 108),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R Z483 u26 26),Z3885,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1273,(R (R Z5748 u32 32) u96 96),Z1273,Z1273⟩,⟨(R Z2186 u108 108),(R (R Z7158 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u63 Z3037 63)⟩,⟨⟨Z694,(R Z4768 u86 86),Z694,Z694⟩,⟨Z1447,Z6226,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7332,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3208⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3488,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z937,(R Z5200 u86 86),Z937,Z937⟩,⟨(R u68 Z1854 68),(R (R (R Z6636 u44 44) u104 104) u108 108),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2664,(R Z7653 u104 104),Z2664,Z2664⟩⟩,⟨⟨(R Z294 u86 86),Z3721,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u24 Z1090 24),(R (R Z5443 u32 32) u96 96),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2049,Z6982,Z2049,Z2049⟩,⟨(R u24 Z2872 24),Z7764,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4210 u32 32) u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1327 90),(R Z5872 u120 120),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2315,Z7193,Z2315,Z2315⟩,Z3084⟩,⟨⟨Z716,(R (R Z4851 u32 32) u96 96),Z716,Z716⟩,⟨Z1496,Z6346,Z1496,Z1496⟩,⟨(R u49 Z2509 49),(R Z7370 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3228⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3546,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z970,(R (R Z5266 u32 32) u96 96),Z970,Z970⟩,⟨(R u38 Z1927 38),(R (R Z6680 u44 44) u108 108),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R Z2696 u120 120),(R (R Z7681 u44 44) u108 108),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u79 Z346 79),Z3793,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1176 u88 88),(R (R (R Z5605 u32 32) u96 96) u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2130,Z7007,Z2130,Z2130⟩,⟨(R u113 Z2953 113),(R (R Z7809 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z568,(R (R Z4328 u32 32) u96 96),Z568,Z568⟩,⟨Z1356,Z6098,Z1356,Z1356⟩,⟨(R u38 Z2356 38),Z7239,(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R Z3121 u108 108)⟩,⟨⟨(R u79 Z743 79),(R (R Z4910 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6480,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),Z7431,(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3258 127)⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3589,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u68 Z1010 68),(R Z5350 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u38 Z1943 38),Z6899,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2738 113),(R (R Z7707 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3854,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u24 Z1204 24) u32 32),(R (R Z5725 u32 32) u96 96),(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨(R Z2157 u44 44),(R (R Z7048 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u90 Z2995 90),(R Z7832 u104 104),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4544 u32 32) u96 96) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1402,Z6182,Z1402,Z1402⟩,⟨Z2380,Z7263,Z2380,Z2380⟩,(R u127 Z3165 127)⟩,⟨⟨(R u15 Z763 15),(R (R Z5008 u32 32) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1736,Z6530,Z1736,Z1736⟩,⟨(R u49 Z2549 49),Z7466,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3323,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z788 79),(R Z5033 u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1762,Z6546,Z1762,Z1762⟩,⟨(R u113 Z2570 113),(R (R Z7479 u44 44) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u68 Z190 68),Z3613,(R u68 Z190 68),(R u68 Z190 68)⟩,⟨Z1025,(R (R (R Z5365 u32 32) u86 86) u96 96),Z1025,Z1025⟩,⟨Z1998,Z6907,Z1998,Z1998⟩,⟨Z2750,(R Z7714 u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z447 65),Z3866,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1247,(R (R Z5732 u32 32) u96 96),Z1247,Z1247⟩,⟨Z2169,(R (R Z7113 u44 44) u108 108),Z2169,Z2169⟩,⟨Z3003,Z7839,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z648 79),(R Z4578 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1422 90),Z6204,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2390,(R Z7275 u104 104),Z2390,Z2390⟩,Z3184⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3437,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z887,(R (R (R Z5145 u32 32) u96 96) u120 120),Z887,Z887⟩,⟨Z1814,Z6596,Z1814,Z1814⟩,⟨(R u113 Z2623 113),Z7630,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3684,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1079 24),(R Z5401 u86 86),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2038,Z6942,Z2038,Z2038⟩,⟨Z2806,Z7745,Z2806,Z2806⟩⟩,⟨⟨(R u90 Z491 90),Z4034,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1316 90),Z5764,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2212 u44 44),Z7168,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3056 127)⟩,⟨⟨Z703,(R (R (R Z4788 u32 32) u86 86) u96 96),Z703,Z703⟩,⟨Z1456,(R (R Z6276 u44 44) u108 108),Z1456,Z1456⟩,⟨Z2454,Z7341,Z2454,Z2454⟩,Z3215⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3496,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z948,(R (R Z5211 u32 32) u96 96),Z948,Z948⟩,⟨(R u38 Z1879 38),(R (R Z6654 u44 44) u108 108),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2669,Z7663,Z2669,Z2669⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3741,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1095,(R (R Z5460 u32 32) u96 96),Z1095,Z1095⟩,⟨Z2107,Z6990,Z2107,Z2107⟩,⟨Z2912,(R Z7779 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R Z4269 u32 32) u86 86) u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1332 90),Z6036,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2344,Z7201,Z2344,Z2344⟩,(R Z3095 u44 44)⟩,⟨⟨Z721,(R (R (R Z4856 u32 32) u96 96) u120 120),Z721,Z721⟩,⟨Z1509,(R (R Z6430 u44 44) u108 108),Z1509,Z1509⟩,⟨(R u49 Z2516 49),(R Z7382 u104 104),(R u49 Z2516 49),(R u49 Z2516 49)⟩,(R u63 Z3247 63)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3557,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u24 Z977 24),(R Z5310 u120 120),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u38 Z1932 38),Z6696,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2705 49),Z7689,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u24 Z373 24),Z3813,(R u24 Z373 24),(R u24 Z373 24)⟩,⟨(R u24 Z1183 24),(R (R Z5659 u32 32) u96 96),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2136,(R (R (R Z7017 u44 44) u104 104) u108 108),Z2136,Z2136⟩,⟨Z2965,(R (R (R Z7818 u44 44) u104 104) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R (R Z4516 u32 32) u96 96),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1370,Z6140,Z1370,Z1370⟩,⟨Z2361,Z7246,Z2361,Z2361⟩,(R u63 Z3127 63)⟩,⟨⟨(R u79 Z748 79),(R (R Z4949 u86 86) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6494,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2538 113),Z7441,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3264⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3343,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z810 u96 96),(R (R Z5062 u32 32) u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1771,(R (R Z6552 u44 44) u108 108),Z1771,Z1771⟩,⟨(R u113 Z2574 113),Z7486,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z194,Z3637,Z194,Z194⟩,⟨Z1046,(R (R (R Z5369 u32 32) u86 86) u96 96),Z1046,Z1046⟩,⟨(R Z2024 u104 104),Z6914,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u38 Z2765 38),(R (R Z7724 u44 44) u108 108),(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨Z455,Z3875,Z455,Z455⟩,⟨(R Z1260 u26 26),(R (R Z5737 u32 32) u96 96),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2179,(R (R Z7132 u44 44) u108 108),Z2179,Z2179⟩,⟨(R u90 Z3007 90),(R (R Z7845 u44 44) u108 108),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4684 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1429,(R (R Z6214 u44 44) u108 108),Z1429,Z1429⟩,⟨Z2397,(R (R Z7284 u44 44) u108 108),Z2397,Z2397⟩,Z3196⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3454,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z905 90),Z5183,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1819,(R (R Z6610 u44 44) u108 108),Z1819,Z1819⟩,⟨(R u113 Z2634 113),Z7643,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z261,Z3704,Z261,Z261⟩,⟨Z1083,(R Z5411 u86 86),Z1083,Z1083⟩,⟨(R u38 Z2042 38),Z6972,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u127 Z2846 127),(R Z7751 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z498,(R Z4060 u86 86),Z498,Z498⟩,⟨(R u90 Z1320 90),Z5833,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2236 u108 108),(R Z7181 u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3063 127)⟩,⟨⟨Z708,(R (R Z4796 u86 86) u120 120),Z708,Z708⟩,⟨Z1471,Z6308,Z1471,Z1471⟩,⟨Z2478,Z7350,Z2478,Z2478⟩,Z3221⟩⟩,⟨⟨⟨Z88,Z3505,Z88,Z88⟩,⟨Z960,(R (R Z5258 u32 32) u96 96),Z960,Z960⟩,⟨(R Z1918 u102 102),Z6662,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2682,(R Z7669 u104 104),Z2682,Z2682⟩⟩,⟨⟨(R u79 Z331 79),Z3760,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1135 24),(R Z5506 u120 120),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2112,(R (R Z6996 u44 44) u108 108),Z2112,Z2112⟩,⟨(R u49 Z2930 49),(R (R Z7789 u44 44) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4282 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1336 90),Z6058,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2349,Z7228,Z2349,Z2349⟩,Z3106⟩,⟨⟨(R u15 Z727 15),(R Z4865 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1526 u26 26) u32 32),Z6454,(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨(R u113 Z2526 113),(R (R Z7390 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3251 127)⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3572,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R u24 Z988 24),(R Z5320 u86 86),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u38 Z1936 38),Z6710,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u49 Z2717 49),Z7694,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3829,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u24 Z1189 24),(R (R Z5710 u32 32) u96 96),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2144,(R Z7021 u104 104),Z2144,Z2144⟩,⟨Z2979,(R (R (R Z7825 u44 44) u104 104) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u68 Z599 68),(R (R Z4530 u32 32) u96 96),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨Z1382,(R (R Z6152 u44 44) u108 108),Z1382,Z1382⟩,⟨(R u38 Z2365 38),(R (R Z7252 u44 44) u108 108),(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u79 Z752 79),(R (R Z4980 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6514 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2542 49),Z7450,(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3413,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5084 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1783,Z6564,Z1783,Z1783⟩,⟨Z2593,(R (R Z7592 u44 44) u108 108),Z2593,Z2593⟩⟩,⟨⟨(R u65 Z221 65),Z3649,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1065,(R Z5374 u86 86),Z1065,Z1065⟩,⟨Z2029,(R (R Z6927 u44 44) u108 108),Z2029,Z2029⟩,⟨(R u38 Z2773 38),Z7730,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z472,Z3881,Z472,Z472⟩,⟨(R u90 Z1267 90),(R (R Z5743 u32 32) u96 96),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2183 u108 108),(R (R (R Z7153 u44 44) u104 104) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3012,Z7851,Z3012,Z3012⟩⟩,⟨⟨Z688,(R (R Z4740 u32 32) u96 96),Z688,Z688⟩,⟨(R u90 Z1436 90),Z6220,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7290,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3200⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3462,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z922,(R Z5195 u86 86),Z922,Z922⟩,⟨(R (R Z1843 u4 4) u44 44),Z6626,(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨Z2652,Z7648,Z2652,Z2652⟩⟩,⟨⟨Z268,Z3716,Z268,Z268⟩,⟨(R u24 Z1087 24),(R (R Z5416 u86 86) u120 120),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u38 Z2046 38),Z6978,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z2852 127),(R (R Z7760 u44 44) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4190 u86 86),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1324 90),(R Z5867 u120 120),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2241,Z7190,Z2241,Z2241⟩,Z3075⟩,⟨⟨Z712,(R (R Z4827 u32 32) u96 96),Z712,Z712⟩,⟨Z1491,(R (R Z6330 u44 44) u108 108),Z1491,Z1491⟩,⟨(R Z2503 u108 108),Z7359,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3225⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3525,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z966,(R (R Z5263 u32 32) u96 96),Z966,Z966⟩,⟨Z1923,(R (R Z6674 u44 44) u108 108),Z1923,Z1923⟩,⟨Z2693,(R (R Z7678 u44 44) u108 108),Z2693,Z2693⟩⟩,⟨⟨(R u79 Z341 79),Z3764,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1168,(R (R Z5600 u32 32) u96 96),Z1168,Z1168⟩,⟨Z2121,(R Z7002 u104 104),Z2121,Z2121⟩,⟨(R u113 Z2946 113),(R Z7800 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4303 u86 86) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1340 90),(R (R Z6082 u44 44) u108 108),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u38 Z2353 38),Z7235,(R u38 Z2353 38),(R u38 Z2353 38)⟩,(R Z3118 u108 108)⟩,⟨⟨(R u15 Z735 15),(R Z4898 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u90 Z1545 90),(R (R Z6474 u44 44) u108 108),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2530 113),Z7424,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3582,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R u68 Z1004 68),(R Z5342 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u38 Z1940 38),(R Z6894 u104 104),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2731 113),Z7702,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3847,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u24 Z1198 24),(R (R (R Z5714 u32 32) u96 96) u120 120),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2154,(R (R Z7030 u44 44) u108 108),Z2154,Z2154⟩,⟨(R Z2991 u26 26),(R Z7829 u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z614 u108 108),(R (R (R Z4541 u32 32) u96 96) u120 120),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1392,Z6162,Z1392,Z1392⟩,⟨Z2375,(R Z7258 u104 104),Z2375,Z2375⟩,(R u127 Z3162 127)⟩,⟨⟨Z758,(R (R Z5005 u32 32) u96 96),Z758,Z758⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6526,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2546 49),Z7459,(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3420,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5116 u32 32) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1798,(R (R Z6584 u44 44) u108 108),Z1798,Z1798⟩,⟨(R u49 Z2598 49),(R Z7615 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3660,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1074 u86 86),(R Z5393 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u38 Z2034 38),Z6935,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z7738,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R Z484 u26 26),Z3886,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1274,(R (R Z5749 u32 32) u96 96),Z1274,Z1274⟩,⟨Z2187,(R (R Z7163 u44 44) u108 108),Z2187,Z2187⟩,(R u127 Z3045 127)⟩,⟨⟨Z695,Z4769,Z695,Z695⟩,⟨Z1452,Z6227,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7333,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3209⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3489,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z938,(R Z5202 u86 86),Z938,Z938⟩,⟨(R u68 Z1860 68),(R Z6640 u104 104),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2665,(R (R Z7655 u44 44) u108 108),Z2665,Z2665⟩⟩,⟨⟨(R Z295 u102 102),Z3724,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u24 Z1091 24),(R (R Z5454 u32 32) u96 96),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2050,(R Z6985 u104 104),Z2050,Z2050⟩,⟨(R u24 Z2875 24),Z7766,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4212 u32 32) u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 Z1328 90),(R (R Z5935 u44 44) u108 108),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2318,(R Z7195 u104 104),Z2318,Z2318⟩,Z3086⟩,⟨⟨Z717,(R (R Z4852 u32 32) u96 96),Z717,Z717⟩,⟨Z1497,Z6402,Z1497,Z1497⟩,⟨(R u49 Z2510 49),(R (R Z7372 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3229⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3547,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z971 24),(R (R Z5267 u32 32) u96 96),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u38 Z1928 38),(R (R Z6682 u44 44) u108 108),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2697,Z7683,Z2697,Z2697⟩⟩,⟨⟨Z349,Z3794,Z349,Z349⟩,⟨(R Z1177 u88 88),(R (R Z5606 u32 32) u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2131,(R Z7009 u104 104),Z2131,Z2131⟩,⟨(R u113 Z2955 113),(R (R Z7810 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z577,(R Z4358 u120 120),Z577,Z577⟩,⟨Z1364,Z6102,Z1364,Z1364⟩,⟨(R u38 Z2357 38),Z7240,(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R Z3122 u108 108)⟩,⟨⟨(R u79 Z744 79),(R (R Z4926 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6482,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),Z7432,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3259 127)⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3593,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u68 Z1012 68),(R (R (R Z5352 u32 32) u86 86) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u38 Z1944 38),Z6901,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2739 113),Z7708,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3858,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u24 Z1205 24),(R (R Z5727 u32 32) u96 96),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2159 u44 44),Z7051,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2997,(R (R Z7833 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4546 u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1403,Z6194,Z1403,Z1403⟩,⟨Z2381,(R (R Z7267 u44 44) u108 108),Z2381,Z2381⟩,(R u127 Z3166 127)⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5009 u32 32) u96 96) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1752,Z6532,Z1752,Z1752⟩,⟨(R u49 Z2550 49),(R (R (R Z7469 u44 44) u104 104) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3324,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z789 79),(R Z5044 u120 120),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1763 u102 102),(R (R Z6549 u44 44) u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2571 113),(R (R Z7480 u44 44) u108 108),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u68 Z191 68),Z3620,(R u68 Z191 68),(R u68 Z191 68)⟩,⟨Z1037,(R (R (R Z5366 u32 32) u86 86) u96 96),Z1037,Z1037⟩,⟨Z2001,Z6908,Z2001,Z2001⟩,⟨Z2753,(R Z7715 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z449 65),Z3868,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1256 u26 26),(R (R Z5734 u32 32) u96 96),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2170,Z7116,Z2170,Z2170⟩,⟨(R u90 Z3004 90),Z7842,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z656 79),Z4634,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1423 90),Z6210,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2393,(R Z7276 u104 104),Z2393,Z2393⟩,Z3188⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3439,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z888 u26 26),(R (R Z5146 u32 32) u96 96),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1815,(R Z6602 u104 104),Z1815,Z1815⟩,⟨(R u113 Z2624 113),(R (R Z7638 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z244,Z3686,Z244,Z244⟩,⟨(R u24 Z1080 24),(R (R Z5405 u86 86) u120 120),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2039,Z6944,Z2039,Z2039⟩,⟨(R u63 Z2814 63),Z7746,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4038 u120 120),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1317 90),(R Z5765 u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2214 u44 44),Z7170,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3057 127)⟩,⟨⟨Z704,(R Z4789 u86 86),Z704,Z704⟩,⟨Z1464,Z6298,Z1464,Z1464⟩,⟨(R Z2475 u44 44),Z7343,(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3217⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3498,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z949,(R Z5219 u120 120),Z949,Z949⟩,⟨Z1911,(R (R Z6656 u44 44) u108 108),Z1911,Z1911⟩,⟨Z2670,Z7664,Z2670,Z2670⟩⟩,⟨⟨(R u15 Z309 15),Z3756,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1096,(R (R (R Z5461 u32 32) u96 96) u120 120),Z1096,Z1096⟩,⟨Z2108,Z6992,Z2108,Z2108⟩,⟨(R u49 Z2917 49),(R Z7780 u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z543 79),(R (R (R Z4270 u32 32) u86 86) u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1333 90),Z6042,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2345,(R (R Z7222 u44 44) u108 108),Z2345,Z2345⟩,(R Z3096 u44 44)⟩,⟨⟨Z722,(R (R Z4857 u32 32) u96 96),Z722,Z722⟩,⟨Z1510,Z6438,Z1510,Z1510⟩,⟨(R u49 Z2518 49),(R (R Z7383 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3248 127)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3559,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u24 Z981 24),(R Z5311 u120 120),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u38 Z1933 38),Z6700,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2706 49),(R Z7690 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z375 u4 4),Z3823,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u24 Z1185 24),(R (R (R Z5660 u32 32) u96 96) u120 120),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2141,(R Z7018 u104 104),Z2141,Z2141⟩,⟨Z2968,(R Z7820 u104 104),Z2968,Z2968⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R (R Z4522 u32 32) u96 96),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1375,(R Z6142 u104 104),Z1375,Z1375⟩,⟨(R u38 Z2362 38),Z7247,(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u79 Z749 79),(R Z4950 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6500,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2539 113),Z7442,(R u113 Z2539 113),(R u113 Z2539 113)⟩,(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3378,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5075 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1772,Z6556,Z1772,Z1772⟩,⟨(R u113 Z2575 113),(R (R Z7573 u44 44) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3639,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1048,(R (R (R (R Z5370 u32 32) u86 86) u96 96) u120 120),Z1048,Z1048⟩,⟨(R Z2025 u104 104),Z6915,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u38 Z2767 38),(R (R Z7725 u44 44) u108 108),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z459,Z3878,Z459,Z459⟩,⟨(R u90 Z1262 90),(R (R Z5739 u32 32) u96 96),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2180,Z7135,Z2180,Z2180⟩,⟨Z3008,(R (R Z7846 u44 44) u108 108),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z660 79),(R Z4700 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1430,(R (R Z6215 u44 44) u108 108),Z1430,Z1430⟩,⟨(R Z2398 u102 102),(R (R Z7285 u44 44) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3197⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3456,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z910 90),Z5186,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1821,(R (R Z6612 u44 44) u108 108),Z1821,Z1821⟩,⟨(R u113 Z2635 113),Z7644,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3707,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1084,(R (R Z5412 u86 86) u120 120),Z1084,Z1084⟩,⟨(R u38 Z2043 38),Z6974,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u127 Z2847 127),(R Z7752 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4078 u32 32) u96 96),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1321 90),(R Z5835 u120 120),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2237 u108 108),(R (R Z7183 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3068⟩,⟨⟨Z709,(R Z4797 u86 86),Z709,Z709⟩,⟨Z1478,Z6310,Z1478,Z1478⟩,⟨(R Z2479 u44 44),Z7351,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3222⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3517,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z961,(R (R Z5260 u32 32) u96 96),Z961,Z961⟩,⟨(R Z1919 u102 102),Z6666,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2687,(R Z7670 u104 104),Z2687,Z2687⟩⟩,⟨⟨(R u79 Z334 79),Z3761,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1136 24),(R (R Z5587 u32 32) u96 96),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2113,Z6997,Z2113,Z2113⟩,⟨(R u49 Z2932 49),Z7794,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4284 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1337 90),Z6062,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u38 Z2350 38),Z7229,(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3108⟩,⟨⟨(R u15 Z728 15),Z4879,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u90 Z1532 90),Z6462,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2527 113),(R (R Z7391 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3252 127)⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3575,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z998,(R Z5323 u86 86),Z998,Z998⟩,⟨(R u38 Z1937 38),Z6712,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u49 Z2718 49),Z7695,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z406,Z3830,Z406,Z406⟩,⟨(R u24 Z1192 24),(R (R Z5711 u32 32) u96 96),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2145,(R (R Z7027 u44 44) u108 108),Z2145,Z2145⟩,⟨Z2986,(R (R (R Z7826 u44 44) u104 104) u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u68 Z602 68),(R (R Z4536 u32 32) u96 96),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1388,Z6154,Z1388,Z1388⟩,⟨(R u38 Z2366 38),Z7253,(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u79 Z754 79),(R (R Z4991 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6520,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2543 49),Z7451,(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3415,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5085 u86 86) u120 120),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1789,Z6566,Z1789,Z1789⟩,⟨Z2594,Z7603,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z225 65),Z3652,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1070 u86 86),(R Z5378 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u38 Z2031 38),Z6929,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2775,Z7732,Z2775,Z2775⟩⟩,⟨⟨(R Z480 u26 26),Z3882,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1268 90),(R (R (R Z5744 u32 32) u96 96) u120 120),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2184 u108 108),(R Z7155 u104 104),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3024 63),Z7852,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z690,(R (R Z4757 u32 32) u96 96),Z690,Z690⟩,⟨Z1440,Z6222,Z1440,Z1440⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7292,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3201⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3465,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z934,(R (R (R Z5197 u32 32) u86 86) u96 96),Z934,Z934⟩,⟨(R (R Z1844 u4 4) u44 44),(R Z6630 u104 104),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨Z2653,Z7649,Z2653,Z2653⟩⟩,⟨⟨Z275,Z3718,Z275,Z275⟩,⟨(R u24 Z1088 24),(R (R Z5432 u32 32) u96 96),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2047,Z6980,Z2047,Z2047⟩,⟨(R Z2855 u120 120),(R (R Z7761 u44 44) u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z507,(R Z4192 u86 86),Z507,Z507⟩,⟨(R u90 Z1325 90),(R Z5869 u120 120),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2295,Z7191,Z2295,Z2295⟩,Z3080⟩,⟨⟨Z714,(R (R Z4838 u32 32) u96 96),Z714,Z714⟩,⟨Z1494,Z6338,Z1494,Z1494⟩,⟨(R Z2504 u104 104),Z7361,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3226⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3536,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z967,(R (R Z5264 u32 32) u96 96),Z967,Z967⟩,⟨(R u38 Z1925 38),(R (R Z6676 u44 44) u108 108),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z2694 u120 120),(R (R Z7679 u44 44) u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u79 Z343 79),Z3765,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1171,(R (R Z5601 u32 32) u96 96),Z1171,Z1171⟩,⟨Z2122,(R (R Z7004 u44 44) u108 108),Z2122,Z2122⟩,⟨(R u113 Z2947 113),(R Z7801 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z562,(R (R Z4304 u86 86) u120 120),Z562,Z562⟩,⟨Z1341,(R (R Z6084 u44 44) u108 108),Z1341,Z1341⟩,⟨Z2354,Z7236,Z2354,Z2354⟩,Z3119⟩,⟨⟨(R u15 Z741 15),Z4899,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z6476 u44 44) u108 108),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2531 113),(R Z7427 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3585,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨Z1005,(R Z5345 u86 86),Z1005,Z1005⟩,⟨(R u38 Z1941 38),(R (R Z6896 u44 44) u108 108),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2732 113),Z7703,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3848,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u24 Z1201 24),(R (R Z5715 u32 32) u96 96),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2155,Z7034,Z2155,Z2155⟩,⟨Z2992,(R Z7830 u104 104),Z2992,Z2992⟩⟩,⟨⟨Z618,(R (R (R Z4542 u32 32) u96 96) u120 120),Z618,Z618⟩,⟨Z1393,Z6164,Z1393,Z1393⟩,⟨Z2377,(R (R Z7260 u44 44) u108 108),Z2377,Z2377⟩,(R u127 Z3163 127)⟩,⟨⟨(R u15 Z759 15),(R (R Z5006 u32 32) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1712,Z6527,Z1712,Z1712⟩,⟨(R u49 Z2547 49),(R Z7461 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3432,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,(R (R Z5138 u32 32) u96 96),Z864,Z864⟩,⟨Z1799,Z6588,Z1799,Z1799⟩,⟨(R u49 Z2610 49),(R Z7616 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3672,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1075,(R (R Z5394 u86 86) u120 120),Z1075,Z1075⟩,⟨Z2035,Z6936,Z2035,Z2035⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z7739,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4006 u32 32) u96 96),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1280,(R (R (R Z5750 u32 32) u96 96) u120 120),Z1280,Z1280⟩,⟨(R Z2188 u108 108),(R (R Z7164 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u127 Z3049 127)⟩,⟨⟨Z696,(R (R Z4773 u32 32) u96 96),Z696,Z696⟩,⟨Z1453,Z6230,Z1453,Z1453⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7336 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3211⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3491,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z939,(R Z5204 u86 86),Z939,Z939⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z6642 u104 104),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2666,Z7657,Z2666,Z2666⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3733,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u24 Z1092 24),(R (R Z5456 u32 32) u96 96),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2083,(R (R Z6987 u44 44) u108 108),Z2083,Z2083⟩,⟨(R u24 Z2877 24),Z7767,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u15 Z518 15),Z4214,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1329 90),Z6030,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2319,(R (R Z7197 u44 44) u108 108),Z2319,Z2319⟩,Z3089⟩,⟨⟨Z718,(R (R Z4853 u32 32) u96 96),Z718,Z718⟩,⟨Z1499,Z6410,Z1499,Z1499⟩,⟨(R u49 Z2511 49),(R (R (R Z7378 u44 44) u104 104) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3233 63)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3551,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z972,(R Z5289 u120 120),Z972,Z972⟩,⟨(R u38 Z1929 38),(R (R Z6684 u44 44) u108 108),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2698 u120 120),Z7685,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z353,Z3795,Z353,Z353⟩,⟨(R Z1179 u88 88),(R (R Z5607 u32 32) u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2133,(R (R Z7011 u44 44) u108 108),Z2133,Z2133⟩,⟨(R u113 Z2956 113),(R (R Z7811 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z586 u4 4),(R (R Z4426 u32 32) u96 96),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1366,Z6110,Z1366,Z1366⟩,⟨Z2358,(R Z7241 u104 104),Z2358,Z2358⟩,(R Z3123 u108 108)⟩,⟨⟨(R u79 Z745 79),(R Z4934 u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6486,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),Z7434,(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3260 127)⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3595,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u68 Z1016 68),(R Z5356 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u38 Z1948 38),Z6902,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u113 Z2743 113),Z7709,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3860,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u24 Z1207 24) u32 32),(R (R Z5728 u32 32) u96 96),(R (R u24 Z1207 24) u32 32),(R (R u24 Z1207 24) u32 32)⟩,⟨(R Z2160 u44 44),(R (R Z7063 u44 44) u108 108),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u90 Z2998 90),(R (R Z7834 u44 44) u108 108),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4548 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1404,Z6196,Z1404,Z1404⟩,⟨Z2384,Z7268,Z2384,Z2384⟩,Z3177⟩,⟨⟨(R u15 Z767 15),(R (R Z5010 u32 32) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1759 u102 102),Z6534,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2551 49),(R Z7471 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30453 ok30453)
