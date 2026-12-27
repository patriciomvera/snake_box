import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s24413 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335336) (lf 57349) (lf 57349)) (node (lf 1368227) (lf 105558753935400) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929465358) (lf 97862910869554) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846119099) (lf 1098979471933243428) (lf 16846119099) (lf 16846119099))) (node (node (lf 5033271307) (lf 119859854393428) (lf 5033271307) (lf 5033271307)) (node (lf 62126769446929) (lf 819750797209681966) (lf 62126769446929) (lf 62126769446929)) (node (lf 8191327264458147414166) (lf 120952655151184) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260675) (lf 1098979471933243440) (lf 3260675) (lf 3260675))) (node (node (lf 14161207443) (lf 8265006115321614434320) (lf 14161207443) (lf 14161207443)) (node (lf 33539064487979) (lf 9298140915524447191126) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843423) (lf 7969822176946659196936) (lf 1843423) (lf 1843423)) (node (lf 3547567) (lf 9002983986652628320312) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 10469310492) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630403) (lf 1062972117538930708) (lf 1630403) (lf 1630403)) (node (lf 62129722499121) (lf 7748461254658811691028) (lf 62129722499121) (lf 62129722499121)) (lf 3457393))) (node (node (node (lf 1335435) (lf 12483584058) (lf 1335435) (lf 1335435)) (node (lf 100066766635142) (lf 1135026961187029032) (lf 100066766635142) (lf 100066766635142)) (node (lf 1513262256791076880) (lf 1062972119954849848) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 139104664395965) (lf 990910671452045348) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1206980094371930116) (lf 79167521751056) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 7852204083) (lf 8264979114614571089974) (lf 7852204083) (lf 7852204083)) (node (lf 1843417) (lf 1099000919121363032) (lf 1843417) (lf 1843417)) (node (lf 3490065) (lf 1062958370958917680) (lf 3490065) (lf 3490065))) (node (node (lf 10470203524) (lf 10469212184) (lf 10470203524) (lf 10470203524)) (node (lf 9224227823600260169882) (lf 972852292678778888) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876645) (lf 882782497342357516) (lf 876645) (lf 876645)) (node (lf 3260747) (lf 9003002007648207601732) (lf 3260747) (lf 3260747))) (node (node (lf 8117414157133615939732) (lf 123155772080156) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14430101703) (lf 122608834625572) (lf 14430101703) (lf 14430101703)) (node (lf 16846315699) (lf 9002893894868871446548) (lf 16846315699) (lf 16846315699)) (lf 3506559))) (node (node (node (lf 9463472261) (lf 107214061338670) (lf 9463472261) (lf 9463472261)) (node (lf 10994736874783047434250) (lf 105565599039546) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51133264076883) (lf 122608700489796) (lf 51133264076883) (lf 51133264076883)) (node (lf 2105595) (lf 882796791798988838) (lf 2105595) (lf 2105595))) (node (node (lf 11745222791) (lf 864770297587630096) (lf 11745222791) (lf 11745222791)) (node (lf 7852040213) (lf 981890277923520576) (lf 7852040213) (lf 7852040213)) (node (lf 1810525) (lf 7969660047360073564168) (lf 1810525) (lf 1810525)) (node (lf 3440927) (lf 1062970465587003440) (lf 3440927) (lf 3440927))) (node (node (lf 84628054144109948558278664) (lf 12482723864) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 105565801365660) (lf 972854491702034444) (lf 105565801365660) (lf 105565801365660)) (node (lf 6778560549) (lf 882786895388770324) (lf 6778560549) (lf 6778560549)) (lf 3359063)) (node (node (lf 1826977) (lf 927827290783072284) (lf 1826977) (lf 1826977)) (node (lf 58829979639883) (lf 122606686961702) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577880247) (lf 9003074038853966594068) (lf 16577880247) (lf 16577880247)) (lf 981891930814890000))) (node (node (node (lf 11208417415) (lf 105564055699520) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971407) (lf 13825343566) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672045637) (lf 1004423676470984774) (lf 64327672045637) (lf 64327672045637)) (node (lf 8658067569) (lf 8117540263416377835562) (lf 8658067569) (lf 8658067569))) (node (node (lf 79724190736521) (lf 138548129792016) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651826838) (lf 113257214541902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 7969741112153366380552) (lf 15101305051) (lf 15101305051)) (node (lf 3391797) (lf 9002983983354093436978) (lf 3391797) (lf 3391797))) (node (node (lf 12550627475) (lf 927847081589604376) (lf 12550627475) (lf 12550627475)) (node (lf 96718788228421268288241696) (lf 882786897200971796) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68727060930661) (lf 891794094777827348) (lf 68727060930661) (lf 68727060930661)) (lf 3375457)) (node (node (lf 2214797329) (lf 12214255656) (lf 2214797329) (lf 2214797329)) (node (lf 15906463941) (lf 105015708942384) (lf 15906463941) (lf 15906463941)) (node (lf 1777849) (lf 111055640854564) (lf 1777849) (lf 1777849)) (lf 123158389325848)))) (node (node (node (node (lf 155659) (lf 100066497314856) (lf 155659) (lf 155659)) (node (lf 10773348921001831055364) (lf 981897974504865832) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 113813078204559) (lf 1098983324385181746) (lf 113813078204559) (lf 113813078204559)) (node (lf 114852675792889672658288700) (lf 945863679390810148) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10403029131) (lf 13087146068) (lf 10403029131) (lf 10403029131)) (node (lf 102816619585683) (lf 864786791604420654) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777753) (lf 134155384815696) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 945859281344233520) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 7896134284241535614992) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 105013293342740) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 666609713886167052) (lf 1843297) (lf 1843297)) (node (lf 3260741) (lf 7969939299124273365052) (lf 3260741) (lf 3260741))) (node (node (lf 121506572230797) (lf 963856087935942684) (lf 121506572230797) (lf 121506572230797)) (node (lf 1459221260487139394) (lf 122606686879780) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13577380161132323012656) (lf 7305757411287486660628) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3277173))) (node (node (node (lf 7158066364012550996100) (lf 1335380) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 102266258800686) (lf 22542605918217) (lf 22542605918217)) (node (lf 102157552558725185994768402) (lf 1004410481660166204) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9445872513900345000124) (lf 828753594659766310) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 9731940485) (lf 1008885487810838544) (lf 9731940485) (lf 9731940485)) (node (lf 3422855189) (lf 8265069186607118663734) (lf 3422855189) (lf 3422855189)) (node (lf 104575551798932480008470554) (lf 1099008066416705644) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3408153) (lf 1062960569982206000) (lf 3408153) (lf 3408153))) (node (node (lf 5838921751) (lf 85769423388696) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311931) (lf 1098953083654496264) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990891) (lf 1062926485121531916) (lf 1990891) (lf 1990891)) (node (lf 3457359) (lf 8117540285406610391122) (lf 3457359) (lf 3457359))) (node (node (lf 270363) (lf 783712102706954268) (lf 270363) (lf 270363)) (node (lf 14564253893) (lf 14965932068) (lf 14564253893) (lf 14564253893)) (node (lf 8389566579) (lf 7969903248337021779988) (lf 8389566579) (lf 8389566579)) (lf 89619861667856))) (node (node (node (lf 13221601413) (lf 100066497560630) (lf 13221601413) (lf 13221601413)) (node (lf 1053944579064422562) (lf 138550948364346) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132995625029) (lf 972885278027612228) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105535) (lf 801734195516145706) (lf 2105535) (lf 2105535))) (node (node (lf 1187857) (lf 1008885487810969616) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 8043744292016778559552) (lf 1499191) (lf 1499191)) (node (lf 68725718605909) (lf 801715503818375176) (lf 68725718605909) (lf 68725718605909)) (node (lf 3195173) (lf 828760193340211250) (lf 3195173) (lf 3195173))) (node (node (lf 84628054252200188107194376) (lf 14362001432) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138551351550108) (lf 105013292859412) (lf 138551351550108) (lf 138551351550108)) (node (lf 7315742763) (lf 1098959680723779604) (lf 7315742763) (lf 7315742763)) (lf 3178841)) (node (node (lf 1826971) (lf 963856087936303132) (lf 1826971) (lf 1826971)) (node (lf 12175328513094792527882) (lf 1004421475300212774) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577896633) (lf 882796790993436708) (lf 16577896633) (lf 16577896633)) (lf 1134996725959720976))) (node (node (node (lf 22541666230281) (lf 1135012670153392192) (lf 22541666230281) (lf 22541666230281)) (node (lf 1071961176664260750) (lf 917588) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726248130400632852) (lf 122609103142986) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8657969217) (lf 882803388063301680) (lf 8657969217) (lf 8657969217))) (node (node (lf 79724123619464) (lf 783705505637187600) (lf 79724123619464) (lf 79724123619464)) (node (lf 3825655849) (lf 9298140911126400680014) (lf 3825655849) (lf 3825655849)) (node (lf 14832853149) (lf 828737101985349640) (lf 14832853149) (lf 14832853149)) (node (lf 3506487) (lf 882806687403638840) (lf 3506487) (lf 3506487))) (node (node (lf 8043618171440365453450) (lf 1008911876090232856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 141300197728441) (lf 909808494965243924) (lf 141300197728441) (lf 141300197728441)) (node (lf 1639378441600868452) (lf 990873288056373268) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3490145)) (node (node (lf 6509830161) (lf 688168) (lf 6509830161) (lf 6509830161)) (node (lf 15906463885) (lf 111063492804656) (lf 15906463885) (lf 15906463885)) (node (lf 8389615723) (lf 120952453464100) (lf 8389615723) (lf 8389615723)) (lf 819744752848519196)))) (node (node (node (node (lf 1204357) (lf 117658683621416) (lf 1204357) (lf 1204357)) (node (lf 30239321546759) (lf 117653516222504) (lf 30239321546759) (lf 30239321546759)) (node (lf 1071978770998050958) (lf 1004410481391730744) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139105067245789) (lf 972886377069330468) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 11476885643) (lf 1008923977362178134) (lf 11476885643) (lf 11476885643)) (node (lf 837769598262853778) (lf 864786793483468846) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332287332377) (lf 990907373118521426) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326217) (lf 107757508788272) (lf 3326217) (lf 3326217))) (node (node (lf 5704458261) (lf 79172354080784) (lf 5704458261) (lf 5704458261)) (node (lf 103916399583387) (lf 1004393985495842824) (lf 103916399583387) (lf 103916399583387)) (node (lf 106390194929471084095471648) (lf 76971182948364) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3211591) (lf 891820483728162884) (lf 3211591) (lf 3211591))) (node (node (lf 103914654638221) (lf 95667980976156) (lf 103914654638221) (lf 103914654638221)) (node (lf 11953940565910645915652) (lf 105015306240036) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7718199347) (lf 7969840197942238478356) (lf 7718199347) (lf 7718199347)) (lf 3187075))) (node (node (node (lf 2483101701) (lf 14631067738) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061861) (lf 117659421818926) (lf 31339370061861) (lf 31339370061861)) (node (lf 133605361377491) (lf 103360469008444) (lf 133605361377491) (lf 133605361377491)) (node (lf 1056891) (lf 945847186716229670) (lf 1056891) (lf 1056891))) (node (node (lf 5301739535) (lf 6420169578360718196752) (lf 5301739535) (lf 5301739535)) (node (lf 4094107669) (lf 864793390553235514) (lf 4094107669) (lf 4094107669)) (node (lf 138003542139091) (lf 7969624018563054534664) (lf 138003542139091) (lf 138003542139091)) (node (lf 3522841) (lf 129749620490288) (lf 3522841) (lf 3522841))) (node (node (lf 14429642887) (lf 113254932480024) (lf 14429642887) (lf 14429642887)) (node (lf 4362575901) (lf 122604942032908) (lf 4362575901) (lf 4362575901)) (node (lf 1990819) (lf 882782498147827724) (lf 1990819) (lf 1990819)) (lf 3162451)) (node (node (lf 221199) (lf 837755298235498524) (lf 221199) (lf 221199)) (node (lf 14564253833) (lf 122610042732580) (lf 14564253833) (lf 14564253833)) (node (lf 16980549875) (lf 1098959680724140052) (lf 16980549875) (lf 16980549875)) (lf 837759150552727568))) (node (node (node (lf 2617319431) (lf 100066497790006) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 119859653066816) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 1098986074036666436) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056383) (lf 93463857463338) (lf 2056383) (lf 2056383))) (node (node (lf 18143082815497) (lf 100065222246416) (lf 18143082815497) (lf 18143082815497)) (node (lf 93696104730989123407855638) (lf 8265123235300205346880) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555767837) (lf 972852292208590856) (lf 53332555767837) (lf 53332555767837)) (node (lf 3162407) (lf 7969876243231931924530) (lf 3162407) (lf 3162407))) (node (node (lf 3959660571) (lf 16912449560) (lf 3959660571) (lf 3959660571)) (node (lf 516143) (lf 105013292957716) (lf 516143) (lf 516143)) (node (lf 15906726091) (lf 747678907372978196) (lf 15906726091) (lf 15906726091)) (lf 3391835)) (node (node (lf 1564815) (lf 1134992876326518812) (lf 1564815) (lf 1564815)) (node (lf 15772278987) (lf 1004403883382341674) (lf 15772278987) (lf 15772278987)) (node (lf 2105589) (lf 93461709930532) (lf 2105589) (lf 2105589)) (lf 107214061027352))) (node (node (node (lf 9740061028098951421958) (lf 1008919577168183374) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 26941189333009) (lf 14362214486) (lf 26941189333009) (lf 26941189333009)) (node (lf 103367511432038939215151174) (lf 1004421477716131914) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249050817) (lf 846777889042399280) (lf 17249050817) (lf 17249050817))) (node (node (lf 1204243) (lf 7084369458605781860368) (lf 1204243) (lf 1204243)) (node (lf 31339772715033) (lf 1008923970718318676) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103322218653) (lf 972852292208689160) (lf 139103322218653) (lf 139103322218653)) (node (lf 3522875) (lf 7969885253729721565240) (lf 3522875) (lf 3522875))) (node (node (lf 51129237020685) (lf 981897974504865816) (lf 51129237020685) (lf 51129237020685)) (node (lf 1153027620231151776) (lf 945860935041040404) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7584211023) (lf 7231925398996240449556) (lf 7584211023) (lf 7584211023)) (lf 3309923)) (node (node (lf 15100813469) (lf 917544) (lf 15100813469) (lf 15100813469)) (node (lf 15906611341) (lf 134153237332016) (lf 15906611341) (lf 15906611341)) (node (lf 16980599027) (lf 846774590507466788) (lf 16980599027) (lf 16980599027)) (lf 89620667334684)))) (node (node (node (node (lf 1204359) (lf 138549404860456) (lf 1204359) (lf 1204359)) (node (lf 100617059360903) (lf 138546787287080) (lf 100617059360903) (lf 100617059360903)) (node (lf 53331750412305) (lf 1004418177973239864) (lf 53331750412305) (lf 53331750412305)) (node (lf 141304224719037) (lf 120952453726244) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15944059559941) (lf 1008926176385433690) (lf 15944059559941) (lf 15944059559941)) (node (lf 8929061901273685835922) (lf 8265123225404600696878) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1549287205854937112) (lf 990910671653404760) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 3293453) (lf 1062957271447273520) (lf 3293453) (lf 3293453))) (node (node (lf 85771907383428) (lf 963849492611383312) (lf 85771907383428) (lf 85771907383428)) (node (lf 7010609527555859234970) (lf 1004406080123928584) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9445746397716005191840) (lf 765688905688498188) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3342663) (lf 8117513256112264724548) (lf 3342663) (lf 3342663))) (node (node (lf 121508719730837) (lf 113260167282716) (lf 121508719730837) (lf 121508719730837)) (node (lf 12027736550504854511682) (lf 105015977410596) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16443662515) (lf 882786896194338836) (lf 16443662515) (lf 16443662515)) (lf 3539325))) (node (node (node (lf 4630618117) (lf 1335408) (lf 4630618117) (lf 4630618117)) (node (lf 10920724719606218145800) (lf 105565330604086) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 981902380672499858) (lf 1004421476776607804) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1007727) (lf 1098969576328527910) (lf 1007727) (lf 1007727))) (node (node (lf 11745239183) (lf 8043483056850111528976) (lf 11745239183) (lf 11745239183)) (node (lf 7852204053) (lf 8265069192104676802624) (lf 7852204053) (lf 7852204053)) (node (lf 8191345281055680184474) (lf 6567707497755597504520) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3490077) (lf 1098993765584617520) (lf 3490077) (lf 3490077))) (node (node (lf 48929945329673) (lf 7516520472) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115557187741) (lf 76972189941772) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315693637) (lf 81367081975828) (lf 7315693637) (lf 7315693637)) (lf 3293523)) (node (node (lf 1319067) (lf 8043645193033766928412) (lf 1319067) (lf 1319067)) (node (lf 1613961) (lf 129757338239012) (lf 1613961) (lf 1613961)) (node (lf 2023667) (lf 8117540251321749930004) (lf 2023667) (lf 2023667)) (lf 107212048072720))) (node (node (node (lf 10134560903) (lf 963872585778118714) (lf 10134560903) (lf 10134560903)) (node (lf 91277957943850287122169870) (lf 13825114190) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51133264076821) (lf 108858027147334) (lf 51133264076821) (lf 51133264076821)) (node (lf 1958111) (lf 6936777505910978658346) (lf 1958111) (lf 1958111))) (node (node (lf 44533509398537) (lf 117657408552976) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802102669479) (lf 1135012667536048192) (lf 135802102669479) (lf 135802102669479)) (node (lf 12839366271999406669852) (lf 6567788562548890320904) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3309867) (lf 9002920932959310135346) (lf 3309867) (lf 3309867))) (node (node (lf 10537361555) (lf 963870381587218456) (lf 10537361555) (lf 10537361555)) (node (lf 1564847) (lf 828743701672427540) (lf 1564847) (lf 1564847)) (node (lf 16846250187) (lf 801722100888240148) (lf 16846250187) (lf 16846250187)) (lf 3178845)) (node (node (lf 2214830105) (lf 9298140883638609985564) (lf 2214830105) (lf 2214830105)) (node (lf 129207314800843) (lf 972882534281707562) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007225) (lf 101158828245028) (lf 2007225) (lf 2007225)) (lf 13086916632))) (node (node (node (lf 79174032212100) (lf 1135020368882270286) (lf 79174032212100) (lf 79174032212100)) (node (lf 62125695688721) (lf 15033303136) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311441748167) (lf 115455096930384) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162371) (lf 101160438923312) (lf 3162371) (lf 3162371))) (node (node (lf 10403094675) (lf 7600923328666862616592) (lf 10403094675) (lf 10403094675)) (node (lf 35737953443865) (lf 1135026961187029076) (lf 35737953443865) (lf 35737953443865)) (node (lf 794719) (lf 6789203534629336137736) (lf 794719) (lf 794719)) (node (lf 3440961) (lf 1098979471933440056) (lf 3440961) (lf 3440961))) (node (node (lf 85837127537679366701088780) (lf 981902372551442456) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 581699) (lf 972858889748545556) (lf 581699) (lf 581699)) (node (lf 16040943791) (lf 9002812830075578630164) (lf 16040943791) (lf 16040943791)) (lf 3309933)) (node (node (lf 303139) (lf 927841584031383592) (lf 303139) (lf 303139)) (node (lf 1062970471896088716) (lf 1004403883919212594) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16846315739) (lf 1098976173398310948) (lf 16846315739) (lf 16846315739)) (lf 1008895937198424092))))) (node (node (node (node (node (lf 90117) (lf 548904) (lf 90117) (lf 90117)) (node (lf 1400995) (lf 1008911876090232872) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929432590) (lf 972882534818578482) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2072701) (lf 972880879511109668) (lf 2072701) (lf 2072701))) (node (node (lf 2885902347) (lf 123156241842260) (lf 2885902347) (lf 2885902347)) (node (lf 1466419) (lf 7084387489496965791790) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 122610311200848) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3285391) (lf 882808885621522480) (lf 3285391) (lf 3285391))) (node (node (lf 12013756563) (lf 864770300809052176) (lf 12013756563) (lf 12013756563)) (node (lf 32439015923739) (lf 1008923971792142422) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827035) (lf 9002839845076273135624) (lf 1827035) (lf 1827035)) (node (lf 3178821) (lf 7748515319844572790844) (lf 3178821) (lf 3178821))) (node (node (lf 103914386186389) (lf 864776894657396764) (lf 103914386186389) (lf 103914386186389)) (node (lf 1663171) (lf 1098983322371915796) (lf 1663171) (lf 1663171)) (node (lf 13577380161132323242064) (lf 7969822183543728963604) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3482023))) (node (node (node (lf 1597579) (lf 12886237248) (lf 1597579) (lf 1597579)) (node (lf 819750800901554310) (lf 123152819290152) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1728595) (lf 1098983324787834936) (lf 1728595) (lf 1728595)) (node (lf 139104127525053) (lf 1062968266563715108) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 86321394720907) (lf 9663873040) (lf 86321394720907) (lf 86321394720907)) (node (lf 4094058533) (lf 864791189650931766) (lf 4094058533) (lf 4094058533)) (node (lf 1794139) (lf 1062972122370768988) (lf 1794139) (lf 1794139)) (node (lf 3522833) (lf 1098987168514752560) (lf 3522833) (lf 3522833))) (node (node (lf 1237015) (lf 864776894657298456) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 1004421473286946824) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 76971183046668) (lf 876647) (lf 876647)) (node (lf 3293515) (lf 8117540281008563880010) (lf 3293515) (lf 3293515))) (node (node (lf 8117414157133615939724) (lf 10469900316) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13893165191) (lf 111063492804644) (lf 13893165191) (lf 13893165191)) (node (lf 16309182643) (lf 7748524305053594992660) (lf 16309182643) (lf 16309182643)) (lf 1597475))) (node (node (node (lf 10000343173) (lf 1008913530592428078) (lf 10000343173) (lf 10000343173)) (node (lf 10994736881380117200906) (lf 12482936890) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 48933972369477) (lf 945863686705791044) (lf 48933972369477) (lf 48933972369477)) (node (lf 2105591) (lf 7969876236634862157862) (lf 2105591) (lf 2105591))) (node (node (lf 13892706439) (lf 927820693310341136) (lf 13892706439) (lf 13892706439)) (node (lf 11363716799950966112276) (lf 1008911876090396736) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 53332555817045) (lf 9002677715489687502856) (lf 53332555817045) (lf 53332555817045)) (node (lf 3473695) (lf 1098999263142838320) (lf 3473695) (lf 3473695))) (node (node (lf 84628054252200188107210772) (lf 12885426200) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138551351550138) (lf 1004423672578670604) (lf 138551351550138) (lf 138551351550138)) (node (lf 6912794663) (lf 81369229459476) (lf 6912794663) (lf 6912794663)) (lf 3408215)) (node (node (lf 1269911) (lf 8043708243428550230044) (lf 1269911) (lf 1269911)) (node (lf 50033081278475) (lf 860285396503117862) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577650871) (lf 91262686642212) (lf 16577650871) (lf 16577650871)) (lf 1008895936393117712))) (node (node (node (lf 13356032135) (lf 963875884313002048) (lf 13356032135) (lf 13356032135)) (node (lf 131403384938639) (lf 14362001492) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995510293) (lf 1098987168514957382) (lf 51132995510293) (lf 51132995510293)) (node (lf 8658067553) (lf 9002983978956046925866) (lf 8658067553) (lf 8658067553))) (node (node (lf 88520417976457) (lf 6715398548333900709904) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653868811560468630) (lf 1135020364117213262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218715) (lf 8117315064743311228936) (lf 139103322218715) (lf 139103322218715)) (node (lf 3424565) (lf 9003001997752602951730) (lf 3424565) (lf 3424565))) (node (node (lf 14698111123) (lf 105558753935384) (lf 14698111123) (lf 14698111123)) (node (lf 96718788228421268288176160) (lf 1004410478975811604) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1639371844329750628) (lf 81369229557780) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3408225)) (node (node (lf 4362346521) (lf 12482723880) (lf 4362346521) (lf 4362346521)) (node (lf 13624713357) (lf 122607894986800) (lf 13624713357) (lf 13624713357)) (node (lf 1153056760913395896) (lf 5369102372) (lf 1153056760913395896) (lf 1153056760913395896)) (lf 10939662360)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102265520603176) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1008919572671741992) (lf 1368103) (lf 1368103)) (node (lf 131405532684431) (lf 1099000916571226162) (lf 131405532684431) (lf 131405532684431)) (node (lf 114852675792889672121417788) (lf 972885277557686308) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 11476770955) (lf 138551552344148) (lf 11476770955) (lf 11476770955)) (node (lf 133603213631667) (lf 7896071250339426730030) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332287348821) (lf 972892981051457618) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211529) (lf 1062952873400696880) (lf 3211529) (lf 3211529))) (node (node (lf 1946329107) (lf 963849490866536464) (lf 1946329107) (lf 1946329107)) (node (lf 103916399648939) (lf 1004384089891045384) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555800657) (lf 6936642381429482881036) (lf 53332555800657) (lf 53332555800657)) (node (lf 3293509) (lf 9002956967253887303740) (lf 3293509) (lf 3293509))) (node (node (lf 88521223348365) (lf 981870486713860124) (lf 88521223348365) (lf 88521223348365)) (node (lf 1459212463387459588) (lf 105014769303588) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1990771) (lf 7453331363877431509012) (lf 1990771) (lf 1990771)) (lf 3309941))) (node (node (node (lf 1089541) (lf 1597524) (lf 1089541) (lf 1089541)) (node (lf 31339370061863) (lf 105564793733166) (lf 31339370061863) (lf 31339370061863)) (node (lf 102158438002440724053245970) (lf 891816086688284732) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9445872513899808129212) (lf 846767993437683750) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10537279629) (lf 79172353589264) (lf 10537279629) (lf 10537279629)) (node (lf 7852154917) (lf 8265105215404137693238) (lf 7852154917) (lf 7852154917)) (node (lf 104576584825608357357961242) (lf 630578717038575624) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3424537) (lf 115454224498736) (lf 3424537) (lf 3424537))) (node (node (lf 12282159251) (lf 327704) (lf 12282159251) (lf 12282159251)) (node (lf 4094124061) (lf 1099000913752653832) (lf 4094124061) (lf 4094124061)) (node (lf 1925315) (lf 1098955282677366796) (lf 1925315) (lf 1925315)) (node (lf 3490127) (lf 9002984000946279481426) (lf 3490127) (lf 3490127))) (node (node (lf 270359) (lf 8264925057125391384604) (lf 270359) (lf 270359)) (node (lf 1630405) (lf 115461539381284) (lf 1630405) (lf 1630405)) (node (lf 68727329300565) (lf 9002920916466635718676) (lf 68727329300565) (lf 68727329300565)) (lf 10939924496))) (node (node (node (lf 13221666949) (lf 107214598209590) (lf 13221666949) (lf 13221666949)) (node (lf 1053937981793255562) (lf 113262583201856) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327672045651) (lf 1004421477313478724) (lf 64327672045651) (lf 64327672045651)) (node (lf 2056439) (lf 828755793683021866) (lf 2056439) (lf 2056439))) (node (node (lf 9346855575561) (lf 79172353720336) (lf 9346855575561) (lf 9346855575561)) (node (lf 30239992635415) (lf 8265105220901695832128) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398294557) (lf 828737101985251336) (lf 51133398294557) (lf 51133398294557)) (node (lf 3227941) (lf 7969822200036403380274) (lf 3227941) (lf 3227941))) (node (node (lf 1269787) (lf 14630469656) (lf 1269787) (lf 1269787)) (node (lf 532543) (lf 122605478903828) (lf 532543) (lf 532543)) (node (lf 7181262891) (lf 747678905225494548) (lf 7181262891) (lf 7181262891)) (lf 3211609)) (node (node (lf 1237135) (lf 981870486714220572) (lf 1237135) (lf 1237135)) (node (lf 12175328519691862294538) (lf 1004423674323501094) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2023641) (lf 91264834125860) (lf 2023641) (lf 2023641)) (lf 10939072536))) (node (node (node (lf 79790579942186610048679940) (lf 113260637093966) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1071961176664227982) (lf 16912449620) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974726248130400518164) (lf 1004418179181199434) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8657838145) (lf 97861903990832) (lf 8657838145) (lf 8657838145))) (node (node (lf 87970662170764) (lf 8264925050528321617936) (lf 87970662170764) (lf 87970662170764)) (node (lf 3825655833) (lf 1008919573745631310) (lf 3825655833) (lf 3825655833)) (node (lf 139103053766813) (lf 846751500763267080) (lf 139103053766813) (lf 139103053766813)) (node (lf 3359035) (lf 7748515317645549535288) (lf 3359035) (lf 3359035))) (node (node (lf 1286173) (lf 105560632983576) (lf 1286173) (lf 1286173)) (node (lf 869299194305118368) (lf 1004413777510744084) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16980484331) (lf 1062930883168043028) (lf 16980484331) (lf 16980484331)) (lf 3514795)) (node (node (lf 6510092321) (lf 14362001448) (lf 6510092321) (lf 6510092321)) (node (lf 15906611397) (lf 12818448432) (lf 15906611397) (lf 15906611397)) (node (lf 8389615707) (lf 129749620228132) (lf 8389615707) (lf 8389615707)) (lf 837759151358033948)))) (node (node (node (node (lf 1335429) (lf 119852807774248) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 119852807913512) (lf 56628540153895) (lf 56628540153895)) (node (lf 1071978770998018190) (lf 909828286174543928) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139105067245757) (lf 972888576092618788) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 13624500363) (lf 117658683834454) (lf 13624500363) (lf 13624500363)) (node (lf 1089973376620322978) (lf 8265069182209072152622) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1549291054346977364) (lf 1004423677276291154) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 3178765) (lf 945863679390810160) (lf 3178765) (lf 3178765))) (node (node (lf 5704491029) (lf 1134986279256752144) (lf 5704491029) (lf 5704491029)) (node (lf 138001394393259) (lf 105012487651336) (lf 138001394393259) (lf 138001394393259)) (node (lf 106390194929471083827036192) (lf 972854491231846412) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3227975) (lf 972885277557784644) (lf 3227975) (lf 3227975))) (node (node (lf 121506840682637) (lf 100066027552796) (lf 121506840682637) (lf 121506840682637)) (node (lf 1613957) (lf 122607492284452) (lf 1613957) (lf 1613957)) (node (lf 16577896691) (lf 8117414150532183326740) (lf 16577896691) (lf 16577896691)) (lf 3219847))) (node (node (node (lf 4630585349) (lf 14631329882) (lf 4630585349) (lf 4630585349)) (node (lf 26940786647049) (lf 123156980039726) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410953375891) (lf 122608163618876) (lf 120410953375891) (lf 120410953375891)) (node (lf 1056887) (lf 972868784883105830) (lf 1056887) (lf 1056887))) (node (node (lf 5301985295) (lf 7084252365015470014480) (lf 5301985295) (lf 5301985295)) (node (lf 7852236857) (lf 927847081992372288) (lf 7852236857) (lf 7852236857)) (node (lf 138003542139083) (lf 666607514057605128) (lf 138003542139083) (lf 138003542139083)) (node (lf 3375389) (lf 134148203872304) (lf 3375389) (lf 3375389))) (node (node (lf 14429905047) (lf 5637472280) (lf 14429905047) (lf 14429905047)) (node (lf 8389140541) (lf 828739303625916428) (lf 8389140541) (lf 8389140541)) (node (lf 1597603) (lf 972854491232206860) (lf 1597603) (lf 1597603)) (lf 3195219)) (node (node (lf 778267) (lf 7600923335263932383260) (lf 778267) (lf 778267)) (node (lf 1630345) (lf 120959097602084) (lf 1630345) (lf 1630345)) (node (lf 16913441010) (lf 7969939277134040809492) (lf 16913441010) (lf 16913441010)) (lf 864780748316999696))) (node (node (node (lf 4764803079) (lf 1135007172595253302) (lf 4764803079) (lf 4764803079)) (node (lf 26941189349415) (lf 123158187999296) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158293) (lf 1098986069003329604) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023663) (lf 972870983906361386) (lf 2023663) (lf 2023663))) (node (node (lf 26939175837705) (lf 105562780467216) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730989123407757334) (lf 981890279399964736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057693) (lf 990866690986508296) (lf 68725987057693) (lf 68725987057693)) (node (lf 3309863) (lf 9002893911361545863218) (lf 3309863) (lf 3309863))) (node (node (lf 6107144219) (lf 1008901980485435416) (lf 6107144219) (lf 6107144219)) (node (lf 1581247) (lf 860285395295158292) (lf 1581247) (lf 1581247)) (node (lf 15906726059) (lf 7969741118750436147220) (lf 15906726059) (lf 15906726059)) (lf 3440987)) (node (node (lf 1826959) (lf 8043744272225569259548) (lf 1826959) (lf 1826959)) (node (lf 13893197963) (lf 882810541734133802) (lf 13893197963) (lf 13893197963)) (node (lf 17248985305) (lf 846770192460890148) (lf 17248985305) (lf 17248985305)) (lf 100066497314840))) (node (node (node (lf 9740061028098951421956) (lf 1008919579315667022) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 62125695688745) (lf 123159932829786) (lf 62125695688745) (lf 62125695688745)) (node (lf 103366625961301253300994070) (lf 990902975072010314) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2105569) (lf 882806686598234160) (lf 2105569) (lf 2105569))) (node (node (lf 5570207763) (lf 819734304535265296) (lf 5570207763) (lf 5570207763)) (node (lf 4362543145) (lf 117655261069396) (lf 4362543145) (lf 4362543145)) (node (lf 16980353181) (lf 990866690986606600) (lf 16980353181) (lf 16980353181)) (node (lf 3350935) (lf 7969903268128231079992) (lf 3350935) (lf 3350935))) (node (node (lf 51131384569877) (lf 1008919572671741976) (lf 51131384569877) (lf 51131384569877)) (node (lf 1153027620231119008) (lf 945837291984273428) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7584210991) (lf 801722102901522452) (lf 7584210991) (lf 7584210991)) (lf 3178861)) (node (node (lf 12953329809) (lf 16912449576) (lf 12953329809) (lf 12953329809)) (node (lf 129757137682628) (lf 134148203995184) (lf 129757137682628) (lf 129757137682628)) (node (lf 16980599019) (lf 882803388063301668) (lf 16980599019) (lf 16980599019)) (lf 107212853379100)))) (node (node (node (node (lf 1335431) (lf 11678277678) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 981902372551442472) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 62127843434513) (lf 972882535221231672) (lf 62127843434513) (lf 62127843434513)) (node (lf 141304224653501) (lf 134148203872292) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1206973497100812292) (lf 123156241973344) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 4094107699) (lf 981880383795314734) (lf 4094107699) (lf 4094107699)) (node (lf 15101272279) (lf 1004423677678944344) (lf 15101272279) (lf 15101272279)) (node (lf 3326221) (lf 1098986069003108400) (lf 3326221) (lf 3326221))) (node (node (lf 10470203538) (lf 9298140877041540218896) (lf 10470203538) (lf 10470203538)) (node (lf 9224227824150620029098) (lf 74773166686216) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564941984) (lf 801717702841729036) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162443) (lf 9002956971651933814852) (lf 3162443) (lf 3162443))) (node (node (lf 121508719730829) (lf 10469670940) (lf 121508719730829) (lf 121508719730829)) (node (lf 12027664488512300269574) (lf 122608163455012) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577880275) (lf 7748515297854340235284) (lf 16577880275) (lf 16577880275)) (lf 3359103))) (node (node (node (lf 2483200005) (lf 1597552) (lf 2483200005) (lf 2483200005)) (node (lf 10920724719606218129416) (lf 12214501430) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1089988771729391762) (lf 1098983325056270396) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1007711) (lf 6936777503711955402790) (lf 1007711) (lf 1007711))) (node (node (lf 13892722831) (lf 8264843985735028801552) (lf 13892722831) (lf 13892722831)) (node (lf 4093943829) (lf 927847083871420480) (lf 4093943829) (lf 4093943829)) (node (lf 9224371956933029675162) (lf 6789068426640514777096) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522845) (lf 990910671452045360) (lf 3522845) (lf 3522845))) (node (node (lf 48932092846101) (lf 138546786926616) (lf 48932092846101) (lf 48932092846101)) (node (lf 139101174472891) (lf 945832893937762316) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315693605) (lf 801722100888141844) (lf 7315693605) (lf 7315693605)) (lf 3342675)) (node (node (lf 1319063) (lf 8265006121918684200988) (lf 1319063) (lf 1319063)) (node (lf 1777801) (lf 134153237332004) (lf 1777801) (lf 1777801)) (node (lf 2023639) (lf 8707836061681529323540) (lf 2023639) (lf 2023639)) (lf 963859940119330832))) (node (node (node (lf 11208302727) (lf 981886984287633466) (lf 11208302727) (lf 11208302727)) (node (lf 91277957943850287122137102) (lf 117661569302606) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327403610181) (lf 1004418178912763974) (lf 64327403610181) (lf 64327403610181)) (node (lf 1958079) (lf 828755795293700138) (lf 1958079) (lf 1958079))) (node (node (lf 82209907429036952849072140) (lf 119856431841296) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 100617327796375) (lf 963883575726997582) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839492374438441861148) (lf 6789149491433807593480) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3359023) (lf 1098976173398556722) (lf 3359023) (lf 3359023))) (node (node (lf 10537361547) (lf 1008906378532012056) (lf 10537361547) (lf 10537361547)) (node (lf 1581121) (lf 1004403881905946644) (lf 1581121) (lf 1581121)) (node (lf 16846250155) (lf 828743699055116308) (lf 16846250155) (lf 16846250155)) (lf 3244381)) (node (node (lf 2214830097) (lf 1008892085954936860) (lf 2214830097) (lf 2214830097)) (node (lf 129207314768011) (lf 1004423674591936554) (lf 129207314768011) (lf 129207314768011)) (node (lf 16443449529) (lf 103358119936036) (lf 16443449529) (lf 16443449529)) (lf 117658683621400))) (node (node (node (lf 1138699) (lf 117658683621460) (lf 1138699) (lf 1138699)) (node (lf 35737416572945) (lf 138553498501216) (lf 35737416572945) (lf 35737416572945)) (node (lf 135804116164807) (lf 122609640030288) (lf 135804116164807) (lf 135804116164807)) (node (lf 3187075) (lf 972878680487821360) (lf 3187075) (lf 3187075))) (node (node (lf 12013707411) (lf 864770298930003984) (lf 12013707411) (lf 12013707411)) (node (lf 12953526455) (lf 123152819290196) (lf 12953526455) (lf 12953526455)) (node (lf 778331) (lf 801715505831755784) (lf 778331) (lf 778331)) (node (lf 3473729) (lf 7969939296925250109496) (lf 3473729) (lf 3473729))) (node (node (lf 85837127663781805736280084) (lf 1008923970718318616) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 614467) (lf 1004421474092253204) (lf 614467) (lf 614467)) (node (lf 16040714415) (lf 6936804515414115024916) (lf 16040714415) (lf 16040714415)) (lf 3342701)) (node (node (lf 319523) (lf 100061195714600) (lf 319523) (lf 319523)) (node (lf 129757137633420) (lf 1004406082942500914) (lf 129757137633420) (lf 129757137633420)) (node (lf 16846315707) (lf 846777889042399268) (lf 16846315707) (lf 16846315707)) (lf 1008913529384468508))))) (node (node (node (node (node (lf 286725) (lf 1597480) (lf 286725) (lf 286725)) (node (lf 1466531) (lf 1135012667535654952) (lf 1466531) (lf 1466531)) (node (lf 100949364644899552838074382) (lf 1004421476105519154) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727329366109) (lf 1098981670956531748) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5033517067) (lf 123158389325908) (lf 5033517067) (lf 5033517067)) (node (lf 3959873587) (lf 837765195719196718) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061472918) (lf 129749620613200) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293443) (lf 891816085010481200) (lf 3293443) (lf 3293443))) (node (node (lf 14161240211) (lf 9298023783451228373008) (lf 14161240211) (lf 14161240211)) (node (lf 67623924949035) (lf 9298167937122211463254) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827031) (lf 9002893888271801679880) (lf 1827031) (lf 1827031)) (node (lf 3195205) (lf 7969876248729490063420) (lf 3195205) (lf 3195205))) (node (node (lf 121506572230805) (lf 927827290380107804) (lf 121506572230805) (lf 121506572230805)) (node (lf 1728707) (lf 1099000914557960212) (lf 1728707) (lf 1728707)) (node (lf 13577380161132323242032) (lf 9002839851673342902292) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3506545))) (node (node (node (lf 1335443) (lf 13087801408) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 1135030259721961512) (lf 26940786663461) (lf 26940786663461)) (node (lf 50033618231379) (lf 1099000916973879352) (lf 50033618231379) (lf 50033618231379)) (node (lf 9445872513900345131228) (lf 1098997064119549988) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 9731940491) (lf 864770297587499024) (lf 9731940491) (lf 9731940491)) (node (lf 4094058517) (lf 8265006136212335362102) (lf 4094058517) (lf 4094058517)) (node (lf 51133398278219) (lf 1098999268176199772) (lf 51133398278219) (lf 51133398278219)) (node (lf 3326229) (lf 111056043720752) (lf 3326229) (lf 3326229))) (node (node (lf 3691192343) (lf 85767544340504) (lf 3691192343) (lf 3691192343)) (node (lf 4362575931) (lf 990866691188293640) (lf 4362575931) (lf 4362575931)) (node (lf 942187) (lf 972854491231944716) (lf 942187) (lf 942187)) (node (lf 3342667) (lf 9002983996548232970314) (lf 3342667) (lf 3342667))) (node (node (lf 8117414155484147122316) (lf 138548935098396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14430036103) (lf 122609103093796) (lf 14430036103) (lf 14430036103)) (node (lf 9224480056519836713138) (lf 9002902902068126203924) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 107212047581200))) (node (node (node (lf 13221568645) (lf 837769597188259894) (lf 13221568645) (lf 13221568645)) (node (lf 129205167055019) (lf 123157785346106) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327403610195) (lf 945863680263340100) (lf 64327403610195) (lf 64327403610195)) (node (lf 2105583) (lf 990883183661285414) (lf 2105583) (lf 2105583))) (node (node (lf 13892968591) (lf 79170474672144) (lf 13892968591) (lf 13892968591)) (node (lf 11363716799950563344404) (lf 105560633147456) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 68725987057755) (lf 747672307484622856) (lf 68725987057755) (lf 68725987057755)) (node (lf 3490079) (lf 1099008059235991600) (lf 3490079) (lf 3490079))) (node (node (lf 84628054252196339615170568) (lf 13825064984) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1135012671898730652) (lf 1098983321835044876) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925227) (lf 945837291111481364) (lf 1925227) (lf 1925227)) (lf 3424599)) (node (node (lf 1269903) (lf 8265069172313467502620) (lf 1269903) (lf 1269903)) (node (lf 12175328519692063694914) (lf 860288695038050342) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2023669) (lf 828753594659684388) (lf 2023669) (lf 2023669)) (lf 1008913528579162128))) (node (node (node (lf 1122313) (lf 1008911880586788928) (lf 1122313) (lf 1122313)) (node (lf 855780147877691534) (lf 14630469716) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672045589) (lf 1099000917913403462) (lf 64327672045589) (lf 64327672045589)) (node (lf 8658067521) (lf 828760191729549360) (lf 8658067521) (lf 8658067521))) (node (node (lf 720655664502898824) (lf 6862972500923845558288) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1515577) (lf 8265105228598277226574) (lf 1515577) (lf 1515577)) (node (lf 123709890977949) (lf 9002758780282980319240) (lf 123709890977949) (lf 123709890977949)) (node (lf 3359031) (lf 9003074055346641010738) (lf 3359031) (lf 3359031))) (node (node (lf 14698111115) (lf 963875879145439256) (lf 14698111115) (lf 14698111115)) (node (lf 96718788228421268019740704) (lf 891794096455729172) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1639378441600868458) (lf 945837291111579668) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3440993)) (node (node (lf 6509830169) (lf 12885426216) (lf 6509830169) (lf 6509830169)) (node (lf 15906611403) (lf 103360468844592) (lf 15906611403) (lf 15906611403)) (node (lf 2056315) (lf 115454224236580) (lf 2056315) (lf 2056315)) (lf 10940022812)))) (node (node (node (node (lf 1106053) (lf 105564055535656) (lf 1106053) (lf 1106053)) (node (lf 30239724216359) (lf 113257214492712) (lf 30239724216359) (lf 30239724216359)) (node (lf 1071978770998051014) (lf 1004406083345154104) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 114852675792886373586534460) (lf 1098986069003108388) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 13624254603) (lf 981902377450422358) (lf 13624254603) (lf 13624254603)) (node (lf 133602945163411) (lf 8043645202929371578414) (lf 133602945163411) (lf 133602945163411)) (node (lf 48934106603545) (lf 972892974609006674) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227913) (lf 1098981670956531760) (lf 3227913) (lf 3227913))) (node (node (lf 1946361877) (lf 981863889644453904) (lf 1946361877) (lf 1946361877)) (node (lf 103916399648923) (lf 105012487553032) (lf 103916399648923) (lf 103916399648923)) (node (lf 106389051217826615441096736) (lf 76969035464716) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3342661) (lf 8117540273311982485564) (lf 3342661) (lf 3342661))) (node (node (lf 103914654638229) (lf 1008892084880736284) (lf 103914654638229) (lf 103914654638229)) (node (lf 1459221259480481796) (lf 122606955348004) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7852679251) (lf 846758099175309332) (lf 7852679251) (lf 7852679251)) (lf 3252619))) (node (node (node (lf 872488965) (lf 14362632278) (lf 872488965) (lf 872488965)) (node (lf 26940786663433) (lf 113261375242286) (lf 26940786663433) (lf 26940786663433)) (node (lf 102158438020455122562727954) (lf 1004411581171810364) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9335178535360133824700) (lf 882796790993518630) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 702640716170477700) (lf 702640709391581200) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7852154901) (lf 8265123229802647207990) (lf 7852154901) (lf 7852154901)) (node (lf 104576584825608357357895706) (lf 630578717843881992) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3473689) (lf 118753162035248) (lf 3473689) (lf 3473689))) (node (node (lf 14429642899) (lf 95660598951960) (lf 14429642899) (lf 14429642899)) (node (lf 8389107771) (lf 860268902083624972) (lf 8389107771) (lf 8389107771)) (node (lf 1925283) (lf 9002812825677532119052) (lf 1925283) (lf 1925283)) (node (lf 3211601) (lf 9003002015344788996178) (lf 3211601) (lf 3211601))) (node (node (lf 778273) (lf 783712104586002460) (lf 778273) (lf 778273)) (node (lf 13356277897) (lf 122609640030244) (lf 13356277897) (lf 13356277897)) (node (lf 8389566549) (lf 945837291111841812) (lf 8389566549) (lf 8389566549)) (lf 13087408144))) (node (node (node (lf 1105927) (lf 963870386754863158) (lf 1105927) (lf 1105927)) (node (lf 1053944578863022218) (lf 12885590080) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132995624981) (lf 990899676537126980) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056431) (lf 846770192460939306) (lf 2056431) (lf 2056431))) (node (node (lf 26939175854093) (lf 1134986279256391696) (lf 26939175854093) (lf 26939175854093)) (node (lf 65424633258023) (lf 963875880890449984) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605853) (lf 882780298319003656) (lf 68725718605853) (lf 68725718605853)) (node (lf 3309861) (lf 9002839868166017318962) (lf 3309861) (lf 3309861))) (node (node (lf 1946378259) (lf 15033171992) (lf 1946378259) (lf 1946378259)) (node (lf 516155) (lf 860278798225293332) (lf 516155) (lf 516155)) (node (lf 16040960235) (lf 6936723450620822208532) (lf 16040960235) (lf 16040960235)) (lf 3277145)) (node (node (lf 1564823) (lf 1008892084881096732) (lf 1564823) (lf 1564823)) (node (lf 99740291233317385788735498) (lf 1098983323579875366) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023609) (lf 972868784883023908) (lf 2023609) (lf 2023609)) (lf 1335320))) (node (node (node (lf 9740061023700435124228) (lf 113262784577614) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8781505959233624260750) (lf 119861129461846) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 972888583004946506) (lf 1761367) (lf 1761367)) (node (lf 2105597) (lf 1062947375842476080) (lf 2105597) (lf 2105597))) (node (node (lf 87970662170760) (lf 783705507516235792) (lf 87970662170760) (lf 87970662170760)) (node (lf 35737953558569) (lf 9298167932724164952142) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980386013) (lf 882780298319101960) (lf 16980386013) (lf 16980386013)) (node (lf 3440955) (lf 7969876246530466807864) (lf 3440955) (lf 3440955))) (node (node (lf 33537051025421) (lf 1135012667535654936) (lf 33537051025421) (lf 33537051025421)) (node (lf 1153027620231151800) (lf 81370236452884) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16913375466) (lf 1098959680723877908) (lf 16913375466) (lf 16913375466)) (lf 3539297)) (node (node (lf 10805813393) (lf 14630469672) (lf 10805813393) (lf 10805813393)) (node (lf 14832672909) (lf 118760074313776) (lf 14832672909) (lf 14832672909)) (node (lf 8389615675) (lf 134148203610148) (lf 8389615675) (lf 8389615675)) (lf 864780749122306076)))) (node (node (node (node (lf 1597573) (lf 123156241842216) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 123151745450024) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092016033906830) (lf 1004413779926663224) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139105067180221) (lf 115454224498724) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 7453250302387237781643) (lf 1135024764781297750) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1089971177395601554) (lf 95665028497454) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12691792317210438565912) (lf 1098993770618060882) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3195149) (lf 972885277557686320) (lf 3195149) (lf 3195149))) (node (node (lf 83418980732527781374738436) (lf 8043744265628499492880) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 102816351084699) (lf 860288693024784392) (lf 102816351084699) (lf 102816351084699)) (node (lf 1153045214564942040) (lf 747674507178983436) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260743) (lf 1098986069003206724) (lf 3260743) (lf 3260743))) (node (node (lf 103914386137229) (lf 102265050841116) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630279) (lf 105015708942372) (lf 1630279) (lf 1630279)) (node (lf 16846332147) (lf 8707709960891962720276) (lf 16846332147) (lf 16846332147)) (lf 3391869))) (node (node (node (lf 1409392645) (lf 15033720928) (lf 1409392645) (lf 1409392645)) (node (lf 31338833158153) (lf 11677859886) (lf 31338833158153) (lf 31338833158153)) (node (lf 133605361344659) (lf 1004418178241675324) (lf 133605361344659) (lf 133605361344659)) (node (lf 1056863) (lf 990883183661023270) (lf 1056863) (lf 1056863))) (node (node (lf 9731956875) (lf 7600761199080276983824) (lf 9731956875) (lf 9731956875)) (node (lf 3825508373) (lf 7896134310629814681664) (lf 3825508373) (lf 3825508373)) (node (lf 138003407855819) (lf 6124985639985762959368) (lf 138003407855819) (lf 138003407855819)) (node (lf 3391773) (lf 990907372917112880) (lf 3391773) (lf 3391773))) (node (node (lf 963870385950048390) (lf 117653515862040) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723839311901) (lf 1004403881369075724) (lf 68723839311901) (lf 68723839311901)) (node (lf 133056612024482) (lf 1062926485121794060) (lf 133056612024482) (lf 133056612024482)) (lf 3227987)) (node (node (lf 188431) (lf 864776895999770652) (lf 188431) (lf 188431)) (node (lf 1777861) (lf 122610311200804) (lf 1777861) (lf 1777861)) (node (lf 2023543) (lf 8117513229723985657876) (lf 2023543) (lf 2023543)) (lf 927831143100301328))) (node (node (node (lf 4765048839) (lf 102265520816186) (lf 4765048839) (lf 4765048839)) (node (lf 25841409253391) (lf 12885819456) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133264076869) (lf 1099000917779185732) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023647) (lf 1062942977795948586) (lf 2023647) (lf 2023647))) (node (node (lf 44531361882121) (lf 113259361976336) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107957927) (lf 9298140903429819285568) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718556701) (lf 1098953083654012936) (lf 68725718556701) (lf 68725718556701)) (node (lf 3424553) (lf 9002902918560800620594) (lf 3424553) (lf 3424553))) (node (node (lf 3959644179) (lf 1135002771930857496) (lf 3959644179) (lf 3959644179)) (node (lf 1564859) (lf 1004400583371014164) (lf 1564859) (lf 1564859)) (node (lf 16040943819) (lf 765693303735009300) (lf 16040943819) (lf 16040943819)) (lf 3490139)) (node (node (lf 8191210140627507527822) (lf 8265105201110486532124) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15772377291) (lf 891806191083634730) (lf 15772377291) (lf 15772377291)) (node (lf 17248985273) (lf 972870983906312228) (lf 17248985273) (lf 17248985273)) (lf 105564055535640))) (node (node (node (lf 9731907719) (lf 113260637323342) (lf 9731907719) (lf 9731907719)) (node (lf 35737416622097) (lf 14630649946) (lf 35737416622097) (lf 35737416622097)) (node (lf 103367511432038939215151126) (lf 1004423676739420234) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105537) (lf 891813885987192880) (lf 2105537) (lf 2105537))) (node (node (lf 5570453523) (lf 7084387473004291375120) (lf 5570453523) (lf 5570453523)) (node (lf 4362543129) (lf 1008926169741606996) (lf 4362543129) (lf 4362543129)) (node (lf 1135030266232520860) (lf 1062924286098276360) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3375425) (lf 972878680488017976) (lf 3375425) (lf 3375425))) (node (node (lf 51131384569869) (lf 123151745450008) (lf 51131384569869) (lf 51131384569869)) (node (lf 1597507) (lf 1004418175557320724) (lf 1597507) (lf 1597507)) (node (lf 7449731119) (lf 7748434233061047418900) (lf 7449731119) (lf 7449731119)) (lf 3244397)) (node (node (lf 15100813457) (lf 95663149137960) (lf 15100813457) (lf 15100813457)) (node (lf 120959836651660) (lf 134155384815664) (lf 120959836651660) (lf 120959836651660)) (node (lf 16980599003) (lf 97861903990820) (lf 16980599003) (lf 16980599003)) (lf 963859940924637212)))) (node (node (node (node (lf 1597575) (lf 12215148598) (lf 1597575) (lf 1597575)) (node (lf 100067236438178) (lf 1008923970718318632) (lf 100067236438178) (lf 100067236438178)) (node (lf 62128917192721) (lf 1004421476508172344) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104664527069) (lf 972892974139195428) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1206980094371930122) (lf 1135030264486920288) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 3825623077) (lf 1008901981559586862) (lf 3825623077) (lf 3825623077)) (node (lf 15101272279) (lf 1062968272133914712) (lf 15101272279) (lf 15101272279)) (node (lf 3375377) (lf 108857020432432) (lf 3375377) (lf 3375377))) (node (node (lf 10000416900) (lf 1008885488885170192) (lf 10000416900) (lf 10000416900)) (node (lf 9224227824150620029082) (lf 945830694914506760) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1153045214564909216) (lf 828739301008605196) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3195211) (lf 8117540277710028996676) (lf 3195211) (lf 3195211))) (node (node (lf 6936696433977169445004) (lf 117658213859356) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12027736546106338197510) (lf 107764957872164) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577880243) (lf 7969876226739257507860) (lf 16577880243) (lf 16577880243)) (lf 3383707))) (node (node (node (lf 4630683653) (lf 16912769148) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 123157516910646) (lf 1400875) (lf 1400875)) (node (lf 1089990970752647314) (lf 1099000917242314812) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 974959) (lf 828753596270444582) (lf 974959) (lf 974959))) (node (node (lf 11745222795) (lf 702640714223419408) (lf 11745222795) (lf 11745222795)) (node (lf 7852236837) (lf 9298086860234290741312) (lf 7852236837) (lf 7852236837)) (node (lf 9224371956933029609626) (lf 6936642379230459625480) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3359007) (lf 1062968266563715120) (lf 3359007) (lf 3359007))) (node (node (lf 48932092846089) (lf 11677319192) (lf 48932092846089) (lf 48932092846089)) (node (lf 139100906021021) (lf 1004418175020449804) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852564549) (lf 828743699055018004) (lf 7852564549) (lf 7852564549)) (lf 3391829)) (node (node (lf 1319055) (lf 864776897878818844) (lf 1319055) (lf 1319055)) (node (lf 118760544960648) (lf 134148203995172) (lf 118760544960648) (lf 118760544960648)) (node (lf 2023607) (lf 9002983966861419020308) (lf 2023607) (lf 2023607)) (lf 963877532305375248))) (node (node (node (lf 11208351879) (lf 102265521045562) (lf 11208351879) (lf 11208351879)) (node (lf 96218744414351) (lf 119860592590926) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972254741) (lf 972886377539240006) (lf 48933972254741) (lf 48933972254741)) (node (lf 1827007) (lf 7969822195638356869162) (lf 1827007) (lf 1827007))) (node (node (lf 82209907429036952849072136) (lf 123154966773776) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9076653869361651925158) (lf 981897974504915022) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12839492372788973043740) (lf 7231871349203642138632) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3457327) (lf 7969939293626715226162) (lf 3457327) (lf 3457327))) (node (node (lf 12550643867) (lf 100063074762776) (lf 12550643867) (lf 12550643867)) (node (lf 96716463925156082222497824) (lf 1004406080929234964) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15772246187) (lf 846758097833033748) (lf 15772246187) (lf 15772246187)) (lf 3277149)) (node (node (lf 4362346525) (lf 9298167905236374257692) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 1099000916034355242) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2105561) (lf 107756703318052) (lf 2105561) (lf 2105561)) (lf 117660831105048))) (node (node (node (lf 1812045835) (lf 117660831105108) (lf 1812045835) (lf 1812045835)) (node (lf 62126769446953) (lf 16912449648) (lf 62126769446953) (lf 62126769446953)) (node (lf 118211661586583) (lf 118760074313808) (lf 118211661586583) (lf 118211661586583)) (node (lf 3219847) (lf 990893079265738800) (lf 3219847) (lf 3219847))) (node (node (lf 14161191059) (lf 7896071233846752313360) (lf 14161191059) (lf 14161191059)) (node (lf 12886417590) (lf 1135030259721961556) (lf 12886417590) (lf 12886417590)) (node (lf 778327) (lf 9002812823478508863496) (lf 778327) (lf 778327)) (node (lf 3506497) (lf 9002956965054864048184) (lf 3506497) (lf 3506497))) (node (node (lf 85837127663780156267462668) (lf 117655261069336) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 680003) (lf 990873288258060308) (lf 680003) (lf 680003)) (node (lf 131407344681134) (lf 7231952420594004721684) (lf 131407344681134) (lf 131407344681134)) (lf 3285391)) (node (node (lf 352291) (lf 102260219002920) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 882810542271004722) (lf 1695823) (lf 1695823)) (node (lf 16846250203) (lf 101160438923300) (lf 16846250203) (lf 16846250203)) (lf 1134996726765027356))))) (node (node (node (node (node (lf 90119) (lf 95668450738216) (lf 90119) (lf 90119)) (node (lf 2751766533) (lf 113255335444520) (lf 2751766533) (lf 2751766533)) (node (lf 131405532717255) (lf 1004423675128807474) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727329366077) (lf 107757508788260) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 9597722763) (lf 10939662420) (lf 9597722763) (lf 9597722763)) (node (lf 92487031319406406267060242) (lf 7600923345159537033262) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 9076798001593970114710) (lf 134148203995216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3318163) (lf 103359462211632) (lf 3318163) (lf 3318163))) (node (node (lf 14161436819) (lf 927820693713305616) (lf 14161436819) (lf 14161436819)) (node (lf 94902964506261946789871642) (lf 9298167939321234718810) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827023) (lf 972852292208951304) (lf 1827023) (lf 1827023)) (node (lf 3227973) (lf 9002893916859104002108) (lf 3227973) (lf 3227973))) (node (node (lf 103914386186381) (lf 85767544438812) (lf 103914386186381) (lf 103914386186381)) (node (lf 1613893) (lf 105014500835364) (lf 1613893) (lf 1613893)) (node (lf 111225898279995991998988336) (lf 7231970434992514236436) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3539313))) (node (node (node (lf 1597587) (lf 13826023502) (lf 1597587) (lf 1597587)) (node (lf 31338833174565) (lf 100067235512366) (lf 31338833174565) (lf 31338833174565)) (node (lf 102158438020456222141603906) (lf 882810542942093372) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9445872513900345131196) (lf 765703201487142950) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 86321394720901) (lf 79170474541072) (lf 86321394720901) (lf 86321394720901)) (node (lf 7852236851) (lf 864791191529979958) (lf 7852236851) (lf 7852236851)) (node (lf 104576584825608357357961290) (lf 1099000919389798492) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3375385) (lf 972888576092618800) (lf 3375385) (lf 3375385))) (node (node (lf 5838675991) (lf 1008892084880637976) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026781) (lf 1004423672310235144) (lf 35738222026781) (lf 35738222026781)) (node (lf 106994141370981130044981282) (lf 990868890009862156) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359055) (lf 1098997064119550032) (lf 3359055) (lf 3359055))) (node (node (lf 8117414157133615890572) (lf 7084333436405832597532) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 963883583311200390) (lf 6375997476) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2007157) (lf 7748542319452104507412) (lf 2007157) (lf 2007157)) (lf 878287698908119056))) (node (node (node (lf 10000375941) (lf 864791194952532022) (lf 10000375941) (lf 10000375941)) (node (lf 837765199679471754) (lf 12483166266) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 48933972369429) (lf 1004418178778546244) (lf 48933972369429) (lf 48933972369429)) (node (lf 2105567) (lf 9002983976757023670310) (lf 2105567) (lf 2105567))) (node (node (lf 7600842263877932630150) (lf 981863889644093456) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11363716799950965997588) (lf 1135012667535818816) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 53332555816989) (lf 74770012209160) (lf 53332555816989) (lf 53332555816989)) (node (lf 3178789) (lf 6936804531906789441586) (lf 3178789) (lf 3178789))) (node (node (lf 84628054252200188107210760) (lf 688152) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138551150198940) (lf 1099000914021089292) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315742795) (lf 972858889278357524) (lf 7315742795) (lf 7315742795)) (lf 3490135)) (node (node (lf 1564827) (lf 927827292662120476) (lf 1564827) (lf 1564827)) (node (lf 12175256455500754599946) (lf 1004406082137194534) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577896665) (lf 846767993437601828) (lf 16577896665) (lf 16577896665)) (lf 89619862257680))) (node (node (node (lf 13745036271621) (lf 105564055928896) (lf 13745036271621) (lf 13745036271621)) (node (lf 1071961176664260774) (lf 15033172052) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 111057050402890) (lf 64327135043605) (lf 64327135043605)) (node (lf 8657969249) (lf 846774590507466800) (lf 8657969249) (lf 8657969249))) (node (node (lf 720655664502898824) (lf 7084333429808762830864) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4362543159) (lf 8265123242996786741326) (lf 4362543159) (lf 4362543159)) (node (lf 16980353243) (lf 801715503818473480) (lf 16980353243) (lf 16980353243)) (node (lf 3424567) (lf 9002857885863061717048) (lf 3424567) (lf 3424567))) (node (node (lf 14698373275) (lf 981890277923356696) (lf 14698373275) (lf 14698373275)) (node (lf 106115557171361) (lf 1004411578487455764) (lf 106115557171361) (lf 106115557171361)) (node (lf 1639378441399517284) (lf 972858889278455828) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3473761)) (node (node (lf 4362346513) (lf 13825065000) (lf 4362346513) (lf 4362346513)) (node (lf 14832722061) (lf 107764957872176) (lf 14832722061) (lf 14832722061)) (node (lf 8389615731) (lf 118753161773092) (lf 8389615731) (lf 8389615731)) (lf 13087506460)))) (node (node (node (node (lf 1138821) (lf 10939433000) (lf 1138821) (lf 1138821)) (node (lf 56628003282983) (lf 1135020364117164072) (lf 56628003282983) (lf 56628003282983)) (node (lf 999912930287337614) (lf 882806688410271800) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139105067245805) (lf 108857020432420) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 11476787339) (lf 1008923975214694486) (lf 11476787339) (lf 11476787339)) (node (lf 133603213598867) (lf 8265006131814288850990) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332287348761) (lf 1004421478253002834) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293449) (lf 909834881834975280) (lf 3293449) (lf 3293449))) (node (node (lf 46731190542357) (lf 1008885487811330064) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001394393267) (lf 122604673597448) (lf 138001394393267) (lf 138001394393267)) (node (lf 106390194929471084095537184) (lf 882782497342259212) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3162439) (lf 9002983988851651575868) (lf 3162439) (lf 3162439))) (node (node (lf 121506840682645) (lf 1134992876326158364) (lf 121506840682645) (lf 121506840682645)) (node (lf 11953940565910645915652) (lf 12818186276) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852679219) (lf 7748479269057321205780) (lf 7852679219) (lf 7852679219)) (lf 3449251))) (node (node (node (lf 1409359877) (lf 14362894422) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174537) (lf 11677630510) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438020456222074355730) (lf 1004413780195098684) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9445872510601273245884) (lf 91264834207782) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 3154255887) (lf 85771570872336) (lf 3154255887) (lf 3154255887)) (node (lf 4094107685) (lf 864793388674187322) (lf 4094107685) (lf 4094107685)) (node (lf 121510733439179) (lf 7231754255613330292744) (lf 121510733439179) (lf 121510733439179)) (node (lf 3490073) (lf 120952453726256) (lf 3490073) (lf 3490073))) (node (node (lf 12282159239) (lf 105557411561496) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860061) (lf 105012755988492) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 828739302619283468) (lf 1990851) (lf 1990851)) (node (lf 3244369) (lf 9003002018643323879512) (lf 3244369) (lf 3244369))) (node (node (lf 221207) (lf 819740899725983772) (lf 221207) (lf 221207)) (node (lf 1777863) (lf 118760074313764) (lf 1777863) (lf 1777863)) (node (lf 13724936101522781798484) (lf 972858889278717972) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 819744752043212816))) (node (node (node (lf 1543577607) (lf 1008906383028650038) (lf 1543577607) (lf 1543577607)) (node (lf 8633913991695749628042) (lf 117660629778496) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135158341) (lf 1004423676336767044) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056415) (lf 882798990016774186) (lf 2056415) (lf 2056415))) (node (node (lf 26939175854089) (lf 95667175669776) (lf 26939175854089) (lf 26939175854089)) (node (lf 93694038668630720082395158) (lf 9298122889031309770816) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725987057749) (lf 74772159692808) (lf 68725987057749) (lf 68725987057749)) (node (lf 3326245) (lf 9002857882564526833714) (lf 3326245) (lf 3326245))) (node (node (lf 1946378251) (lf 917528) (lf 1946378251) (lf 1946378251)) (node (lf 516151) (lf 1004393986301149204) (lf 516151) (lf 516151)) (node (lf 16846266603) (lf 7231871355800711905300) (lf 16846266603) (lf 16846266603)) (lf 3359067)) (node (node (lf 1826967) (lf 85769423847452) (lf 1826967) (lf 1826967)) (node (lf 14698537163) (lf 105014769352746) (lf 14698537163) (lf 14698537163)) (node (lf 16577667257) (lf 990883183660941348) (lf 16577667257) (lf 16577667257)) (lf 1597464))) (node (node (node (lf 9740061028098481635332) (lf 963883583041880142) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 35737416622121) (lf 123159664394326) (lf 35737416622121) (lf 35737416622121)) (node (lf 48934106587207) (lf 972888576562495562) (lf 48934106587207) (lf 48934106587207)) (node (lf 17249050849) (lf 1098976173398310960) (lf 17249050849) (lf 17249050849))) (node (node (lf 87970662154376) (lf 9297942718657935556624) (lf 87970662154376) (lf 87970662154376)) (node (lf 35737953558553) (lf 981902372551442516) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101304989) (lf 74772159791112) (lf 15101304989) (lf 15101304989)) (node (lf 3506491) (lf 9002893914660080746552) (lf 3506491) (lf 3506491))) (node (node (lf 33537050976269) (lf 113255335444504) (lf 33537050976269) (lf 33537050976269)) (node (lf 9445602264933595545760) (lf 122605479264276) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1957999) (lf 6936777493816350752788) (lf 1957999) (lf 1957999)) (lf 3162467)) (node (node (lf 12953329821) (lf 15033172008) (lf 12953329821) (lf 12953329821)) (node (lf 15906414733) (lf 122610311200816) (lf 15906414733) (lf 15906414733)) (node (lf 8255135803) (lf 828760191729549348) (lf 8255135803) (lf 8255135803)) (lf 927848736091652124)))) (node (node (node (node (lf 1138823) (lf 10939662376) (lf 1138823) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 7516880936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62128917192783) (lf 101161445752888) (lf 62128917192783) (lf 62128917192783)) (node (lf 141304224719069) (lf 118753162035236) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1155085) (lf 1008926174237950042) (lf 1155085) (lf 1155085)) (node (lf 1089973376418857106) (lf 8265105211006091182126) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12691792317210438565912) (lf 1099000918718709842) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3244301) (lf 990899676335603760) (lf 3244301) (lf 3244301))) (node (node (lf 85771907383428) (lf 8265105194513416765456) (lf 85771907383428) (lf 85771907383428)) (node (lf 138001260109995) (lf 1004403881100640264) (lf 138001260109995) (lf 138001260109995)) (node (lf 1013431976714764448) (lf 747674509326467084) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293511) (lf 7969939303522319876164) (lf 3293511) (lf 3293511))) (node (node (lf 121506572181645) (lf 105563585773596) (lf 121506572181645) (lf 121506572181645)) (node (lf 47834057990151) (lf 122607894986788) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443662547) (lf 9002857866071852417044) (lf 16443662547) (lf 16443662547)) (lf 3416479))) (node (node (node (lf 2483134469) (lf 15033983072) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061833) (lf 138550143057966) (lf 31339370061833) (lf 31339370061833)) (node (lf 1089990970954113218) (lf 972882535489667132) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1007735) (lf 1062940778772693030) (lf 1007735) (lf 1007735))) (node (node (lf 9731956871) (lf 702640712344371216) (lf 9731956871) (lf 9731956871)) (node (lf 7852204069) (lf 8043708263219759530048) (lf 7852204069) (lf 7852204069)) (node (lf 9224371956933029675210) (lf 666607514862911496) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440925) (lf 1062964968028782640) (lf 3440925) (lf 3440925))) (node (node (lf 31337759285257) (lf 123151745089560) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107741) (lf 1004406080392364044) (lf 8389107741) (lf 8389107741)) (node (lf 7852630117) (lf 747678904554389524) (lf 7852630117) (lf 7852630117)) (lf 3277139)) (node (node (lf 86441664369572614215221262) (lf 7896071240443822080028) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14564237449) (lf 129755190755364) (lf 14564237449) (lf 14564237449)) (node (lf 7986667575) (lf 9002956945263654748180) (lf 7986667575) (lf 7986667575)) (lf 89619862028304))) (node (node (node (lf 9597689991) (lf 107214866645050) (lf 9597689991) (lf 9597689991)) (node (lf 61026049810471) (lf 138551351017536) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327672078421) (lf 909835982755938374) (lf 64327672078421) (lf 64327672078421)) (node (lf 2023615) (lf 1098971775351783466) (lf 2023615) (lf 2023615))) (node (node (lf 44533509398541) (lf 9664364560) (lf 44533509398541) (lf 44533509398541)) (node (lf 101717107859607) (lf 1008911877164236864) (lf 101717107859607) (lf 101717107859607)) (node (lf 12839492374438441861204) (lf 747672308155727880) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3162411) (lf 7969903264829696196658) (lf 3162411) (lf 3162411))) (node (node (lf 6107389979) (lf 100061195714584) (lf 6107389979) (lf 6107389979)) (node (lf 1564855) (lf 860288693830090772) (lf 1564855) (lf 1564855)) (node (lf 16040943787) (lf 6936741465019331723284) (lf 16040943787) (lf 16040943787)) (lf 3539291)) (node (node (lf 1318945) (lf 8265123215508996046876) (lf 1318945) (lf 1318945)) (node (lf 15772246155) (lf 93464864358442) (lf 15772246155) (lf 15772246155)) (node (lf 2007257) (lf 97859890708516) (lf 2007257) (lf 2007257)) (lf 113262784528408))) (node (node (node (lf 9731907717) (lf 113262784806990) (lf 9731907717) (lf 9731907717)) (node (lf 62126769446959) (lf 138553095848026) (lf 62126769446959) (lf 62126769446959)) (node (lf 103367511432038939215052822) (lf 1099000918181838922) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17248821441) (lf 909828284765110320) (lf 17248821441) (lf 17248821441))) (node (node (lf 10134659219) (lf 837748703044780048) (lf 10134659219) (lf 10134659219)) (node (lf 3825541145) (lf 119854284357716) (lf 3825541145) (lf 3825541145)) (node (lf 1826911) (lf 1098953083654111240) (lf 1826911) (lf 1826911)) (node (lf 3408193) (lf 1062950674377605176) (lf 3408193) (lf 3408193))) (node (node (lf 85835946946058649289785356) (lf 7516880920) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 565315) (lf 972882532805312532) (lf 565315) (lf 565315)) (node (lf 16040943823) (lf 7969795161945964691476) (lf 16040943823) (lf 16040943823)) (lf 3260781)) (node (node (lf 15101075617) (lf 1008901980485435432) (lf 15101075617) (lf 15101075617)) (node (lf 129755929673868) (lf 860288695843356722) (lf 129755929673868) (lf 129755929673868)) (node (lf 16980598971) (lf 972875381952888868) (lf 16980598971) (lf 16980598971)) (lf 981874339434151964)))) (node (node (node (node (lf 1204363) (lf 13087719478) (lf 1204363) (lf 1204363)) (node (lf 95668720124038) (lf 1008926169741606952) (lf 95668720124038) (lf 95668720124038)) (node (lf 1513271053890756686) (lf 1004423675531460664) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 139104664527037) (lf 1098993765584617508) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1206980094170578948) (lf 702640708586242064) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 3825623061) (lf 1135002771931398190) (lf 3825623061) (lf 3825623061)) (node (lf 1777879) (lf 1098997069152944216) (lf 1777879) (lf 1777879)) (node (lf 3457297) (lf 972886377069330480) (lf 3457297) (lf 3457297))) (node (node (lf 85771907383428) (lf 85764591550488) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150619963546) (lf 1004418174752014344) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843877) (lf 846753699786522636) (lf 843877) (lf 843877)) (node (lf 3244363) (lf 9002983993249698086980) (lf 3244363) (lf 3244363))) (node (node (lf 8117288054694580748428) (lf 119857237147676) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736550504384708614) (lf 122608700391460) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846315731) (lf 8117450179329202356244) (lf 16846315731) (lf 16846315731)) (lf 3408255))) (node (node (node (lf 4630814725) (lf 16913031292) (lf 4630814725) (lf 4630814725)) (node (lf 10994736881380318601250) (lf 12214730806) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8929206034056095482002) (lf 107758515519556) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 115457138689183988937637950) (lf 7969822193439333613606) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 13892706443) (lf 9664004112) (lf 13892706443) (lf 13892706443)) (node (lf 7852236821) (lf 963875879145603136) (lf 7852236821) (lf 7852236821)) (node (lf 9224371956382669815962) (lf 7231790284410349322248) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3408159) (lf 1098997064119550000) (lf 3408159) (lf 3408159))) (node (node (lf 84626873552489231146975240) (lf 12214255640) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 139101174472861) (lf 972882532268441612) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852564517) (lf 846758097832935444) (lf 7852564517) (lf 7852564517)) (lf 3424597)) (node (node (lf 1564833) (lf 9298023790048298139676) (lf 1564833) (lf 1564833)) (node (lf 1663051) (lf 134155384815652) (lf 1663051) (lf 1663051)) (node (lf 16577880279) (lf 9003001981259928535060) (lf 16577880279) (lf 16577880279)) (lf 981874338628845584))) (node (node (node (lf 13355835527) (lf 1135009371618508858) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971431) (lf 123159127523406) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610133) (lf 990900776048754758) (lf 64327403610133) (lf 64327403610133)) (node (lf 9445859000902036996286) (lf 882798990822244394) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 82209907429036952849055752) (lf 9664593936) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9076653869361651925142) (lf 1008919572671791182) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12839492374438441811996) (lf 747672310303211528) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 3162419) (lf 8117540267814424346674) (lf 3162419) (lf 3162419))) (node (node (lf 14698127515) (lf 102260219002904) (lf 14698127515) (lf 14698127515)) (node (lf 96718788228421268288241712) (lf 882810540257738772) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1941613) (lf 882786895388868628) (lf 1941613) (lf 1941613)) (lf 3318163)) (node (node (lf 6509830173) (lf 11677319208) (lf 6509830173) (lf 6509830173)) (node (lf 14832722117) (lf 105015306240048) (lf 14832722117) (lf 14832722117)) (node (lf 2105529) (lf 108856349163556) (lf 2105529) (lf 2105529)) (lf 123156241842200))) (node (node (node (lf 2885787659) (lf 119857706909780) (lf 2885787659) (lf 2885787659)) (node (lf 62125695639569) (lf 7084369475098456277038) (lf 62125695639569) (lf 62125695639569)) (node (lf 9076798002144061571270) (lf 118753631862864) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227907) (lf 1062950674377408560) (lf 3227907) (lf 3227907))) (node (node (lf 12013723795) (lf 8043645186436697161744) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 8265123247394833252438) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 828737103596027912) (lf 778319) (lf 778319)) (node (lf 3522881) (lf 8707836081472738623544) (lf 3522881) (lf 3522881))) (node (node (lf 85837127663781805736230924) (lf 123152819290136) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1614019) (lf 1004423673115541524) (lf 1614019) (lf 1614019)) (node (lf 62129856946225) (lf 828743700665794580) (lf 62129856946225) (lf 62129856946225)) (lf 3375473)) (node (node (lf 417827) (lf 927847081589604392) (lf 417827) (lf 417827)) (node (lf 44535523139655) (lf 891810589130145842) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846250171) (lf 972878680487821348) (lf 16846250171) (lf 16846250171)) (lf 327715))))))
set_option maxRecDepth 524288 in
private def p24413 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x104a16ec35705b90b861ab82e085c70d5c1714437870a10da190c35506410c6e1aa831a86330d5418c422184020882126c20304990a461028290852b081414a443f870a10fa21cc3850871086e100821a890f141424344858a0a1212241c50509050b7e1ab82de9e830d547a04299840a0a62149c20505250a5e1028296849f080c127443d870a10f223fc50508fd1206282848086db0d4c1b6436f86a60dba28cc5010a3112fe28184be8977140c25d44b98a0612e225ec5030979145e28085168a2b140428a451b8a02146a1d3c381074d3fee1c28ffa9fe3080c7f845338a6640227e7c1ef1f9d3d962828f649f1308147c44f6f86ae3dba16bc20105ad40ee0558fd0a07303b402e821ea06f050c81ac7650d571e3c355503384ca030405c80788d7f1afc0db46d58f1e1b52818c04b022d1d1e3b587468dcf1e3c373502f8e161e2a816c11b205707bc1b850298cbe098c0ea43a780c60e9a05ec0c1017a00a21c7c377071d409e00e821ea04b13e4335850ea04319ac24884d1021e2b4c7d49020a047408c222845f08b6366a811d02308a6113c6ce50239b66119c78b443b870a10ea6a7cd4f1c86119c6a94d4f88be116c6a7502183ba0c9c0a8817aa03f114c78c501d83be406e3b6817b0d771c0435d500d83d6403280cc8bf050227c280bc1570bde109425550158bee0c6a289c4f90a252b4e27c81df09a2143a566cac5159a1094569501380b6010c03c50119b423c7c2238f1a9e1736fc79084511e5910ee2d1843a9e0f365c78584511e0d403e74d8d6d08a23ae221dc1070875403627c866b0a1e3e4c1b144a982a61094254500b8706157429a5009803a088218ec3550639401e07e843ca00b005400e8078a007006403c5001a00211242208e0aa003387422a8e089fff19142a6862a9ffb016c1104ffb8a06141421b4ff9870a03f421d4ff78bee0c727fac67106dd3d5e1c2843a8d1f1d7c347421d8402087236dc0af069e15cc333841d1f2e16247ab86da84b702bc12d431f86aa0c7a7f9c3550bee0c7a7f8c55d01260932135c35904d50dae1a981ef06d53fbe1338fed8af214d224cc46f09310e2e1bb838a9fd707f403f824286e719dc1b94fe98a9207f403f8fc504861cdc3494fe79ab633a409c8e7a9fcb19843044fe386aa16542cc83209ea70dec2a58f531fbd3f8601c83909fbf07f40428242872314e41c846d78a7215241bb81fd00fe00e412186d707211c2e3af870a8d4b1bcc3524fdd822605ea7edc6710c553f663b38fd78f061e042c44fd58cee07dc1b84fd38ae60d4413c80af04b13f4605c80ea9f9f0cfc7e6c67106e13f2e27c8667083a14427e4c1f306e13f1e1bb853907193f1603f8f769f8717c4336865e9f830e042838505074d3efe0fa8fa28a3b19dc28e46df8b9a177c32f40ef8f221b7a074c0ef037a03a228ec50103ee14726e4c233045a3722716cddd045238b27dec107087d0b461a782d09f771a2c3824f8f86963e3a7dcc03307193ede16a8f449f6b00a47a4828d05bd3ece2198adc9f631e7436d4faf82723eb669c82291a953eae27c851102f23ea63b18fa78f2e1ad22f9c5891eae1c9a2f8c5f30be214d27d2c1f31f4702e40764fa19bc638bc1148cee9f3f15542be421f8402087a7a2c2011e893e761a9867505f60dca7cdc35306e53e661c081f301da017c05d83a69f2f15cc106825a8823141c06284109f2b13e40f58f8f0a223e4e37e87698ed61da27c8c1f301d93e3e0f583649f1b17bc0ab83089f17140c1aa86010cbd3e262d181070529069e05c81f301c906960d281b9034d1dbe293876f0acd3e1e2a18055073d3e161148f83841201b4364c6c90d171e4c3454f8181f63dfe0238f7d832a045a7bdc7750d951d063a0879d0d4d3de630285669eef00b406a809a9eeb19ec381476f8ee61e443b74f73871a159c7b6c7070eeb1e343ba41918322038c05646d79eda1b5a7b8c2ab1e013dbe2e1813305bd1c6e38d8f6d8f221c0a7b5c19702313da629e803d08ce0e427b3c5a10c020a5a7b2c5c30266120a7b1c71b0f221a4a090c5c50ba2197a08dc1210022046a7b0c5010a3915a62e585dd0cbd0b5e16b8061044115962b485210ac93d7e07b81169ebb151c2b34f5b8a6a15f42ca865e81ef03e407b81d4882315ec208426986b209a2317c5070af61052316c62d0c8218ba79ec2051e793d6628384108e2f1d7c38b4f578f3a1dfa387c7910e3519ee33d870e8e6f1e4436b47118cfa1c72002c0050006152412046838d061cda33ec67d0e213d5638f878d0e693d4e1e486870db13d462b3871b0f221dca391c6610b1109961ac82648d0f1a1c39146d18f221b427a7c0fd023d037e06f8f4d8ece1a7e3c1869e9e9704b409880289e9304bc095802886e30d4c1b84f478bea057c25d4f4580c608827a1c503079e10427a0c33903de0dc21b1c34b06c53cfe07d82949e7b03ec2cc82949e7305740ad8f389d8f06f40e281a2841307e4104422384020a2c1114def9bde3b1c79e8e05053a3b3a6f7cdef05660a6c1578df89e6f3cdc15982af1bd93cf615082b71be13cee6ed82ab1ccd3b1e6f78ec69e7303ec014852f052d37be79c82a7057a37ba79cce0105463b32472c2770502239279bcdd9057a3a02763cdfb1d8e0aac7734f35808e047a799c37708ba0e2a798c1eb06c1) (q (ReplayFast.packedGroup 6 0x2b2066c151069a076c0678177019a034c35e86ab027d033e35b86b30d561a14067813ea1eb43d40b18290a1c715ec87150fd84ca072c17150f59f1243d414950fb8ab6093287cc10d03b205ea86bd0d702f543de1558cf6a1eb168425d47298e521d9a879c2851f1943c61428308a1d3133c0f290e8a1df40a47f250ed81f60a42875c133090943a624890e78a1e40a430450e5870a0e0c25c50e3818a09aa870c5b705a1437e2088ff12085436e1e790daa1bb16b40898dbea08b411406e50db8c82191425e90d9838a3d6286bc6b90ddd435635d8608a1a7011c05646b589a61ad2808c069202143460a984aaa19f071425e50cd81a605fa865c20d05d238a2821c0c52085432604d90c78d361c32843c70d0719002e121805100161b62085c10b210d19fe38f867ea18b0e8420950c3a11a0d927cbc0431f2e00a2860c043217f3e5c03c50bda052143a85dc1c501d942e635586f906c941c62fa907087470e8c207503583be1244087903515a541560f59054a16f049c2128472a16b043c0bc50b38ea21d8a858d05b1f1d42be21284a6a15b1ae437e415b8162036a0acc15902b600a27e6c1f31f9942ae2899035a06a0522854c69b0ef515d62ba84008b3b167432f50a78dfa1da428950a58072027a7c2c0af0ae63e12851c3350cca0d8a850c4d30cc60e6284fc553049142763be86f6a0fb19bc83e509b82be41c23c2c7850b0d42662899035028d425e33784ed20a14256132826b0af20932849c06501d941be276866f20dd4246367870ca11f3d34289508d8d5e051a845cf4905c1422630084bea10f05340bd50538ae2414a842c24504cd420e1b1905b01b50a3e2fd8161051e0c823ccc3dd07ed1aee35d8798a103055c256507f80b6087a83ec1f109e2146a83dc4ed0a3541e60af84bca0ef157c1fd5075838a039a839c153099a17ac2565071879e12f2837c1f70a3541b605581ed20b941ae1e78410a0d302ac0754fb983e23ee2833c1670c0212f2832c3a1081d418e087817a8eaf0e84209865309091ac60a086b10ead41860ef8398a0bf19a41b1505d817603aa82dc6a10df9416605c8268a0af19ac1b150558cd60d8c7c98398a0a702c420047878dfe1e1a828c1f50a35413e7d386a8a09b0be413d835c8f0b1e1428946af8d5e1bf2825ccf70c0a33d2824c1530bd6411e21284aa8f0b1da43c250458e4e1a72821c57b04d141066788ced08b633da81fc0dd0d46162281ec6830e1140ee287860b20531df43b150179f9640467a680dc86e70d4c1b94fef8156067a7dcc4ef0a353ed605780dc9f5707bc7cd4f9780ae01640ea4f958016149a06fc41d01be3f2a362c1b70d893e1606d85870d471a8c3c34f79802e01e27b9c3a109093d4e05880dc9e73377429e8dec9e67113c6af46f18de21db2798c1070b460a5a716c00d0032047a6e4c35920511e861ab8fb48f3f0ddc7b9479d86b23fba3cdc1df1f551e5e0188f848f2b408c80844a989f612a236dc27f0db51e4e6e48e2c8f2314dc7bc478f84e63e5a3c6c34b1f291e261028f388f0707bc81d476b89f6405a3afc0851ea5096e1a8825a87230ddc1c8451186ee3ee20c8c04103210d961a5836484b30d4412c423f83fa08fa121c1fd048509060fe8240879b0dec1e6439989f214421bcc37907310e7e1bc839e85a70d3c169421783f6085a10ac1fb04290f261bd83c8859f0d3c167428783fe0a1a3aac34b1e610d861a5836086bf0d2c1af435d86960d721c6c37707191c0601e8f3287130ddc1c4442b86fa10aa1cdc37907350e761bc839c884f0df4213442f86fa10ba214c37d085112b627d84ac880313fc20044a789f6129a37fc7010dfd1bc638086f08d631c0435846a38e021a8a0dbc76b036d1ae63b586b88e571dac39546f38ed61d52350c76b0d411abe3b586ae8d9f1bcc367469b8de61a6a348c6f30d21002e3af800a8d331d7c34c47398ebe1ce23c0c7830f011ca63c187288dbb1e0c36e473f8f1e1cfa371c78f0dc51d163c787448efb1e5c3ca47518f2e1d4239ec7970e791b863cb86e08d871e7436146858f3a1a123a7c79d0e9d1c9e3ce87268dd71e7437546e58f3a1b923b8c77d0f111d763be875c8e9b1df43a6475b8f1a1d6a397c78d0e5d1c7e3c6871e8d2f1e3434b474b8f261d2a396c7930e5919e63c886788e631e44398463f8f3e18fa362c7a10c7d1b0e3cd863e8a4f1dc429341b78d8a06da360c6c3036d1af636081b68d0b1af40db400b8d0a002a340c681001519fe33f800a8cf319e400546b583be13e428887630f2e1ad40a8817b0f2a17b430487610f3a1bac1568308860f0d341834309869a0c22255c4fb095511c627e847088eb13f423a447389fa11ca23bc4fd08ed101627f8404880713fc20143c786f60f1a1e5c37b07950f161bd83c4885b0df4216450f89f2143a286c4f90a1940960f59024a02b0d5480a4ff586a63fd21b9c1f706e53ffe3268ffe9ffb08047fe500b8406402a7fbc3551fed401e1c290069f9707a47e54f8f8cd63e3a7efc54b1fbd40260f98fd09f7b168c7de4f6986ee3da27b3c2051ecd3e361a68f8c9f0f0de47c34f4789d63d1a133c35904cd09b61ac826c882b141c20a42478406091a125c203049509261018248896f140c25b43dd87060f7279fc2051e7d103e283840e881b141c20644138a0e) (ReplayFast.packedGroup 6 0x2c40f4908f01b90dee1bd918501ea1a0221fc5050a0610fa8c5cbcb074e31828c4c039013e421e34d9086a30f154c2b65185894a10b28c1c0fb052d2dc62cc8b70a18f2f0c8638390a303124456d517f8c8e07041b882fca2fb01542a1839c8d031a0c340517b8a0a140c21c80191f8145e60cc811aa2ef05ac08d4afd824e0794247866315f340dc2874af7882e2bda4e8c5010a06274457c84c715f91e7e29c879ea2eb140c2839173812615741ee517181f645ae2cc8296a2ab1c241c551498c4213d284cc017015925be280850712ea25bc20b8976a12313cc08d4f6985023da283ac5050a06322a7fdc04b02393fae07d811c9faf16642d94fbd8a02140c4a6894b0986251a7cacfd907313dae24a874b0e093da6334857103ce106c664ccc906c93d56333841d1fb23f2a7a8c66906bd33267eb86fa99734274304443f81fa10fa657c5050a063252652c5971ff5325607e843899170e147de4c3b8c46066427a4c098cc61832278c66f09e244625fbc4c513952f363008167063d2eee0dc9074976f19cc828422385aa088c14a4bab97560aac1568cb2975732e41608cc88d9702042a386ca97470c2c7f84b9986160b541484b918bea12da5c5c0d501412e0e040809a96e30c2c14b4b578102151c1e44b538a923faa5a8c2d504412d2616a8294965f170c84c47798102151c7a883c88da300dc0188cae89bf00fc886421386aa0d4c899419b8336137c368421183f608441098f948da31b443bc8b53058230223bcc6d105560aa45c146d18da21de45a9442d81ea10b23bcc29d0bb22d5a368c2a9056a17645fb442d8b2210b232ec13900dd19462a0803f0719066e26f8b91033619445a482a51731194626f8b9d165e19740cd8b99172a2e441ab8353054e2eec2ed8baf0ca21b44142832515451b465ce8b99054e2eec2ed8baf0ca20d545214651808e110c22a8b508337137c5c88b9d0cba2e545b88bab01ea16445978ba306aa0d4c84f834306822e2c0ca819b169219443688bb68ca300f45d186510c92157c29c8625071e1c2c3bc4bb3832a046a5b8cb2f16e22cbc5d18bb30ef20ab45dd47798ef20d541a9909f06862e2c301861f176e14e42b3c5490acd2ece01e835506a61c2c1568bbb0686187c1c88bb697472f345d5835506a62e8c5d9819b068a18845dd84671692308e07e8f34979b110c2278baf0bb62eea5d1c46316e32d240238b4496a32eac5d980fd1ed52d160ca8f4e8cbb2e44597865d16920d541a9829b179a2e6232ec29f1721137e26f865d165d1b461f883e917662e8c042854b094a10b47aa83ca8cbb45241aa835706a643b414985990da20d0c5d58b9d1692114432883550cba19241a9834103363d1c5d9862507d22e8c2528a64965b3da43bc85668da32eec5a482bf17310856368821489bf0a0c26f85410a7e455226fd17322e2137c5968bc516892cb68b8917309be0b0459644df96a20b0401f914918460e3c381870d0e121cc4352875d16e22f142f08c9f229232548b5835506ae0d4c15d829318760d042c5834302d6066c2158603022a329424784de984711742288c8b0bae32525b8c35506ae0ad4149859918452d468a48b71178a2e0c2278b51007e2d341129090a2d703c48b54f698e163da25e2c35506ae2f128b9c35506ae43b28b8c28306aa0d5c87691551ef70b045af47918a921e4234acf7b0ac51a2e34a868b00d945be38883c8a2db1b6434c8bc2969b2d341ab8359043945ae079835506ae452414c85991929450e8a18208a2d31c5c2935167850209e45445165895e10da8b1c05300dd45862cb8ff8a2bf003400c811ca2bb187c2d9515b85562ff28acc35506ae0d648abc2910032086a8aac35506ae31445e28bfca2a701fc04d51518aba024c12746c98d9208228a7c35706a60bf2365c6c70d9a1b2c38786990eea0f2404d841b0ac54536042854b0795452e040809ea2930d541ab9147820e168c14c513ba28a026a84fc35506b244ea5c3c35506b2427a5a6cb4d170d2f360ca8340978b16641494bc380fe027a5a6cb4d17860a741558bc50bb22f328a2c6970d95450e366870b071945060cb8f34a27f165c89ec61d0b6544ee0458246a27311e47fc51378b2203d4215513581fa04725a6c35506ae0a4c8768599169a0b045e651338c3e0d0a803c597200d44c602d821aa25f0d342f686c2a10719a40f38281210544b601f909187124244104512b84060804133459d8b42167277ccd7f1df20b046fe51298c8a3d822bac0b30ae9449e05581ed03454496028803300de3eec1c5512382ce180425d50e78cc6439a890c6730bc502de05a80b70051447e3399118a0f719bc83d505ba0b60d9288ec1510bda0c2288dc663098a0e6288cc1f10a31445e0fa8f6082b707a420c815aa22b09ac84a86451e81444e37386eca223105c4a2510f89a62862886c541071d40a6814860ca2171bc42875109a21229dc26389a4a2131314269899ea13304cc243414783ca4262082c1e5028d0406082810103a9441e1aa815d03a944160ae831ea207057c1ea84bca203133c248900ca1ff15ec0628412a05f14f41c6902f0b5d438609490e0a103063407b50578116154c1254f4d83d6415a35ec5ef21011ade0f38fd30cd23ec437a83648d67054c2658fdc84333d3406d40c18182086413540cf8082))) (q (ReplayFast.packedGroup 6 0x4ab62d6811308d149fe242927f08fd4aae047824aa55312fc0e18486a54f07940929294a54b17ac0a992a38c121aee35d817aa54304344c3529f8666409294ec663028d40e683f9038a0f3043c0a444eb89d641e294dc10d1f514a662688148a52f1d9439f8468a52b40dc286413382660b8a85ec10d066e428426987650ec61aac7d38141035e47327d4c3371f51302685e8c08a52704a423a502989a6428419b9028a523043408889cea4470434911501da03a0e62947c41d24a14a3690e88dea4a3105c46a51e583ca07844644cd5a3ca386c9288d4297572eac66a528b94f229a433590352513268c834c1ed20d14a1e2708514a50b109423a5283882e48460f29210a503126c875527f825a10f293ec1af0f3549ee0e182e29eaf12f425b81631ead49e63338512a4db04940a1522589c612f2906d22511be483452a5231a4da48c452a826f14690c4618881d4a4ef123c579522f808e48ba908c6672422144a93ac3a10af9450e08181d48ef7059c0b0843c8ee704cc1704215842a1b1a2b1c03f228500162a485630ee61dec39b86cf000a0822939c1bb090949c6191831ca4df1d4437b526da46227c2935c41713dd06a601b81a922a549a601b809d0353451410441878c8a07cc1b880a3030e06a2932c10d027d2eae5d58cc3055233f20d5c417128a40d452c41a983e6191491480b924ca44520bec4d114d105260be81a902fd05160a481ab0289499e0d7817aa4cb193432c86450ca60b5c6e44fa989a642847d4817ea48f22fc20d89e6a45708c41198cfea44348844c0521ba48e27c446f82711469406690d89f12032237a35ac6630d693f467e8922a9197386c15c8d429187232c4619263882e2322930c0610441331611b822b198948ae91580eaa4970224925525f9272285c2488a22a4bb139c312406380c6087a92dccd1045a373292cc051243133565d58cd4a4af2aec20c8ad6862307141888264a133003484c525585ee494e17a89e4a4a30ab46fa524f91ba09fc4f7524d93d209fc46b524b830e02b2923d24704e609fc4675249927a09cc49546d38da61c5c7c35247917e09e44ef524583d6429a921c2ef05e227921cfc7030cf60e7a84ac02f19990c46188809121294906451827f125548fe495827d128548f651c827d13c148ee0869239a06e144a91bc111028548d62898111206d48ce19d8296a46348c413b827d13bd48c64f28273145548be32d8659032a3d7a916c1cb01c948ae05d857ca04b40947c98754a14f19ac8538754a45307cc7cd5227803e02b2912d22504f209dc469522594560a0446752238222266a910c27f115d02864f7892b091e27aa04ec0a10006027290cc0332431487e7ba8510a43b1064530521ba436234c13e88bea43709fc14089e4a43301b47ddcfbb0a21485e03d809aa42b27cc13f88e0a42702e413252118ece1e042c1520f866629f2906c2751469482e12f857c9493482c19983251491482e520832d14ad48260f680ec83ff02040ff520793e6260419a89e4a03309ec52a437b8156406481589e483ff07fc1bd50ab83ca42aa7c2c2791f091e8629787a08b5f14dc2d7520580720e325c5c02d171544b62a0912ca1d3198c87450dd89aa437235ac32d0d69480e8fd87aaa3e7116c8f9421983d20862900c037041147fe01c838e9ebb14e47ae46b785021ada824c4cb209141360f0904c8953132c254478f86a21e3a368c03f0da14476197911ca20713a488150a383ba428a850c1df214141c62739070a13713a484d4fe186ee3f823aac66b0ea93d1e2818f46a3fb06e40e280eaa3f709c440051f9904609bc40051f786860d240ae8320848301fc2a48240a3eb11741c751f38a7a0e3a123d095048d47c60cc811ea3df0f4c05f840ea1d7170c87551ed87321ca420151eb87de03a28f4c15f0975479e15a82b919a934ce2aa83dc9a0f153429a4cb19a0e32c406a80d91a4932c665880d719e1341e7568d0701a634ca8f2d1e505520b0476d51e59b620aac6b951e38b3a0a5a8f0c507017607523eec1e302851f6e3ed87dd0a69477e0ee81e703c6227a8eec75b0e69258e8ee8113021a258a8eec923022226d28edc425099636d2161c285058547662bb8534a3af13841e790db0a3606e40de84bd0c9a3d6210cc279015e107410c8fca8f1b19ac3c651d58162106c2b884028cef07dc33b8518a3a7022c12651d18c8a193431251cf93d201a446b491983de0dba484c909082e24628e6c1df02f5472e349809aa3931db437f8f8ea38f0b041568b92a38b11bc89b51c3808604728e0c27f01b946fe2808507237b281c50a8417142d46ee1588b9aa3732b8457d8419122146de0cb811a822b123c08a51b580020e3a8d9c30b04d146c65df82a91815301e65382ab180d46be22c844d191d46462828507232146b60ca90d2a35746ac14e82af17f546ae60682a317f146a63488718a34f2b742678ae881bf07a406f51a585ea050c3578360a34713342698af48b5f18142d751a186ee11843c88f6d1fc1467e00f811ea33b007c007811c8f2f01443cb519b8e1a1a6c8a94c3b8a02140c61d519981f6045a8cbc3ff22f946560219003023945260cc85010a0645228c9c553049946465c483a7174144f62cc913ca31f27948c6c1eb0cd60d947c99024a30b18842d9508f96aa0aac5a546818832) (q (ReplayFast.packedGroup 6 0x146a3d9c7c704ee1eca540c2751501238e13b88e2a47707c47b0491191d223ec13b89108d931b2403752358c9a194c954465b8cb6196407f9142a0bb07d482e522f8b320a52916c0bb081d1d7e180875e9f0700c47c1522b83d6077c0f28922849f155c1275221837648b20d5ca4b035523460dd88d0a14f25a40ec89ba82ff0cc485390ad02fd4856044808703a9012602480ac8623196c32c825f04c20c4287ec103061a0a4285dc557049540de14290e09f53077c7d450218226249a66fc1b92175211e88e88468e7b06ec39e4a358922134494a49af82460b8a378c10d022226ba183c1df02a249e437883068dcb1934322862707e218a2359c2030402081487e42d3a442268a167c3310d65039666f82331b9501f603e894f14d24084072923101ca01f451a864524520b9417d89f1147e0834167858314f10b3e092811103ca12440a186a70d561b943b282d3059e18cc1428ad3206d429e0ee833106c141461198ce0a093133c94f503793463d04523501b8a5215f2370c66b05ea1b827f2c331064a2652097c2df05ba04bc10f4f278cc648ba51bc663021a134c86b48d1839603b239ec1cb01d51b86198901a8c1b28a41928a2a8ac306e41b842c789aa4a8a03ec0e500fa4922108c15106563f7203ec0e524624084072864511a201f4793904880fb48a417d9215206e04340ec812503e60dc491482e52456050c03e86a70c66198437282d1146e0a1419d821080fb04340ec812503e60dc4191922905ca050c35386a90dca3e9c370873d0efa01f484b8a368423429c4f1407d8d6616b426a8fe50c1a0b1c2358149021605ec31b85e70bd2158401b837700fa0b4c108905109c227b2853c2731451234607290210c8a48a417282fb242a0494853866711a23f3c51b9037245f07942488111099e2be2468c0e5214e039481086670c8a48a417282fb242a049482488d1206d48ae2449116a1cf13148735215944e09cc4f052098a9a15b288ec201040a0b7286bc1d90a1e1d943b186ab1f4e499c0a15049930209cc4c84a3793e609cc51b463f89fa41242f587510c7d42ae88e832f02a2435a853c9ef04e628ca849c2771321406e0f2810d11a2134456981af203540de517827313d14086072921a9f4b268c19a8a7c9e4f13bc8284daf866e265a660c12503ca0bac91d4a4b870a0e0423f4837840a0e142d185348f9b079491a437b8f9a1f3c29a4187906a20dc29a40e5830e406407286450b05051e1568df681cb061c80c8783017203940a3883b129e29a453c8a551fda0be4335837b147e049494488d189220794087903715a50dee3268a6914f2124452a837b0172424c945414781ca061c80c80b90af648fc13e8a53149629340f284910cce105c93c87610e4e234451c9243024a051c91c8065021e48244cb48d183ca15bc66088d1036a049c2018a4f072a43aa660c1e5093e3304527437b837207b44d1902109a2291c812828b24e103960c3857b0ade27c449589e513de279c4f4866903c6124420b92790ec21c9c072923d1b5e0e5420181b511a103964f8857b13ce105c248818713ca078c3349019017219149218125214e051c91c832300ca043c4c081ed06f603926d7c9e503c63c9c8758dae9e4f27940f1849f1b5f27ac660c12711a3124492a92348f07080c1009212830f43340c345838942445a0d3d223128e044c490418791a242ac0d3894f14f229a47d28111092219140f98371064648a417281450d5240247d38097030e4a644d141a783e602e432992150b06069c6608835106e2534246878314dd33060d38583242a07cc05c86530922122c3e687cf12921e0e80480ed014a02a41d981ab9e9612120d3c583242a191491482fb03e60dc405c81ab129a04443c181a71ffa40249178d47044a354a0d3c0b903e6069c9178cc08f0719140f983710172019411981a7245e351a0d5c645245207cc1b880b9035617648048e171e4e48bc1608dae8357199c322922905ca02e40f9857b0355160e322922905f60b944a38a671476079409285d91f4a160c09f9223030e40222c1c57b14b2105c33381e50ade1ab435587810eca160c1cc855f0982474453590a10f06266a90ac6450bc248a20d5c417201203b40c3806503562662855c64511a248a4172857b13e224ac4f789e713d2199c20b8491022242ac7d2c0651f49234646890cd8942147285ec30b05212346920924f03ca15ec92392af0c8a194c9268491219a234446f8069242a48ac7cd85e303de16c44d190bd14f948ae24881e505ca0bec51f8111024a4a5494e84d114fa3f3c4d15215877617849158cce91a3490492684910c8a194c13f928d11a23e6c2f181bb03de16c42cb859909064884911811b242a35dc46c84d115fa0a746a348d185ca0bec928812511a14a360f2849124f21d94355827f0cce178424f8f9b11b207bc0939221021e050411b9238a19b12440f2857b248e4abc32289f113ce22fc93c87650ec21d8c35587271f4e47541ca92b113d6049c946836d1f360c8c0f78981021e13448668140a5631914329849f08fe12142cb81230bc64a36172928ca55f15e495792b104fe20e441d8feca5631eb43d58534a55f20044028feca4a312440f29250a51b12440f289f124a3199c91a5247a51a491c13f9250a48349044a7524fa49e29e2926d24d14d1) (ReplayFast.packedGroup 6 0x286a985c4fb09fa25e40d981ad15022bba54cc4790436055427f84fb15320e8456e930b0b5a2ba2985c47904362ab633784ed0a292a6696681bb00e1086e27c84fb15ea11e40aa84f909f613fc57392f521fe2a6427e8aff21d62ab444b838523de4c2c7a581310726086c1de8043143e08346a7530b9ee6194c2df840d07a214d223cc4fb09fa13e42508479093e2bfa5b9d30b188a119c5b9530b889e4c42983c40d081e194c0e5848688f34c1c98583af219e139c23c84a102aa13f427c849f262b16b4582531389ce433a988c45316c1433e206840f0c9a433a86cc4b70972193486c508982ce422291ac4e7096d11e62509307262213fc27d84f915be220c57a8885074211e491a843123b14c4625084fd09f22bc291ec66f09c648f49124479881a3d6423c81c5261a12fa987d23508194c362fc85fd0a694c1e98383cf2617127c27e84f909fe128457253098176104a983c49f09f613e427e84a115fd4c162d68aeca607004c0128118a33f003c8cf53018b7e14d2001c4ff09f6000a97fc75d09b14bf6339851496fb2df422f8c9896f3115c2328b78a5f7154429a52f98072477438d838ca5ef13fc27d80850a960f3297ac4ff09f613f427c8aff07422b9a5dec243177a2ca23bcc5ad0ef1000e389867b0e3e1c0c1e380030719477627f84fb25e92ca627d84f9165140f60b58f4e98a713ec27e858d084d135e27d84fd0b1a112c26b91dd084d135e27d84f90c0a112c26b472f89f613f4227858d0e5e0e42594c60509ad1cbe81e84268e0b19ec1cd442189fa13e409c8447092a2fcc3988748848713fc27d85470789055697b8b2909fe13e412187130e5e05542104243a5ee2ca41218c5309fe13f438252f784860ee462952f581020f1a631c17109b12fce27d84fd01e610a25dec70f0eb11c161d587048e5b03f4014470598c6107e029839a84872fcc5de854109fe13e432882430e0a1cb4210827f0ac5090e27f84f9083d055606c8bf281071cdc041824302aa19e2979c67106d94bc62a383caa58f0eac9634f958ae2134420b8f94a5df16c48ec52ed86ae16f432f4df39be60b041558d7086270c4c87d4df39a820ab46f952eb8b3a0a4a2cfc0691755166e2cf859b0cbd107e328841f0e5e1c1a2c9c5950b26197a974c5f7064130762ff855d063d306e60e8c1b03a91d063a084748b7316e429a503f83ce02c43348571083640fa973c5bb25cb0e847b981cb0825416e0f3806904f6416c06e52e385024a22970c67524511abe357928880e7199c03952df8cda1892807c3a121fd01ce0f4841d0a2501c62dd8484800301cc000807089bb403c26e52dd8ce6128428a51679d7e3b0c22a8e9a9223459c48852db8aa20f7296cd12b005202f402d826aa5af080413652d583ce0d8a8a2d14517854b4e82d80daa5a3235c526828114d14b0e526832514854ace277911ea5634b0c95992b0953b2a7474b8ec308ce35a2967c41b2105418e2a7856c8dcf1be437a86e70dd6418c16852cd8ce63d82965c54f0dbd4b2611992009f2b199c0ef8f94a53b0be4176895a9373134426189b8951f2a3c94e51f5805e47d293cc5392409482e2ab920a9847065c611524f83c2493a912c5f5244947ce01991f2a40314ec90045838ce6160a275c5f509d51dce2e18772a20717f4881522ba45649e28cdc03923360e32963c3df24594b164a38a67091e298a961d2b108b611746b64949891612444a443158daa1be20b4c091062a040c0b452c1874243aa95fc795204611742218db692ef25dc57d52bd958626d42638ac0a4ef379c75f82c11acd49ae26b900f8eb61c1a799d26b13e1387e7998e1f1a913cce22784671a893a4e7498f33201d2a7654e8d6d08c2357a54ec46508c63a6a54ac26f04fa2a523c7c0b30f1d1e1e3c3928892ef2a744bb897d891625f254ec49124ed2a3e547826f04fa2a7294ed29d140524b649c892f04ee24b2938d2bd251128d60ef810f146949ae93589e6a4ab495452947878f0e49c295ec7870b0d221e4cd8327148521ae443886b082e220a50bca6914ce105c52c49f593ea280413b8a16a5771f8c449848f113520463e58811091e205295ccd7d1b0a113c6c04cd7846a335a95bc53f1d893ce679c853f0a823a6a95ac47d097d3bf695a846708a23bf295aceef08a63baa70fc4511c3d4ace75f84671acd4ac674d8e9508be357a957c1391ad13a4e807845308ce3a4a954c71b07914a8e7048d4108a6383294fccf11c6608a46f34a8f95ae09cc547529d944609dc4fb52998cce3e5285dc25f2175491e2d19246a52b00ec65f50a78ca6292c23f84311fd91aee35d90a6a457199c7ec50a7a456429a946c1eb03c61f7a945cdb5089e367a8e6c153098e4732944c66906c9161e33485869e673ccc6b247858cce1e1285ac1d9216949ce0f5866b0a263e4c7a65255a4aa2682938c6690b09499e3c3905ea4ab0c9c522492787020dfc1de46bba456078c0ee89268c171aec30542c38dc60b0a831c1af0611085e02a82169503135483148e39502238a928c0b1015e2a4a926c1bb06e105fe086817ea2cf459c9268ac4a49f078c0ec88b2a49b09d454a523f83d6144a540d23f05022a02924c2771161491e083843ca47f48fc553524384f2269a920d2731ec123ce2a0856291c723c447188f2a47f09e453f523d8372)))) (q (q (ReplayFast.packedGroup 6 0xf8c63a85050a0e0ffc52d86350ac6313c1f18c7519060ffc28085070c762bac1da8c9b09162b8231dcc830c761dac651463b8ac6313c1f786348ac71d0c59385410c76158a3a1c54117de158c1188225183e2f2c02d8b510bb2301a31acb43006e18d45938c83122a313c2a08743071e1c3434d88730136454c0408bdb22ea31d248ac63507722c9a439c0d717dd1dae2c08bee8e871d0c6538ca51926110c1dd8c9a8e87119c2278b7f195e324a345d0c90a2118ee1198bee8c6b2d0c01b8bef0466034c31d8c750102026c31a868a8c7745d45ed81a90a8214ec62783e1194518d6282850700a2014c8c5463387fe235230bd2a90ca113de3318c08842b085410442c385861bb225fc0731f264b8a23ac4c90ed50f6e26590d087b316ec23f41b38c6618c42128475095606b63a8874282ab055425083da82ab0f6c28e83d902aa169c31d84ff09f606cc0d6863509ee2adc30b887315d22b7427789c3097e25c2439c4ed07b5185e97e83da8b5719bc271851489ef0f6c0b2c673250d058e0b2816287b70f6427f84f914bd0f662d583d9043613dc1ed83d90c8205542d3863b036606b431a84fd09f2436c84d861713aa2c145788675159612fc4bd45ab87b2174c0aa44f7a3ae0f6e1ec83db09f613f427c867315fd11ee0fa851688f342741b143d982aa21cc1ec859708f20e8498344798b5611e427d84f9079e2bd21ecc873122a11ec2d5847909ee13e444183d888f70e141c18381261d0f668ec9117261a14d41ec8f5903a211ec32f49158b5611e427d84f915e9223e17d891890e716ac27e84f908f22bc22cac5950b2e47a22a2c167211210ec2a2464382ce1516300831c88f316ac1ed84fd09f225ec1ed85ab09f613e427e8aff02aa11e44ea81110a8a2c147a391611612190a2a2c60309fa16ac27c83db02aa11e44ea84fb15fe16cc2ca909a88f313f427c854515960d4c087816b0b4e18ec0d981ad0c6a046c32184791609190e27e84f9111e224427d8aff09ee17d497792ed0cbe2aac2e482eb16b11516087816b09fa13e4447889109f62bfc31d84f7036606b431a8545160a17d4977811b05ea2c245ac85c90cbd16ae1ed84fb09fa128428a91d7122a13b4580417f85ea05fa2a2c5a708f30cdc23c44bf866a11e21edc3db0396120e2dd849f1ee511ee325847b153111e626a90d515010f6e24f815507b6431423c85970742413223cc653074249fa218c38325f50f6e7a1864d07b6070c1e792b5081d0f6e3298f728437191432192e482ab0554339847902aa4a1c10d4155843611e40aa83db090610c425f83a109fa13e4581897308222a5c50e8273256213f427c85ad160a13ac08d44bf87b6055423c821b090610c44b984fd09f21034207865303963dcc989931488630f6c27e84f9097e10c41ed847909fa13e42a2443187b6086c27e84f9070a10c41ed84fd09f212fa241c3db043613f427c84830b5612fc1bf84fd09f210c657884311106445a2d5c4fd09f211e41ed8483075615168268af0897f0e845784483897e0ee424144bf88f2086c1ed83cf075610342078653039602fc0618f7307b60dfc10d84fd09f2223c8ec8435072600a2241c15508f2086c1ed83cf09fa13e486c83ed0906151422284bf163915161ed847909fa13e459084bf87564b1c06a904d122d120e59d844516810f6e24183ab09fe13e423c821b09fa2b94438887307b62aa427d930d097e10c429a85450b5631745908b3318dd16ae27f84f9043605541ed8adf08ae2bb42d58b2495db13fc27c8479043613f4572887110e6120c5548adf02aa115c98684bf086214d42a283ab09f62bb46398c5f1667014c1cd87130e3e0f12576c21b02aa16ae27c84ff09ce16ac57644bf897e070c1d5848082c7058c0144aa989fe13e4439887109fa2b9410d8aa908620f5429a4aa98436120c1d584ff09f221cc43884fd15ca11e423f83d52601120e27c84ff043611e40aa8adf090625ce4b9845b08ae111462684af188925ce624844f08c232342578c988b5713fc27c85ad15bd120e27f84f902aa2b7c98284fd09f213fc572821b090621c44398431247614d2241c4ff09f211e410d84fd15ca21c4439930d097e070c219c5bb09050f6e0aa847904360ee427f84f910e621c427e8ae509ee2b7c1d98b610866120423f8b73038606ec0e6812d260212fc1ed8f96886713f427c84ff15ca086c56f815508f20ee443884f721d62aa45b08433008601044b98a0b1ffa2de46a782f116fa08342578a9326220d648538aed0b561b7c6098c0f25f22cca219c21b09fe13e45b084fd15ca10c443988712616070c7a58433097a0f6c29a4b6189fe13e44398871261910ce27e84f909fe2b9456f930b02aa11e410d83b921d610cc257931115da16ac93084e909fe13e44b98adf08f2055427e89c50232043c6a78b6116d22d940018f86a623139c10d530b88f213f427c84ff00e22b9291dc3d509ce15ac1f95117a3b210341ec85349533071420484be843711e427f84fb09fa13e410d8a9915fe2b9c97a904d890211fc0e5865308252a6623c84fb09fa2a6488b904d1601445e2dd84790436120c0dd92cc953311e4556421b88f213ec27e821b1532445c5568b00a22f11e410d8a99209b19cc48ac51d09fa13ec5649117247624544e98979066a4c2c7d386f7209a) (q (ReplayFast.packedGroup 6 0x42241998331106620fc3f384a509e638821bac37f1c16009c00a8c6f0d0e0c046ea83811c220e1470e83831c260dfc70580230a560dd43d1824b049a1054844830b104e20cc6fb83c307820e5a343c02706fe00541c2900117b6047c0cc8e2086030e0470883851c3a0e0c709837f1c1614bc013837503fa02142a586870db23f7c17f82971bee0c047018c99072e40047108bdb004e00548f8439781ea0e2c381870f0e6219e41e48397226d32661bf8e0b004e0054637c039007a344c7be8d468d0f0e0c709854b010a0e04708868707920ffc70b4695806214ec34a8208989b14e48434b698cea0db25acc7371fbd2d0e92d822520a101be7dd806e9497192c32085e290ef12948a642178a86085a42bc37f070a408c78f884b9b7a1144795459f87020e0c91643f989124afa09ac3f9026a2092188c337107d04d605c813504d600742cd8220826b07cc32283710b3e0c4432981f3004e00747ce8135093e292a2cfc0b904ca07cc2cd8ffd01d90fe61fc884b10ae1f9c2cf88048f5b2d645a1459f8f5a14bc27982c9004e0a5429785b3002a009c8028877023a167a447c1e100d2470242bc84b104a0fe442b87ce91030b6411048778a5e14ac1bd48578f5a401442b80691009215e40282f70a5e009c3f3881f05f6223c6658199067232ec14b82a919f1212e425816b00460054056852b06fe0e0c2b683f690970fe43d684ed082a14ac29781871076076c260880504fe21dc297852b104e20ec1bd8805016240447e547a789a2130c3d38c510f810fe641283f918dd14ce0f7833f1fe90fe60f7801d07f23e7411043f9804644542958fcf0ada14cc628852f06fe0e0c2d9884b193206541fc484b838a07bc0138015189914ce64d82e50b4e3f3c6288027004614ac1bf801507020e1433a82fb1e820474299824d222a099c0e58653090e01f454e88571102212c4458b6910f9326e0f786751f3532661bf838510563c2c41f84c9106521de20c841d10ed324e3208370991b34ac68d82ab1a19320e1c18385172131f62b887848ac319c419d85611fed31d624f8c738b76292a637c02306fe00541c180ad07e90b1e08985ad058d31b62508aac98c30e0c1c285f5246910562bd83810706031420a4c5d9e523c742278f2e98a3057c8724c4f891e313c2dd887c989f12242478a4b10f918be062862e989b04740d04c49823a0692622c2fb06d9310e17d85bd05be06ec7ce4c379e8a438a613ce0d1dde0ad46d04c1f91920a045014c1398260af45a14c13982635241538d3a98270a9415f8df8887b197c25a843c8b3707cc7ce443d8b3610f248ac1df098e4072406cdf3122907d60fa92cc900f205c40382771019153e2a6854f0cbd2f2e5e5837095af01f45ce44f78b5a124427b48a1914209fc13e88a4923b36f46a382ab1aed09ee48e827b15ad13de26784f692734a440898928915722ac49c45a5851a1692607c15903da075407580a31e9130262a6855320b1301e0cb911e9807237c90e8a7894470c4c1b4865e941b283420c8a2297fb22f413a89ac97df04cc5f6c1071ec92f9e03e905897b7382c70e84511a8d2c0e2488b02915722ac13d896a91432284497828112712f66096843297a716c429a4aa7883a1ad24aec95d05d60b9c4b5495d92ba0bd45534ac59b42115c6cf4a958b7a0b8a544ca95151209cc56242498aa609225e5c1bd04d510c62cb84308493464c124808f04d52f167988f6e976b160c03c4baf9d663ab422d8e90973b02e41354b7f8aa6474a099c5c302652df673782a91ad9245648a8e0c96f312bc9234b77a2da2d4a5b9c3a126112da6196828521e6444c8704b65827a458a3a1c743074d2d86110821d00ba09a25afc597095e10f25acc2ab057a0b046b74b4396860aa415d8ece9687365c1518d789683109431c83da967f14a42d94b25964a23341408a04964b09f413f8904800b2c9464e8baf16822cfc84f8bd9169a31f45f6853b044a094c2c0800496832fb45928c9d175e00dc5ac8b4d06aa0d6411292010d8e1b3439b869916862f648a8914b18d92c965d78b41186e0d541a99133164a327a5accb41186e0d541a9816b06812d0e129824096832d045a18b77054a2f146014b4196862d045bb4b43975e0d541ab90ed0546300a5a0c2bf193d2cee2cb85b2966711848ff4b27895e401a592c35506ae0b041558b7721da300a590c0b920d12c762ce82989613046c54e4b0581ee0472580c0bb0eae0e8491083bd07c648b2396c0430e592bb622c84571ad92bae05892ce895b02c482291d487330e6485984ac95d317dc7ed4ae5855a37b2447c675111d2b86113822919d12aae66b8e28955309e42b98667153301cc20e8fd894533bf495c49738a520a5c0974145828a078c85c497187ea4b6c1fd49159be63b4c1548da090e73bb477d84511b051dce1ff86168ed7080c96b47439eca3d1231dd0eb00c61dca095c3570256450c306c5bd05bd084e10983550c1a3fc484f83f68c1b2f9c1aa835706b218ec5148a270c1a43b43a1460d86ae0d64513835514522d7c3068743850a2ff2306c35506ae0d648a38bc5188631442298a2e84272f9c1aa835906a6084c5c3863b0c19084e6138b9d042631447bd835506ae43b48ad463b969a094c5e9463583c6079c4544563976a158c62783ab18c2158c62786351906) (ReplayFast.packedGroup 6 0x1e4217c22919d50cbe1178dcc8643208419587e4859b20f4196882084cb08141008396835b206c0d682650f061e9416684190f8d0996217881b040a0804101912b04ca194c32681c50d660c844058809050a01f473542cd865e21d20d6c1ad085e2052165c30505960b3436247b1a5d20d023d3c5b505c510be40d832f0f061edc21787a50f8e106443a442f840a206c895864d0406080413281c50642194c3598783002640cc7d087a704fe1ec43d78285085e37d23d3c2050f8e217442887a70fc51ede40d8783035a0804101801311361f0c13f87a520663e823dac8650faa123c43147a7850a01a467d47a5835a206c19787a70f4a1f0a3d3c1ad10360cbc20e841b10e11e9620b87b48ed71dac44b87f90996220a3b5c76b0fee130c3f8476b898e134443f43278fca0c9c410463f85f2416a197c0c50af61daa0d6c81b225619147dc881b225608041018265037a191428d881b0f0644ac100820304ca06f432986b3040a071432683210c8a15bc7b0848920f6138424d832f0f921ebc3d887bf0f6e06b43dd432f865e18fc3f487eb0fee1fc40d687fc8c7f1e9442d884510aa217442f834f0b6e198431f47a5906220f440e8829035b16dc0d6432f90f6225442c87f5112622342f5832f0cc205440ed82c68b0f15c420b85868def3e9c37b835c8f4714c42d94795840238aa357c3190372324c18d429782ce0a5a2e9c1e50922144a2e3c3391799167e14483208a5f07ac20b8571026914ae24787a289d7171c2e9865e896f379c2238de488eb359c5768d68882b3acc6b182c11bc50fe6811879507f2212a1afc66519720d7a1c2cf3b1d190e0e22d84451e310e0622b845508823c6a1bfc4cb09aa13445834297840a080c3008320830f04dc09d8cf0826b19a46644027914222aa00ec1e30d5e1f7200ac01509d60074013811d09420e1409a837f030e22142eb85e11451061e0c384c118ea009c00a811d052e13ac00e81350bae178477c429790760e041c18417083a1f5c20a82970f7248b4436441590de167c3de42979076199c09a84eb03ca049c0888af8830f31d40c38385070612dc32090e50372146c6418c510702433c844883b0a5e009c00a811f0b660a5c20a841710da1fbc86e8878882b14bc2d98015004e047c442889d21ba1fea14bc52f0b660054013811f052e33520c3c18709d6007441d84a10a56209c20a84750f8a210c13c881e88eb14ac413841507060dfc1fa809707e6157c41d86670f4a07943d387b9108211d47c247a787060dfc1f9855f07ea025c2958827082a1e941c0840d0ade0054013811d0f4d1e9641d86670f4a1f440f4841d1f091e9e41d838502221f3420e87bd0f821e9c2128db48f9b20ec27592108a57005401384eb003a0474250852b112222643f08805110914ae3e6883a830f20ec297852b07020e0c9168bb7030e209c3e6c4171076199c09a84eb105e20ac3e781270f99207e00a8027023a04d41bf83850fc2221474981110bb6356a402c111084a20fa3f9c66b0fe504d63e7880505ca0be41788135104a409c33a8f9b0376222440f492795c22aaa48cc64d0c51222e2509120911316f4170487d8cc6143a42bc339123101be019806e88eb107444441ad90ae06b423a421183be134456987631f4e084242bc425252520fe1c08383070a369c6d683ff1b4520ce08691cc8fe7472491f47e783ca48e23edc67124511f5e3d2859f0fad1f6619c83008f47049c3ee4789a4663fd2343c27d0f1913c633482770b1113ae27884eb0d0d13c62448c7309e22244275c4890b0613aa278c87d0a5e14ac27846d98cea40aa343c687110a313c3ec4687891612343f044f189221f6a275c37f070240141de442f8466089466c417b83ba054c0bd43c38bd6199430443c1878208c41158dcc8783379c1138e32872f16f416e431187fe481438d8b568603057418c402389fa13ec217401d80460c8c180852f004e14ac1c1801d062213c419e833f09d613cc14b8187106620941cb829d204a130c41543118a5e16cc0138015023a0f0200ec02306460c042978027002a047c1e185b310ae1fcc18882e50fb214bc2d988571116249c00e8015146e2ed444243c386fe008c1c183c30c3e18841f943c3802a009c08f83c190ae20aa188c52f004e0dfc1c18311056e0a747708f251e3e0a5c32882ff06161c0c5ac8e62862314bc013837f07060dd477682970ca20bfc18587030e6e0c421bacf711d950c467798fdf1cb9008e180802306220dd41c28f0906fe3c140138015023e3644228882a86eb0e14784837f1e0a14bc2d984f31e1a11244154311804e005478782c1023a3642011c30106ea008c15e82a305760f0432887070eea0c4415d82bd0a5e009c00a811f0b6636f2188c027002a0e0c301811f1b7a36a430e8f5d1b75008e1ba83010a5e008c295838305460aec1e086510e061cdc3f3831106560cc46308135104a20cc1258677030e131c7918fdf1cc10f061bf80151da246646ce439787060e1476f8edd094a3b5a1bac301004e00541c1839706ea0aec08e8da8872f009c00a8385057604746d9437586020dd415e82bb0a5e009c00a84f30b6604746de437598a20dd4252883286eb249c00e801505460aec76f8db90f12449c8024301804614ac1c183851c2638741808dd506ea380c125824d026a))) (q (q (ReplayFast.packedGroup 6 0x193c32385d70c511f9e65785d7191d1376260848909ba142c3d7844108aa311a3d7c6470a02141c57d87af0dcf106c56f44dd98d2310463d8ba90a8200fc22a84a509ba0e3a1b0c5b705ce0a1437383608fc72e942528bac8fbf31c42528c8e8fab049c3f347d3992e0b045d647cb8f96423c5c247cba38e46c23d7c90f223222da304c5ad09aa18223d5c48f082e4602007c00f1ef11e9620c841b15f51e8e02090be8f2b018c87545bf8b7e04b424046db8df61e043308573083a1622349c5f524b90e5e3498bc2855b054c3ca425584aa1eaa138ce6b1d660aac6f1425584e209541cb801b002601e4156452d8ce63ee2156c6db0a5a1f2c0568205004a080c00987a31bda375c15687f68f471e8c08e8b7c8f47019c15582c10a7e39246ac8117032a05ac68d9145041114b6034852c8db70814429452d835a1f8c3ea857303ce215417982fd0bc204d43f4841d03764b343ef4271872e02b410280250036004c03c8271067e045c2968baa84e3006c00980790f4a0e5c05681ad0f5e09c43f687a30bc20d9c1cb81ad040a009400992cd023a2eac03487e30fbe1b6c3e947af872e06b440b881904f21f2c0128013101e04742d681111ad91e8e10285319d0237641558e64872f06b49018801103a1e8c05686210a6206b410282010bb2171496e8397102a213c42887af108e07a42b982f30269207640085d90f4a205440e485983d2036a3d4c6670b1114c63d4853118da16ca3d4c20504021ea42ec85c505ba205442887af083a213a40ac1ad0402432a3d4c8170f52107440a48558402249c1798dd890a7331c87b8ce68be709e433385730be521366b68d59055634e241fc4e902be20fa425d2c5129225342468a6e908b199c830460182ce1804891843b0639210e40f819e9083024c2ae824a907f07b47f742c3858643ca41ece05055a37c241dc0c300511dee31085970ef63fda41ac41d03d2405a369c41b24c516fe23f90eb0b7e0a5232ed1690739085e3698216805f00bc32e4015802a303a418c01517a51cb600a872c905f0054986482d802a4c020b1c01502c520ae00a92d882b300540ac45f1802a17c22dcc0150b7120a600a908a904f00549774825802a4762411c0151a0d02de00a80b6904300547f6481f802a3e5a3cec0150f39206e00a8fc2901700547ad4809802a3d22403c0151e9500a600a80288a6b005429a4805865a43ca3fec491246d1fee27286768fef047469c47f595ca375a3f8c5ad099e18223f7c2ed0fd51fb617482f70fa51fae3e9884d091e213a14bc29707ed12ee25d89708fd308141008a948707115c1c144f18ae613c2188c539062106de0db88068fc30c8c60947dd844a2b8225fc1eb097d1f66140903e8faf127c97342cf8a620b3a2cfc1610b3d1f4633a8c448f9f14f4599463583d618d23e6c1e725c505560aa8b6c8f93055461f47c782aa2c6a3e2c15519011f0e0aa8c008f83055460b47bf82aa2f5a3dec155174d1eee0aa8b388f73055464247b782aa319a3d9c15518f11e9e0aa8c868f43055462c46b382aa31fa05ec01504a206b405e45b583be40721bdc4cd25490d7e0ec8a8082ff078c0bf4327866e28da190c1d925350c163319028860715c494142cf8b821e82165c1dd059d0a5e1fd84e907b904664938dc31bb208bc66340ad823202b405580ad052e009400984f31891046605682971f9e046212ac1ad04aa09d413c886684ab1ecc0d6411984aa0d7c08c81ad06a2081410082030f5620e441180af0ae609e40f3866920be39347158be50dea0c0c182868505961b0c09187a71039095e05d8f5884ab02b414b8fcf040a080c14b901510420c9441141b7835a09bc139886682330a5c1028203202a2082056c29718da02b41028203052e40540d68201023220843f2883502a2077c190835f1c560c1412b8255050a20740db88231f9a1acc4004321840a080c14b9015064106de27c81ad06a20814100866b1e9a1bf437a81b706f61b0a08cc1ad052e04643d58fcd23f104668fd81ac815b0a5c0d6802100260c9c7e680ad24061f9401282030026393468c816f02323552193c20504060a5c80a8823064e39646e9802500260aa408b85b48f2b133487c45b5835a08041018d5d1aae094c6a6435f835a081410082031cb2399c1298e3a8653055461842cda51a21940f287d4852f1e5414b82cd035a081410091f9104620f440088210cca0ca41af820d103a04cc41684fd0b061eac0f385b525a91e5614b82cd035a47e4411883d1002208441a8665065213e40f58f4d0b6b1bf437a81ad06a2081410082031c563934733820d04ae0954181881d225e06dc1bdc5b5135d0d7e0d691f90f290a5e14b88190f6e214c1028203063205743fe81ad041a0b34434826f04020cc47154297840a080c18c815d059a0a5c1af83330fd90d7e19b8297835a1eec14b820d10010a5e1008dc7040a38ec101831902ba0c6c2f28297059a06b48fc8823100220c43f282ed099a0aac1af42cd835a081401282010406004c3dc8801107a083416687d90fca0dec19b810d022e3532166c1ad0f72200410682050402208416682851c751eee3db881c8f7320743d2c20504021e923dbc2050402080c18d83190c9649ea3d2c2fb072d14b6400806906f714c4296837a8d8b178428e46b3803608040098ddb1c56) (ReplayFast.packedGroup 6 0x89c5d68b0f08de0ecc5d0475583d60bcc17b82e50c8e14140e08f9b12c900ae40b8755005603ec8e141a1975a11bc8c8402b902e1d5407d81eb026e158c3d78bbf05662e6c0cc81370ac6140428184f5023e180c015804b03411ebe15b8235165506866578bad177e2e7c0d0844f205d07ae09b856303d6205c3d78bbf056645e45cd47af83d6205c3aa80fb056e0abc61e81370ac6066408f804b11e631523aac7af0fbe302a0f5c5d70a0214140f5884b176107ae282850705ca19540e781eb05c20e9c16f8599055e16cc09b8563194a14143108c39185a30d423789ea83d707ac65285050a0e20543fb83a71ffa1d545bd8b7516ce2c2c237813d12691d560f588150fee3ff41728ca50a0a0ad45d88bad23221d5423789348fef2d3c15a8b8883d70b9409b856303d61fdc40b862110320ad414e8fd716a920660f58b4b102e04dc2b182e50fee188414f8fd71725205e40b8bbf05722d2a40bc2b5056e2e120f5c2e50caa073c10582e103f604dc2b185010a0632bc40a87af102e0ebc1da8819056e0abc64b8c0b18ca315461e837d01f643b42a18541033230ec14a830b09ea32a42c58bdd0c0607aa40cc8150f5e04dc2b18caf175a2efc5c98b9f056603ec876844f1736450417f830b18762cc45c686d71771205e1728655039e082c17088150c8e178a40ac2e5026e158c79e914923562e4c14d8b9a8fef1fdc40a8b5b055e2d7240ac2b5057630323fbcb9723762d2a3efc2b717251ebe150829d177d1e961758aa48d2b08cc34a476f97620ad45bd41178086045a1bfc37f187a0a8c605476b978e08a458c468b969e08a4585458f96462c4458f84dd88de3e1a21fcc4b17922c8c11488f286ff0aac15e8bfa86c30354345426d8a0614143e58c8b0fa62dd20f5c5490edd067e2c6858f033e2eb20d0c58b0b1a10fc5d6419fa0ea2e4a09bc37f0342176426e836109ba082c09b81eb033e130432c81d30c8e14040e0850307e645d41368f9b257a2a241798be286c307ac0d08361033e191c28081c10a06187c1b792bd05e62e5c1128be289bb06841b085010a06067c3b587a509ba1ebc2b588308f5f04dc0f584c10cb2074c32381c107e645d47cd8269151241fc5e047a58342067c0e981cf0382072426e85d702363ef43d282f7183513762ec81a0826f073c1da81c109ba0ee47de81a103a607243d28b2316f604dc2ec8c1a8f4b17643aa8b5b027a2c2a3aac13902762c5a327c10d13990dfe0f5819f0a02140c1bf45ef8f4a2b7a26ec19f02350dfe4c38a15098e284a0f5c19f03d61134220837f076a046c5bd437f83d611242208c4b0bae06820f5c1a1194a067c0f58c4708c60dfa0f5c1a1194a067c0f5837f82362dd20f5c1a1033e1d5465291af076e2c7c63d81eb167a0f8c63583ff0752316a0f5c1d30a020704281809702e2035407388bb098622e20d0c3610982193c32385050a06141c31281eb25b60f8400f843909ba068464b844918a9068622581a086c3067c1bf836113a10dfe280850306fe17bc26184c913b917be281850106fe276426789d683d7067c26e85ef03d61ebc3aac75509961f7a0f5cc77089607aa3efc5010a06141c4e184d115cd1ebe1ff87af089611042248c6519420ea462a41eb98d632bc0f547af8f5e115c23081eb195e323c62d83a9188d1ebe64b917b18c91d5628085030a0e271426189c28bdf17bc63d8caf191207ae23281ea8bdf112c64444dd833e266c28187df098e29921b0c19f0a02140c1b08bf713990d862808503234507ae0f58b8508c20ed45b141eb88ae2dea0d0c461188d067e2f781eb09ba13241b081a10646130428081c10392141c0cf80970156237452f8a7b067e294c5758a788bdf0d840f581a10a0232bc2f7833f0f5e294c3aa8c190fcf0bd44a647558bb2178464b8457191d17be0f584dd09920d842808a7a89bb1f9c1b0c1eb0342140c26784c309ba0d8453b833f14a11376282850314d90d860f5848b0986068419185030a0e29741b09245082e29d21b0c50305ea252a0f5c50314ca137453585010342299c19184c103820724283833f14b229340f5819f012e02ac46b84190162420c53441eb83420c8c19f8a4d0a0a298c2808a670cd60cf452185ef03d60d8451d81cf0caa04243fb82df05063e3437586f50eaa0bcc4f447f78a0a298c17287550df21aac295894689bb14042628a668343140c26e81a10fc61fb653584c514c91f8e26784c314ed06860d087af8a0214142818a6f14e6109453341a18f5e13040e081c9034232bc63d47af89ba13040e491270a021ebc3f387e314cd1f9e280850314e51f8e28084c914f51f7e2808a668f5f141c3d784c3098a2b8c20c89128f5f140c28387af0832469a3d7c90d099e246a26ec4c1038207240d08caf0346449c0b5864f0c8e180c315862907d20fbc26e87af18962e7c61485db055e30423d7c4c1038207240d0864f0c8e18a40d1862b07de05ac8938caf0c060fa426e87af0fda1f9c22487f70fbe12943f185db185e0abc60a47f78a06141c57b8adc8fdb140c6348c4118f612942248a648f5f072426081c10346193c323862b07de0fa40d08caf0a02140c3d78c69188231ec252844915e91ebe0b581c90982449c0e081a1195e180c0d1864f0c8e18ac1f483ef0c5213743f387ed189611243d747ed8982)) (q (ReplayFast.packedGroup 6 0x444089889e90b7229c08688b690ab0ad415c8dec90a720bc40a4851856a378a243c807090d07460df81d101d5213e15a82b91c35211e1608b7c8d971b2c90048438a7614fc6e0483d900e1202416c0371705207e05280288caf15f428346498cae19242f1481d9cf637fc1128e3e903737f473c82251c79206611582311b95205e2838294902b15641ee423985da083411c480b9e62419c64547f785760af46b647df923a0b041548ee08fa71f4c15a829d1ae51f4e6bf82a91d911f3670c81711a211ebe3d78e710f970aec6ad47af855e0a7473347ad85520ad476547a3846623ca3b7c1ed0a051dae3d6883d1a7d0c5603481e105f242343e6423984720c547c74755905a06aa370c4910dc11c66805855307ed168e1858f3089c719bc271851880bb018402e81d4820f041c2d18b4886c300cc1b042cb80860b2a37bc6f70e3236dc2308d9a8e3311242258da08def4a2c6df4091812207520cec1ef02ba0ce40ce424f84be093a36fc1eb03a900ae01590be8daf00ac3d146958056210a275c02b09d51a2e01592ea8a9f00ac2a7443d805610f232fc02b1445005601580148cbb00ac5824569805615a232cc02b163904ae015812a8cab00ac8f1459d805648522c9c02b0b25163e01592ca8ac700ac976450780561672282c02b2101140e0159106820300ac08045018056207a21fc02b218110ae0158dc8879300ac36f439f8056206a090c02b02410e26015880a859700ac7af40f7805603da136c02b0cbd075601581d4849b077419886f7059507e64b4848b12c907ae01581811ebd074e2c08694839308042b585348383142c93583888343148c1e441379eea465a08fc41d141503ce0a98914809b14a41ee402b8a0609340fc811f03d609b40158bbf161e2d2c222813912de2ea2015c1eb0056047c0fc81c9049a1414283804d01e60e9c1d5842b07f225bc8df81390d1503ce1268b6705823192015c24d038204dc2b1802b22f209b2026c24d16560b04585402b838204dc2b191790342047c0e481f901e60e7c237824d00561f2c21f842b0a020ffc1cd804d00a6074a280c1370ac6140416083df16d5140612681370ac60f7c63b443f849a31541608b62885719545b7439f872a0e1c1de41d396a2163a0d0c1c1026e158c8bc87150e9a047c07981f9049a1f2c0d08b851656111c09c849883431c54341846f038200ac32c81d3058214fc2c68445161610ac07881a1169e0b5414891b30439068601887190d9e067e114820881e7047c0e4824d038204dc2b18bbf033e2eb4237844503421c54341842b01e645e45a541a1823e07245d681a117260704015865903a613745c482d516a2087400c90bd04d10df68d484dc823f07e40e0802b034204dc2b18c0517621b5c5bd819901f6047c006804b16a210fa0fcc1c1034204dc2b1850103f230145bd80fb0332045a0fcc7550a02093401581eb0f9609b45c28b4b06fa163422281f90a7e0ecc3238b67169e01542a1865d16c600fc1cf910c8cbb0ecc5b381370ac60fac1ef8b8116de2dac2a383ff0cb907ae0f581c08eab070409b856322f214045bd824d04da11bc1d98b668a03072412687d30dae0ecc280846f18ca0b045d04501849a07243e984470a0214142838adb15e2195420b8af28cab093432a46d7849a32841608bb08cab32241608ba883830704126c5d9005507060d081370ac609340e08bbf181630f415d8b8501f6140c6509141168e470c59586550eaa047c0b586d718aa0fac6548c890a76035493447558096315436bc443225919560e08bbf04662fd2281c5e10055070601585030382178461c41c18a0606845fd8b9b05822d7407d91c30381191e02d8b50838309342228503026e158c0e9850503822c643238c2907560fb46168b371866039c23780d51215191e2818b9b049a11140d08bfb0056191c16a876b2259191e8bf802a8a07093415e8503173e113c15f8b4b03422e4c01586550eaa1c0c33d86d717122d4400686468eab14f40d08b93026e158c8f98b0f008646640cb91ff16611b5e15e8655049a191c0068fc109ba2e8232ac02b0bc22ec2323c2bd057e2d2c0d08feb1725140e15e82bf169606845c9837f81f63fea126c1c9175a325c15e8c348393108c6528caf04d900ae01581c9184a093460682bd172d093601581c9184a06845fc81370ac62e5c1608b5b01f60664126903118210936015837f1842191c0e08f9b049a2f4409b8563039230945cb82c116b60664281850503422fe46458c19089e195459a86d705fe0d0232ac02b172e06845fc81c9184a0b045ad80fb026e45042b1437f805604dc2b181c9184a2e5c1608c3b16b5093601581c9184a2e5c1608b5b03422fe418581370ac6066432381c11f360d020e7c01f0499072601581d3039e140428281c10392175c4258c1a834300ac0d082a705462efc2ec8b9683430684154802b172e0684084828306fd0686141802b034207ac5ad837f8bb21f2a0f5c13722f2158a0d0c1a106fe2e6a0d0c02b0bb23032015c02b03d6175c0d0876e83d700ac0f582f305ee0b9409b85630c8e07048a4836f1285068609b8563005632940f582e5039e141432a85070eaa1ebc0d087df055e20548a48c3505c211bc1d38c2c8fbf00ac652875503d61ebc0d082b50a0a141c3fb83a716ea11bc5b347af845e) (ReplayFast.packedGroup 6 0x2b86038884a921303f408b477391e63c4a09bcead1bce3a5474f8ea71c6604dc3284045801e2c5c3b98909008a20aa484c77307ee2b845764885910a123c4844aed84aa406490d807d04920d4c842886295c30fdc3b982551ffa40642de867505f6310c42685e30b3214d23b9c3b90ee60fda3e5c81b0f951dce1d98ae10a3a4b3433981bf155a461c83192090ac60f2413d877295c30fd48ca8aed17d62b8420a4b339ac60b047594aeda32a0ecc5764b0385ee251a576c3f515da17642e285d10c3a461c83192090ee609b42b1835304f52bb695889ff93fe235a570c5c50ba218744834aa3909649da1bdc10d06f521361ab85bd0a9d1fd63fa884c934f26cc2ba89a6952b302483f4a898cda18a223fc5bb095e11fa4bfcc3721fd19ae03e9231203229a452a894f14f24c2482c83fb07ee19ac81a917309d2268a13dc27b152925f601f8b32911b29544a782f913e10bb6176881a905701f4415921a83f307e4446492587664c22176c89101424a7417c82ed0916256213dcae114720bc44a141f983f2028413e827b12fa25fa13dc48d1605009e013849104f6307c13f892484f709ec92f488d92ee223413e80a093eb2a244fa4a0d855639aa4ffca67083a29a24fdc48508fe04b45af49f99eea45f243cc3f710f20fea4e3c79907f524c62248f2a85df24c44fc82ef13fd206e4fd881b15460bc44a341b78f0606da3f7c7b50fd21fbc40848e9a2ce23a474a84611d75249613e890091d3116c22b8e96896f12dc69c48c39a96111c71848bd939a2724247892488bf2bb423a845f1d851b4e139827f11d110664e388bd0832276a08fc8c3141a230c369811e806b348401a8d5e966700e468644b5896a12c41fa4b31889e3792099cf65248e04ca58bc011200510fe58b8183087d1f5624787d4965713549564609866e182236dc2810db51fc633187f08ffb07943fe487588be21d2591c53b0acd17ce20e85f28f3b00e4863426f8f061e72115c22b04dd2c7e20d90528f071e0c12a42c7866e0b1a32fc3530cbd020e0fe8082963b078c8d2458f8a9a163a58dcd5b1bb20b047404b198822018a0c9c3e510a612ea0c4c19303121b5a4d7ce9f1ca63ab475389af1c652c5e08b80f9087d1dce6ec8d1d1ce639d473c8e4b1cee01fc3b94b15906e3dba588c2bb057a36123e5ce710f963762562cd251d2a3af47568e9f06223a9a0cdc04100f2005c04b819b1171245622a891490e32c444388ac496233c7478f84651b392c1e5838d7d088e3baa587cd5f1bba0aa4734491588b62452586cdd91ab60aa47324b0b9d2a379c1e088f2960f110c22e8d80960b08946a982c11c8d2bee70582251c851c662948718903b207452b4af99d3637741608d5e909f213c77c4af78bc20b8257ac15121f1224e22688931e352bce1188cf0905333fc1198dfc8e870ebc3a147a5a23a20a2173c7a505ea0b9c4ad4aab820607524fdc9fb126508ae5a6822704562e3a40dc2f905da255a137c81b169908e61378238922f245c6798e35045237a23efcf0b0fbe407c37b4a579dda23cc6ff47f582121fd2511caab1b5e295a32dc65b0521249e3ee8dd9199608b46e2442f9bb610bc71547dd924e1f74119823119b5206e5f082251729206640d881914452bae02e821e814f2b9473d40a38146029c0144917922e338c1128cd28edf2d0c94f43c1878220721a1c3490ede0d0a572cd01046637fa571c3491ce12b8617c82ed127d2b6e2fa826c9587049c8614aab86660cc44d24aa588ce114c78147b18f620d22117cb4d154a08bc1138b0c954b2d3458a822917292a564f2892b05de27823cac235044e3382099c795026513262648a7290df0e944374a8182c612e24dcc9b9257929de887898694df10ec1fc4a6d8cc640ea4fdca0105de27ea51bc4d1099e263a143c0f5050d28a66f18d63056a39e2511cde31c5e089c73c4a059bba3a6c1558e6893bb1e4c67649d99c9639e47148e77135e39d24e8c54104524962465c8cb1d7526be2a5808507fe45bc8cb49a9944a49cc50249719bb63a341608d5c8ee7152c3b9496f8a764ada465d2af19e5213e465884f056e36c24b4c1e1117522e60208f79117125260e582d704d524d61d990eb1ff922e60c888b88f3313843cc491d89c245ca2e0c24506161704171491b86a607cc97086750b9a153c2b686151fa20f2248bc233045a373a2ffc5ff0bf614d248ac8711b7d243632986450bc5242e5f68f6e833746b40cd49078a9e15b245cc04124961b5a455c56b0b8122865e28f64913b04344d4489b8c960c3c16f48998cda158a44bc2d904d922567c485be9127118c37b47df8dee119c78547a58f4a25a20a3c91d0fbe051c712489183f222364a38abf091e2b0a442c90f091a245a0fcc1f90922123456544f783ca13da43fcfe3068d21ee4838417121d0006069800090f312bc8b9487588ce119478e487188ba117c22c8f208b83170429a486f905e058c25e486d8ab209b22eac5c90baa09b2124c24904cd21a612881ad06b2154c12f886290cf4a4449c894690cb185430d826c90c7141c2b646278cda189a42fc22102b220240ea485d9a7a0afc70048479dce0b046bd45078b720e7a075c1f301d50ae615c8e048957141c29a4473a33e434a238c7650ec21d143a7847108e618dc0d784aa8feb211c3fa485b90b6))))) (q (q (q (ReplayFast.packedGroup 6 0x4b8401a851d06a600540228255001e2c5c08f83b300ee0fec8ca84af16be19d42e283d900ae14d42cc8c43161a3ff417482f716062c2c4ac848b12b501de12a855107ca4b6c33a85350b723e6c2f185f90b2e06e425d403580ee00d41d9812fa1fe48c201ac227006a01dc05d873d0eae07448fe91e103da417400a8045025e0f441e783fb076643fc115907f041a2c2a115c83109e9089e0228551006a01dc00a812f0ada064e30f85b1015a14d2097c90d124901de097803500ee064c1d9873d00e2160c0fc8f33111a08c42c08e22832706dc00a80450aa208ac0db80450aa20744486886280ef00d409783b300ee160c39e8071002a01940fc8eff0b0219aa03bc12f076606dc01a873d002a01142a8858300e214d41f280770b3207e43068ffd103901de39e83b300e2160c03b8075036e292c0fc8dff1e0220741608ffd0e5a360a097c0350e7a032400a807500ee160c0978193076601c44258de71d2a23cc0e0c2f705e6250a0c9ce731cfe064c4be8c4c832739cc68e80391cf6026c8a9807b1c96080c43c802917b2212a097c0350b061cf40648015008a157c2a8812f07ca0ecc0388193045608041668b0a832723a42a6412f9cf639cc68e80391bb21504328870d0e121a6c3ae812f22a6392a097d17307ca128c73e850b08aa070426c860302d605d45714035802a011412a8b1703260ff401a83b321fe41fc1a28b0b025e465496692dd037606f44448413121a20942cc8b5f1036230c25b822711e62c3a097c015032600d421883b321fe41fc58583fd068a095402283d107f616e429a9195095e16644fd812f05d9140673d8e7308ba356a218c193002a01142a8825504560ff401a83b321fe41fc1a28b17001e0954324890d082607140de85010fd50d167398dd91cea38a44fc8650845720c42b64193a0322c5c0078045032608ac8ca8aad07f64b34339879909c206fc2aa8b3f102a1ed2115c00f04aa0054022811f0456465442984af0b8a17440908057071220842cc8b0d05ee0bcc452896b083625820c9c04507ca4bf4022800f07ca4b6c2a88255002a169429a8431106216642ca8193224646540e183450c1a1ebc25b87ca8b4b23a42a69195163512be3f58b1a83af19c456d4035876643fc90640158bc2011400a83530cea433401a81f301d602d42d283b320121cf48fe91e105f644c403885d90b9a0ee402b8fd107ba0f24417802503ae470c25745a5806a0054075835303e619d486685e1016a01141dc873d23fa47842ec85cd00ae3f441ee83c9096620bc474886a80af15544364035802a433401a82fb00ae25fc90d443981421b4c4bb4057802a433401a800f008a09541a9885300fa0f2201acb17002a0bec02285a507fa25fc89885bf0bb60edc1d8849f00ae0f3c21c8e93128e00d479c87f515f20a441c6819d0e0619ec32b810d1ac245f46a54657939e22dc20e89cc8b7f005417d85a5232a17641d987f51f12413455145a58bc2005417d91950bb20ecc1dc92b10fea251c8dc8f890b7e49dc44287ab0dcd12be41f84af237a29bc0a344af95f62c147128d4708ce219c4a38273113910fe87f921a886b060c34a428d817603aa02bcb1706a6010c08b807903de015c21f84130c8a40aa00ac2fd0b7a01141d98015036e009c39e807500ee0a341ebc07700ea1cf42ec85df0b7a10d41eb80930a6a16945f3907e804f178417e83b321d60ee42ec85df001e2c5c90690ff102a470c96883f914de12bc0a38515004d00561d982fd0b7a224439e807500ee1fa400a828da61243fc8f7882520fe00a414682e2802b011417e873d0fd201dc03a85d90bbe16f41ab8435003e02d41eb8093002a14d42d2811705aa1fd22d2c3572426195c17144358b7a00a440a885307aa14d421a85a491230ee442ac3b30bb2178417e804504aa2c5c42a90ff07a20f3c83f8535238643ac2de92b108722a8c96692b3155a06ec171927705160d249618e891d0a11bc5314855808a0bf42f0800f162e17642ef881523864a1c1d990eb1545214603e90592461205640a8d330ac500d601a803d00723422396d1fd06ae046c8368015016a1cb425d481182224a82124d21b00fa0b4c0ce82488fdf378c15a91951ac51fae42a8d39056e35b215fc2bf1bd91ed640b87f4808b0eec0224787a4a624aa177c07d05dd185e4288d628a9b2c0c8de454b8a5215b2255c2d7085504de15b8e78808b04dc0fa80448607226417e4137877204da0ebc1ad03ae0282177c563044108360d687e90fde20443f5820d05fa38a209bc3f7008a153409b41d784e64aea09bc1d70a9604dc02283b3245a01f40db855f0e7a07445ce84ab151e222440e83c112ba0bbc181892c8957173425582fc8a9704dc03e8045152a04dc0db81d110c5075e02281370e7a0ecc03881f8826f152c1d9813707ee01140eb854d83e619d448d837083af01141fa855f0e7a0ecc03886170ade15347e881d703da482430e88910236243495882e50f0e25da30bc0450e7a0ecc038855f059a074430b856b0a0d0b360d682cd0fde1ed495d85730f0d185e56285bd0c2d2b162a580450e7a0744255861785fa01141d9873d00e2152c2b6855305da2762255c88905c6177c2c784aa8a972bb47568e951a4a3a9c040907f1bce0ecc74f8ac507fe185c2a588691ca52bb602283b30e7a) (q (ReplayFast.packedGroup 6 0x25ca038c071124d06fe132863b1ede242c7b28b1522d615e42ff812080e33d149308070835717442e2839f0b2616ca0cdcf651e8a4984240419195e633420c7c5730f0906261508dd6830b061417b82e9127d061649582eb13c105861978cd0825702e49554117908e37ea080c2b71bb503fe0e0878681c73cdc73840e183e619d41b74079904a103202dc91510e101062378216806b387c951402b8086063c0c2802a8043127c038401f8cf645f200dc41718f900563f0876a801f00541d983bb07720104032801f001e0804010801b015a09045da819100b2016c2e885d90b8a3e6c3d2803504f6140202dc2050fe901660568195260500d60d68861101e220c11c8848803f06fc0e68005259a2b82007c0150772010400f81bb01c6003c58b8079019e09fc415819b03f2062402d80350bb22224917828c806b005400f80e3001e033c296804103f22c5c41583b3077606ec0388aa2803f00541d983bb0772010496680e1020217442ec85c51f36016410a801f01fe04ac0d58ffd055202ac0b08117044e015c1c4827b0069058600f82470bfe0584090831d0aae20c41a4422793b20bb44d74059820217442ec8f9b0b8a00541dc8041001e2c5c03c80cf1056066c01581f90312016402d815d05c245ac1464101802a03841dd92cd0766010415f8075044e029401480ff02020f644258146857f005407083bb077201040078b1700f2033c13f882b033607e402c850325624b0c4b840e1838a038436b42a995ae48c2113c0e101c6089a146cb0d0f5e2c3c40d8d3908c637a213fc00f002a033c1a9867503de22e41b84173a30e21947fb40df82e6037a129d12d1abd092615f8d38848306b440082731071089e07b82cb032a02b4051421580ea0054020881e81ff03fc55541f9808206040c5802a83a31f7c37b8465112504be2a7860f0ad9047e50c84911275045e7fe9212822b0aec04e40eb9606028205ac79d1c9502761548e66808b493c1bd40279bb644b474140158772005401392e1013a009c00a81f9008a03ac05a83fb00fa0a341a9811f07ba12cc1e44015808a009c0fc809d001e486c1dd851d0766005421f8117022a04bc0e882150a521574137421587f60f7423f80a083a3147449a80a0825f3bd4789822b1c2d0456022802703f20274007921b022e0ecc8ca843f002a20647fe812f022a35fc1188d42825f0f5433a8814823f15542ac83c8822f009c0fc800f044e01f413386750b9a197c5e54115852e216c13f8866813b009c04e82e525c2027417280450aa207e4013801504aa003c58b83e5023e0eec0e881170456045208bce171a8604ec3e6889f125209fc48f4115856a366204ec04503f20ecc0138015022a032480483e5022e3ba41dd907f0139045e02283e5004e402483f83bb019207e41d98015008a02747888e071a62390401b82250482085204ec1171a22383c70c8e171b9600e422a838b0e061c3433d869b09ba027470a816b0f9a24246a14117807e1944479870d044a1a6c68b91531082389a08ac0450aa2009c00a8255162e04546fe81d1022e04bc29a4115822a009c11381f9076600540228f111c0e34c47208037044a0854128824184a6210472f421580aa150c10a853f0bb23c5208ac027044e0eec28e81f9076600540228115232a09047078d431b96385c22e87010e0619ec7c3846d087109061f28240822b009c11383bb162e003c0fc83b3002a011487f92db07ca128c8e182411a22383c6a18dcb1c2e386401c845d0f9a1c04381870d0e1219ec352869b0eba3e1c04f84d900120452120c8f3044a391468b8d5102e20922113c2fb1ff907e60138015008a348c74881f90192402411388411ca2378c2a081a920fe2062113c22703f2009c80480c9002a01147488eb10a72348c01c838d0e1a1a6c691915310823942113c3bb002a011401381f9051a03ac05a83e51d5e4b6c6f1835320123a44756845509be1c0c33d907f076638bc74e84dd1d5612d47cf83c883f300540fc87ef1cf107e600a919503eb176420a402787760ecc120873d00e2005401381f50ee6385a0fac1f50141009e01382270766090439e807103ea005411881f91c2d090680c8226845708c44794027877608ac11383b3002a01140138d2f1dd23bdc6fe8ef524f223cc381881907f61cdc83f893504a243fc1208e5b123a07e2115c0450aa2089c0db8015004e34bc7748dfd006e1944479870d10321a6c02d8ffd0a6a04bc0219013059e032490b412f909e16643e94027808a089c0db802705fa0ecc09783d6844f0eec00a8de30456089c39e81f51d5a0bbc2e283b3090a212a177c2b71d650b364798e90845700547488de30a8239e417e85bd1a4600e45f580450bc2177c2ec8057175e0e3c381867b045639ac3238e2f1d5a0ecc74e84dd106e3aaa115c2ab1d65089e11380151bc60b9474888f30c2e404c40c4227802a215473c401587720eec00a420d8c3e4bca0e8cfcf0ad9047e1a9811703de10d41b540778c3e2cea01ac3fd21fe41fc1a2401580ee0ecc01a8015051a10fa00ac035002a4b8403b83b3006a147400a804504aa003c08f86751f36214c0dd8071041a07441e0420d80b60bba0e8c51d109501de01a8015008a01dc1468255076643fc33a836d1f3621040dc81bd03de104c412890d104e21fa03bc035002a) (ReplayFast.packedGroup 6 0x268412b83cf133e268c333841d115e4c245b98921072a26740f2848f0a1e11c4212899a84af268412b88af0bc710744d145c5877e0f3c4cf85eb215d170600780ec8b7f003c07440138026009408e418780ae061a278c5f10c4d0bb62c7856c820b0bdc082427784ee499c27842bf857e0bb2266c0310d910b6616c84cc8b4b438c2bd88968b2b13cc31645938156046a125c55b049515f616a87b08ab33e9452a44758ab2265a21acfe508e9039621a80e48af32c1c43944818a9212022acd0931345155e2ab84d1099e26922abca7b09aa268227ac4f51301091e31282470c5915562fa8f56899b482c13644818a6e2cb223aca410656265a097c64b0c8204ba20ac2d50439102e88484cc87bb27cc26989ee8473076411c43818a02260209ad07f02690dee4f689ef098a27ca1aac9dd0f2633341128cdc867f43ac44a43178546356214cccb708ea33da042c38124ae10741bd4005801e17842ec85cd0bbe001412a8085203215ac29a858b18da180c14c88e913fe3acc74883dd19dd0a662ef85e10bb217340029091010a40642ec85e10b9a177c00292b118da084e4ff8414810b09542f085d90b9a177c00285f106a609b463683bd010a046c19f84f31511021617d807d1f9e4ac420a8503062e1fd420583670676196a002c56d0a96241c8c38551109a0d4c1ac8355169a084c002920d03f60ddc5f88b13179e2fa402891f300660214381867901e20a645ef82ab171d0f5608d87f48747477c4914217842e06fe0df8828857f0f5415f8a2483d7110c6a24095812a12020e3c1c703d5016e244805a8187030c1d141d786a6075a130c55704c11536100885e8a87080c2e04533808e1b7a0f5c1b903d5133653d8a73099a2682281d1b90a0621ea20cd19d2325045e08b91991bdd0d16601928f11ba106c52f40958386072c04a42cd88320b3420e8419068a0b32281c41d0bdd140619b89f289eb0cac4f144bb8236045a25ac99104f2268a18bc0151f123a4c4a38657021a35b46ae82bd1a710ae67398d1d1c9633a474083171cf10a564cb89a1134612fc45741cf839e09b2149c48b1c7108de0f2823682070a5414981031fe5098613092aa854f0a9c6eb42b3817a208413442b184f223d208bc117096a0ac415c8d3e85630acc1588d48822f045c588885c896b0ad415782b71b2d12ce65b84758582331a22fc28124850e2e22f84751d7e119475d40638822018c1c5448b9a960b046e1447f9d6a35a42298ec283ff33bc6f18e9d1d5e39ac7528d231d5600c402981fe813b357404e8dda87030e04481446d837a3d82035c03100d503e607c81a4887f1abc18f85fb052906a606a81a8887337b471c822919ed10d61168225199d0e061c08900886317fc18e43dd806640ba1ebce871d660af46f14263a2ae1a2c131865a87ab28dc17640f9823a03e40d143c1806600f465942a585aa455a08ac2a5022a375a1d3caaf065626d21c5c40f0186087a1c4c95300d227da1c1d19d023a202407d82e28703105c20e88f886f7106c55c43178a7a0c5a05fc0bf10750dd63228918868b105c45a4095812a201a197d0ed1e7e1684882431780fe0d82174c41b15790b2e16582e885df3d9c8f442cb87020bbc23082ca85df0e044988f1e85db29dc50a42e998ba0e0c79084431e59057e0af84b885c328543f98a00859f23cc76942cd883222ec20d89c48597112c78b41cf8ab60c5c0e78658857f13544c642a189a24632048c08f012100460089226851b1674869427f81f61952132ca0306662892123c5f7068108e60ed88a8846f07a40ef889e8463340c1608cba837f08c411b8cce809f013c1b98583203214b463680ff009e0dcc571804f06e6288a0b0cfe7037e05820c8c33b13c504061668de281c73cdc07181011d19061e2be826c82c339ec0c38d66814f029c0c880a7046e0582117c9ef13e2279c4c08f9513d1089e4a69111129d085e6f18cef046a39e210ac0a9103d046608c89270fba33120fcc1bb1fe903060608028837f04f409d8cb6826b018c1de407196320e9a027c071100227bc49589f103ca013c07f818506a619d42de85e3026a085c33a85bd0bc6169c1a989f1100227cc0df81211886166441089df25c22aa445f41bf900217942ff882f13c627b419690e6826b06fc050404f80e227bc49581e513e220040fc80051a0237fc02785a70b8a174409a89e5042a085e299839f104e27a44c0807d1f2a279a10ac9f3064e26041b588570646278c2f690e913d104d600289f1100208541cf88270ade01f47998134842b27bc4f9904913d1013e0028a4b121a3c041ba82c11b0603ec02789e50cea158c40b404f858214fc15e8667097e2c740278f8283f301c44f7892b038312444f4416199e208d46f3407182c2061403880a682c301c400285bd223a029c07f86750bc607e40b092e1042a16c41cf88311042070419d836c82c31e540b04215800a03fc2d382f712a2228c4a781e91552107449e82170242310c2cc882083f30bdc4a6407180e207e40c2407180e207e60fc822f0429085e4a785e50bfe20bc4a0894b065a1314877911a83f307e433a85e30b76212a0fcc1f901fe01c6038884a83f308bc0fc8215837e212a0fcc265045e16f4486839f109618ec7b78f65162a3cc49238245179a440c1a441cd83de3e720e0c21f0032))) (q (ReplayFast.packedGroup 6 0x44c48f412b8256493c1d14543865623d2299c0bf081d145669480d51d6113c606980d91a69134e1d487a089932a94783443190e221d402d84631e5d0e0e2cc918486cb09ec299427384e640e21acc1e306c9031626580c4838f07140e342b3801e2c020edc4cf03b50a3619d8ae88473077c11c4045866e0112009c013070509ae3c182b284c702b42184203a2b2098a08ac323022907b613d828c83bb134c33381530bd603cc2c0860a83b70794248887c82e7012c7a7412b83b2076c0ee88a48183003c28a80c10aa604ac7c880ed037607b41a0820302e6097c2a142038aa604ac1ac8f91040503068c38fcd0aa604ac060835904070bf402740c1a30e03b40dc80c101d105ce434826a8183080c4558b870992415c5bf808b01521b940b98289018113360078fbe86b3461c00780e916fe17dc26684f100fa0d642b444f1899a0d648c385bf16fe17dc278825f0ad113c626685bf0992461c2788b7f173a046c372830b0fe9155e1f885be8a2b415c07444f19642133682b85be8993461c2a982031061130e2798ec6896b01d42ab8a6b09a6299a253c0dd0d461ea2104c4a71b42352410488f2894f12d4104800f19860eac6d280531b6235b406c8d4900620b3c036851f0d1219ec25344b584120eac6d28db1001e330c6b68d4900a6210c16744a7873a0ffc2534209801e330c6a482331ad9007e01882090f2e1b1c20d801e894f0f846d54487827a08d426643578ad20f240274353853a00020d0c70f0cf6014c1ff81a107390aa64de845f116509ee8a7835706a609ec5a6820b06b20d4c1548be088e30fbc002446d8fc6132453d443b867e10ea0a3c14717b5111e0a382b5053a35c42218d74865f243c82a88fa86330574197831884c31034130840e873317742e5890686df19c40f9836e869f00dc8a9434b869e0d2c51c4343806e44ec90042118922084218ac12703b2132c062810f0d610b4e1198f82859f03647c140019cde0b3c696800f000233f2167c2cf001e33f2167ce6f1bf208cc1698ed500a60c5477283ef059d0c566fc82330a763e0c06c8eda85a737e4737823307560b3a000cdf904660b3c18a82d31dca034c6fc823300021a3434b882d07c23b6218ac2d31dca034c6fc8233012e0c547698065076a0fac7708ee3027a3b6c0748ecd0a16177c28a88c8862b37e42a0912d24d2043c0b5811b1af10b4e0698df9046600c429d92c90d9a1a6404d80071f050aa6154920c849325c43fb824880bb01741104295899e27a212bc0ab0b7d07ae0408f5d215242920b1c0ad09e102d673f8d1d016a39ca0a3c14708ba07aa0a3ce09088e3502073cf89224643d2061c0c301cd03960728fa0818b054c82340759242268c0b189a1062a269433181e5130203144cb83650dfa1da403a82570ba6266a03ac163134207944d18315134a260433180c5132e0d9437e86a104fa0be403a88af052a10740348f53091e26643eb899c818b26044d1816313420c544d2866303ca01d40a3846d115e0b4c20e8069068626640628f591e860efc4cf91090bd60e640d888348687058c4d08315134a198c1a1868088db051c1d8c1f304e702e42e04147934626442b982731302058c4d081e5028e22bc20e80690f521a8c1d841479346058c4d081e504e626442b9898100ea095c91587a90912123c3bf899d1f62051c5b989930f1e266212bc9a3062a058c4d08075082e266412b80bb1e864422209c39526110c5618a898087a7049417587fc8763264425a8fb4862b0c541d888af00d2058c4d0899b092207944d180730eca1d9c355869f111e06d49118140876322bc0b185e313410c560b189a11346199c4cd849103ca0ec4289876d0dfe0c544cb898106cb09f417c8364862b488c08d83148763268c4d08075082e266412b80bb09863d0c4cf431583e619c41a9807506e2166c007833b1326265434582851ab23e8c139c991130209cc4d1428f801e33c210dc00f009d058e2c188af130243344cb8163133a049c10d83151345086e0b1899d091a266a0b1c9a30b0622bc03a80e71332106c0588163132e19a431f898082c7127428e414785f618ea073c49b0742086c236841280eb268c4908075028e266406180e6828f24844c080750b0622bc03484a10fb214744cb407580ea2682073c0e71342248403ac0751335039e4ce8921024e268c2c190cd115e265c4cd848d062a2602061c3a101cd01d61e9849113460a3c4578417133202ec333864d0fca046c238882700ea1304261899f079e433c5c884bd0186419421d8163028e02a41d88bba80eb260417b80bb0922079428780750eca4194355899d024e1ff2238c98105ee488c05d8509134a155c57e807520ca26721e9c9a30cce12444c083d3093e267417b92230fa90f4e03e8eac868712444cd428f8cce01f42b78a9881cf1914329849b248101d600783cf133e0efc4d1866712420794248850f0ec21d3c35e89950eda1bfc3b387810af615dc05d83d300ea2104203807d0c9a19142b78653077a16142af80e701520f9c14789a50bae1892147c3cf133e0f4c1df87e50bd61714253899d0846121a073cbbb01ce0c7c0f9832306c6265a03ac841077e24840f2864d0fca0e4c1ef83e307c2266c29a84910a1e1d843a786bd132a0a3c014807524422eec073831f1fc607cc8e8834284af) (q (ReplayFast.packedGroup 6 0x943e284630c760e42012c38f0752009422e85d70d6500961c7842d0f661eec1d4813b0f7214e42cb84ff09f618bc3db8b5f22ca00947d983d10a6904ee1c783a90f7613f427c817107ca1edc2eb85d923ba1acc3e0872108ba04ea0b8c7bb075200e427d84f90f8a118c0b884d90eba4552216c7bb075211445f987350d061c7c3ad87091fc21ee427d84f923ba1edc1f28c630f8910864118120876f3d8c8a543a9885a1eec3e4815507520edc3e2817109fe13ec27e84f907264b744e287f913ae27541e7886f219d0ede0aa84ff09f20edc21089c502262b7a210c3df071e108483283a10176103498382550b2e2092210c15509fa13e457889d5021e25ea1dbc4fb09fa13841db80c315de274c0878978876f13fc27d89c302262b721d4c16b02aa108435983a90f8a0edc3e3844d0eb219ec29784d2889b0e3c27d84f909b61364301844d092d0ea61c783df09d213cc1d48b3b09de13fc27d84fd09f22b9c9838afe884305541c7848909ae1f142a187c708421ecc2798b3a8a870e3c27f84fb09fa13e41d692b309d213cc5738aff1676413226bc4d707721f1a26bc4890982447c0aa845909f204e44ba442d8f7610b41d587c8885b1e843e4804b09f60ed41dc86b30f8e14bc38a87130d061d7438f91dd0f6e0f7c3e284d702d605cc8cc87b30f86110421644d7871e13ec27c84d909b61104301849796761eca011c59101ea008a20fc71f04850e3e20f87a70f76135c1c784970f66150c3e48467184605522a1c41f0f760fb426b4497889e125a1c7c4d7083e1eec1c7849787da1f221c7c4d70f4e125c3dc8537083e1eec3de803f071e1c0c387824307ce1eda26bc7a7092e1ee43e284d70a861f2459485518eba1c242bd4543883e1eec3e284d7092e1ee43d383e3177a1eda26bc7a708c2115c32787c8883f1e9c24b87b90a861f143de84d70d66181431987c9083e134a26bc4d70f66115c594875d0eee0af43c882ab06521efc2d187c2883f181431987c909fe13f41da86b308ae2ca43ac83b90cf6107c3e345438f4e125c3dc84d70f661ef42a887c90a8618343db45438a6e13fc2a1862e8aa30f7c2a887b68c1b0aac306455189fe2d5c392869b09ae1ecc01b82c1229615440aa44d78c921f2432a87b709ae0f7c3e246558c921f2427f8b570e421a0c62984450c9f0ed4359464980721cba2a8c16b02e5150e29b8778892f1e9c2a184970f9214f43dd92f90f6e15441f287c50c66180c2b64497876a150c3d384fb09f21eec35983e107d60e4c3db87c523ba115c39086830eba314c24b84d90f6640f40aa463f89fe13f438e870f0cfa1c0c8da839a892f13ec27c8c62827704ec3a684968c771c240b892fe8c6713ec27c87cf08c249aa317d1dd0e3647fa313d17902a918365bc87c28a871e9c2a183e907e20fbc3df87b70f921f1497b84610e1e1c0c2bdc4df0f7915e61f487b68a87415c27f84fb07d2104452e8b7f07e2419a297c4ff09fa107a167c053059d068604081a089572204255444783ce4b4a0a3c579028e111c14e87ad1aed14ae2a188b2899b27d4968825104f90ec6327897484fb0ec451789e904fa13345348669128e0d6437c86ab05f214ac5338a690a5e2962295ca670172251c8078a630a5641a40d3427d94d209f44f4447f866201d2232c0970b7d0ec651783b1149910f61958af4825b16ec2bd8f73074218bc096843d07b1112e23f84651aca112c104460b80fa09a490645fb85823b12184c15106110c4e7c6830902a2272a048c0910625119623f844d08ca3ae21ccc11b013509ee13d83988bdf09ec32e409184f60242176c27b05d9017613d805c830f09ec0c345a584f6169216cc27b05b1073e13d81ce84ff09ec13f45e384f62baa0d5c27b035500ae13d802a8bbf09ec483405784f6015a2eec27b10c5175613d85d48a0f09ec283454d84f61532275c27b09d5167613d868a8a9f09ec2a7443d84f610f22b4c27b0ad1163e13d859c8a0b09ec2c744cb84f647821e4c27b0a090e7e13d83c886af09ec1cf412184f6048207bc27b01ed09b613d826c83ab09ec0ea40c988c603221a7c2b704110b4e195809a8207040c80a40c784f6457c063865c84c309ec1ab422b83b249b20e9d0cd0b0604aa0d2cae514ad04be1418c4281af43fc42082608137035c6c38d8d013636540978d8b0a8e34fc1dc8cbd03a63572097c0d71b0e0f8c06b8d871a1604bc1dc8cbc825f34fc04d8d95025e4b246ae412f8136365469f853b0d9a1a646c680d51eee001c16940d781ae003c65e40d79a7e1e8c6ae40c988c2082204dcd8d1aba01f406483f107ca0fac6858d8b1b0e00e406b808101361a6c386827b240a14f4104812f0241032606481a50393003c8f541a5819235746c98d8d034a32f41d68d8900fa0fbc1f08d0b1b16103406b8632834b03641f783e1034a01d446b84cb09a2135446d88dd247a2382064cd87019235ec6ae822b1a7d0326002800f197a07246c480530192361c69f854105a70b4c6ae41c99a7e09ec6c38005001e177465e80c11aae03244e886511a9a1c0c386870f0d360d3c68583f107d2364c6c588771b1e165c0e482ec8bbb32f40648d3f13a235347db80148b97012c8cc45c58502428a2e0c6730a351616025804707f50a2e14585348aef15046f5455384f202bc42c43a3928e) (ReplayFast.packedGroup 6 0x122c3fa84b304523e247d784b7128d03b6007805d033e073c07285e10a3a0d9c0768344839f003c08c405d801e024433a805d1f56013c2eb81cf095d01760cf809106ce07c419c805d039e081202ed0fd00b907c60cf8367012219d410181f1040b17643fa41f1833e0d9c33a809103e2060c02e41f1840608041a3821d07aa172402d85b11041073e7168220833f067c5b48675205602442ec81f1039e08820f8c00f085e10e412490ed038f0af4153419f8cea0dc40dc80ad033e17fc18f419f81222da40cf85d90cea40ac0f881c7233e09220f8cb690bc219d41b881bb0372193418e8f890866003c0cf876f1faa212a0e7ce2d0491071e007867504c22f2c125419f96d2173433a83710372088400b8019087e42ec0e782628123067c0e3807d012219d47cd81bb06da25fc2b1889b21bd071e04882fb12fe067e90d8091001e02ec7c84091801e19d40cf809103e60dc42e6807d0482098412b83570bfe0d1a048c255033e0bec007867500fa098490d89490bfe02441108b61002e43ea048cbcb04ce0d9c0484039807200cc01f8caa837f06fc07b8230837f332c8f38cb2835b033465982251969067e866800f0cea48a41a281be832f049c9424187873a0ffc1f08ef2830303ec5cc4175809616648cc84f30b6505c61ec859724fd055640883a2826300c494a411589e2145207bc2b5069d03d6923877a81e3117c92440cd846608b469b40c99eda2c8a05fc5d7017b176410d40b787a201e2051c18707e5027e12881ad10410096007809f009e1764012409f8bae009204ec4ab0bc5000e00180cc811f000c35f408d80061b02043c0030d09017e00186c280b71864309826c80b3027408a83171a71009612b8059010e11c402c808704ae001402c805b09e63b1c30a861b004a021c0e581bd038a095c12a8fcf00960bf47f588ab00be0b8a043cfcf01fe095c80c805900b6023c19e808d0c3600940cc808704ae09540b58e7d1c9637647408d1d00fe00dc04f869b0e1a1f3c7398531009603ec13f9183017a02fc80d408f810e130c02d4087804a095c7e781950145016e012808700b2023c7e782fd0b7a19b42a7825704aa13cc283805b06e9023e7e780ff1f9e095c0479019004a05ac6ec8e811a3a392c29f807f01c60f248c48ffb1ce5023e12b8fcf011e0cf4051d01901c5023e02c8419004902360479192810f011c0c585ee80bf10ac2f1405b804a063402c825701ee3fec00240598b2a19b4012819904ae09542f8862480af09742a640298fea0b542574025804a00a483e805714cd00a6014833d00b23cc43fa405989e6112a02bcfcf149a00a41918f4d0dea1bac3fa833d14860c8c1418f311f1a3d1c53240298492009612b8fcf2031008e02d8871086203246dc40098cce49f451a400380061acc1d7802280071ef40b887c70012000c22e813901e9000e00187a10f92002401284fd09f20fb43e28459075a1f1c09c84950e920fbc1f1870f0f72090c3db400982aa0024012818b023500260048023004a011c24480291e9e1f241f683e30a2e4bd402c8e2d150100a60118025008e06040cb91350f9200941f185c109724bd2011c0030f4100260018025071e00242cb8155008e3fe402b805f0046163c043847d168a30aa011c025008e0e3c2cb8ff90046095407e915f0051021e012838f0b2e3fe4023800309fe02340458feb0b1e11f45ff8bd50ebe315a02fc1f11e9d015e01280fd00be015c0c58f3480bf00941c785971ff2008c12a80fd008e000c043802900be1e8202bc02500ae070c1b24057804a0e3c2cb8ff9000613e40ea847d1846317c22a8a66804703f40238f4f00b206040c580a3016e04c40ea400982aa12243de805709be1c0c39880090006009427d84fd0f661e842148023236e03c43e1847b1e6a0bbc97a40098f7a015c26f87030e621c3c1c78025008e13fc27d84fd04aa1ecc21484270046002407885250b161f0c0e38f7f079a14d48b88c1d0f6d015e012844300ad05c600183b30f4103d627e84f91ed6137a02bc455236e3242001c0030f72003c0b8400381ea015c01284ff09f613f41f883e90f921acc3e287b708aa000c290851f078a1c441bc400389fe13ec27e80030c7e0e6c00383c682e3015c3e487c70a72487c297413b8062067a07ac3bb00ae1f243e380330a5e1c4c33d871f0e06009427f84fb071a148429c83c50af21ee202bc3b9004a1f1c29783ef07c61c4c3dc841f0f6d00961d480f50f7214e409d802502aa1eec01c838f1f8e4be438187b70e62015c3e1802302e1015e3dd83a901ea1ee429c92f90f6e0e3c0128155040a3cf42cc85bd0ba2015c41885b282e32c9c3d940f589fa0a6c3d984fb02ea0e3c012813b227a1f0c07a84290e661d2c313832909f205c424986b28537009409d8627015a0e3c0aa8597200e12c42104175804a04ec3138329071e44f43e183a908861acc0b8c38f0bb60a6c3e0413b87520e3c27d84fd02761ee40b881750652187c03b87bd0f66137c3818731084e162c2d9417582e21f141d487bb09f613e40ba855109b105c609d87b90f8a0ea41c784490f66165c8ae87c5075211243d984550d6600940aa838f0b2e44e43d087bb065205d43de83a90f7613fc27e85410ca2462438180070e0904ee1d4838720ed00963dd83a9007213ec27c813b0f72)))) (q (q (ReplayFast.packedGroup 6 0x2560f3828100e10076093801c80f312444a74077804a0362038c66508f20f0a026c15121e1010e01482928083017c00b40318772013a00bc017145207d400bcde3012a3ab403b8eab002e110c22084451d223abc75983eb07560ee47588e9d19de14ec02984870bb239e200bcde3002e3abc0188e79056e0a741578eb31cd60e0c74340318062003c03b8095077a01047488de309be1c343678541009a33ba020c09503361d0c7db8071080e06ac1384031802e3abc03b80951d5a0fb41d585bf04aa012c08d919d256620f44254017806217646f180171d22010410b912c808339e401880771d56378c04a8ead00860a741578e6b1d0e03ec2cc8f3d16e209ac164907f076638bc40c80411d3900c66f18eb3026e003c7598de3141a378c75980771d56025475680171d2233bc8f987090ee20af4743858d006216bc758403181f63dfc2df8004802f130400b804b00ee0fbc1dc83e107563fac0ff4017809601dc75580951d5a005c75983b907563a7401891c5018d00c66f18cef00620254756873b0d22176473c821716c9005e75880771d56163400b878b0b5d013609d8e2e802f01dc7558de3012a0ee467782b71cf2163475687170e720eac74e8053238a11bc26e8e6b084e0e6c71780fb16a2128c25283fd1692005c0268ea480ef378c03b8e79056e02fc759407780ee02746f185d91d6601e42ec80f880f33abc7588605012a3ab422b8e9109be1c1c3ba82bd05562c8c7438e6b0b46394203bc09d00ee03f403c802501ca00140078f3501d1039603c802502e501de73c8de3056e3acc15780771d0d0276072809c81f302541d5843b04e103966f185d91cf244fc07c80e51d2103e66f1817501f103965938ea51d62151c80384a30ca21c0c38783cb0102308c691409da2f20f5a04ac101013a358c2ec8eb31bc602541eb811b22f2009403c4095812a0af4743913522f2161204ecde30212027459940959d56175c75983b51d22113c00780e5012904060078217076a040207cc29d1cd5031e7f58e6a813b042430b85db1cf10256748912d1bc5023604686dd04b101e60f8800500963fac0f88005076a07c412a800500960804831915f0236056489a83e102be46742a58079230e07dc0e6809501f206348fb80c706d2027413740f981f23b1c0f7884b036e182c75d420183e20eac00241f788e207c62c985be834b046c4b18156830f13cc311861d097503660d3811b02ad029e6f582ab1cd901b6036800f1a0101b6032806d1cf601940d2406d9dea34041d58ef100a637fc0188e7b014e0364167806d0a3e14ec3448eff0cf6061a0eac85b12c60a0443341ab840206aa030c00f00c2088416d82d700be013c2eb85308307060c0c681d4807b00fc1e0403b807a00ec84a41dda5220e6202ac2c119c900be02a837d005d075e15d82bd0411073e15b8352839b07342ab847a839b4b741f58005043506de23687ed14cd067e0f484a6830b0ee41da804e82af017c6ad40bb80fe15041b0405f80fa02ec33a80911256055c02f89ef03ee0dcc7ea8f9d05ca0c8c4f08125030a3d0419d807513e6076408681430d523e9c15689ed0b9a3e2a0c2c0bb0122017c4f781f71f3a27847ea832306e60b94495867500fa278c2ce8285030a00944f989e9022216b4161800113da176c3fd41858176024402f819f13dd017e0ab80bb012219d40db807d00be27842cd8f9d18861f442b1921b117e06f40f7828306460c3c134841d00ea278c11e830680bf055c05d8091125619d403e82c9030a07344f585bb04da017c7a085f703ad017e05d82c9012224ac0c2805f13da07940db866702ae278c0e7802500ea13d408684c721ad073e4f6850913e60dec8858804839b01f40db80bb0122055c49581e5024a16dc0e686e9059219d40c2903705a2278c1418f410ac2075a02fc0bb012224ac0f28157001e19d40db807d039e27ac093805f009e0b9417d89e10b6e0734374903705a2278c1418f410c860cec0ebc075064e27ca0e6c6670a121da43a380730a2611dc45f84131e65017e0db866702ae02ec048892b0cea017c2de85cf13c24b847d588bf00ea1074660405f817602440e789eb0cea01f41368f8b03ae17944f189f3052a0cb41a680bb012224ac0f281b70cce055c2878a6d0ec215fc2c0805f0d6a16dc03a81cd13c1073e03e80bb0b7619d413685fd0bf2090429a4157817602444958157038227ba0abc0bb0122003c244804f05f627840e789e3125619d40fb8fd50a320c8c26081dd13da055c87986ef0d7243e4959807483bb13942718346839f02ec048800f0912013c4958675036e01f47a0807503b204340e789ef1faa0cec4f9866103ba27b47c585c913d2046c2d6820883bb27cc0a985eb058e27a20e7c0bb012224ac33a8f4100ea04340ec81b7048201f428480a10b7609b47c585f113da27cc28081dc836f27c404880ba833f3f54837834681db084453440e58bc2085a004c10f09a2002205dd019001e21440db807d04c2156c05d85ff23a502ee2df901880bb0244007805d039e17842ec84390ede03b436280e5033e02ec2df82270156046c7d784b2833f01740e7800f0bc21dbc07686c501ca072c1a28483109503b602e800f033e073c2f0876f0bb20244076820303e2147402583bd0742212a101c3670bde07c6007876f0872) (q (ReplayFast.packedGroup 6 0x209c02d400391ae43344a3810b00f2000c04580c1139222f409380730eca1aac4c3806902090306866810b128e03c446b80030116046c0868079083a199c4a380cb05ca1f540608a108197055c075841d0cce251c03987650ec61d9c3558fa70d3e032c4478a11024e050406f80d3002d037e02f8858819706c40da814100d2032c0bb879b06460cac26084c713fa1804509408b8236273404589468007042c08d88d7219a251c00189cd011704340608a148007235c8668947021603c433a80790006037c4c3808b00d2127c0738a2f025a2704076869d0e4e47541ca924d0041039e05782790ae61074034819e81bf000c46b810b0236251c4f4800f00f2022c03480c119d605bc06f400391ae01e420e8667219a251c085832300060cec03a84b5034e3f2c2da876703621a7c44789e88007046c03a812f14860c8c03c841d0cce251c0a8810d0b6a03cc2608a3b128e043419182eb024a0a1400180c11ab2039c509412f85f6127c450410b83de042c09789e9011604d603c841d002d04be8668a150cea3eac17d802282173e7402e88c48183022c034800f196d02468e7894681170244266400581160014020402380ba0bf2002c023000a017c1da83ab05da0fac2ec810b0a0600940604117867202c207cc4350bee288a078c239046e25a2076c41b1ea5030608d838a8173017c25740b193de24ac4f489f313c616b42f6832d21d102b60a9810081570aa40788bfc81532394542827511ed001600280238152176405482ed039202ac054800f0c2a17341cf85e10c4614141de8023004a04d493a8f9911a20bf41a082e30fd20a2a011c251017209f4834811b004502ae05485d9015214142b680a90a0a02b42ee86e50b7d02a62df80b1018202ac0548116818303b405880ad0aae183c0908fff106102c62df80ed01f20cec2ab861f0162003c06083e907de419c66f92e9248e07440ac825113ea12ba07cc0ed01f21f6c076c00f2412418c13040b1976616fa03cc07914e2253c0a48a79091e049c0588675026e01d40a58a7d01da291c19d812f0982139c5348a7502a606cc56987650ec21d143a78056825f17dc03a894f00f229c431485b114d2488c08d8601086e476c53a40ed826e01d403c8a71129e052453c848f03ca049c08680ed0d56053c0a140ed826e01d419580ed0c6202c4376804d061204bc51f40ed826e01d44a7814901da29e20a5c13700ea052453c807914e2253c247814f064d04de4a7814914f204dc53e814b029f0bdc4f8414b929e01e453881271e4e29a209bcfcf016302c409b814b14a902c652a807914e2253c0a48a79091e017c8068137004a02c453e4137829229e403a817d14aa01e4538894f091e017c09b900c829331b453e852d219a4b7403a855914aa138453a866500be253c0ec83630dfa1bcc37c874500f229c402b8a6880f301e44a740b1899e29a203cc00f0162052453c85bb093e01e40b9804e80f3053c4f88a5505f201e412b89f114aa0be402f88df00d2003c0128ce914fa177c2ec904a829f1904322800f04c105260a480b1816206bc2ac814e835f05cc1b98a7914d201d40588a7d03b612443b286ab0e7e0f4c5958a3f0846062e24f8f64816301d40588a7914d2124408d810d00be127c6b3417385f601744f840b180ea017c53480b1147e0bac8378a55049a12742d58a74816302c423f906f14a902c683781dd0b8629a4337807503b2017c52a834105ea0d742fb824d0dfa09b453a872b0ade059c91283bf212e237c8eb8a61016210141ca9280829f0d240ee414989364aca03cc14900f229a20a4d0250292483a0a5c333004a29f20a4d025004a11fa09bc47f14a9042e1f0840f081a06f4322807d24120fac28d83b5004a046c1c5821281c317ac0af40dd8b8a49bc83940998982062c04c84e701ba025c07085bf117d038607089ee81bb27bc06e88bf01c310744f840dd93e627a44f7807503be24ac087849103b604dc3b182e51f4e052419180e1240d02660c589ef00be130404c89e520aa139c90340998316139c0a588bf0316128c03a89ef03be1ffc401805f098227cc33190a10ec21d8c3b38fb10e4e3e9c3be869f066e1ad408589e90c1216b40898fdd0c7217a41828fa90362053c04c80dd0016277c0b9906b13cd05ce20091ed25e2014c33f400b84b6002c12c414b80ea07cc0d789f313de27c4333892b00ea130419b8321021a16d404b814b0e7a132c0b941af93de13044f888450ec63e9c49589e9087a071c4f181af067628d4172836e831701d426089ed031622fc49581b713d1071e87c83231f9906de4f789f10cce054c2488ad30ec63e9c23290b4831727bc4f8841d0081015e06286370311004e00981950db1004e0c58047036e1734023818b1fd6178460381950b1e457c17e8013043e015c012904304e60c0402f8a49068a3a1a0dbc1cb0bdd06ae2ec824883370eac8f74197838e3cea026c32b0099063619b82ac831312340cb4179883a154a098c03f026105d6334835882e7017c117404582d601120afc48d062903360668fac82b3074413e41378eca1d8c3558fa7028606bc0bc4101a1460cd4856835e811712840e640498116012207cc025068103a629881cf031237b2072c5e1256503668bc83fa818f48b412a8532807300e43688ccd005a343a04ec2470691) (ReplayFast.packedGroup 6 0x4a6403c40778c06169c012804d098201b42b785b10426027c039808d002a019c1989255010a044408d84e701ea01dc17380ab03162b2a055c4e715a201342128dac80ef027c54780ab0bb602f2033c0b70222090423a8077137626ac92889db064a0bd433481450d6e49c4223806716ed01de23a81110a1a1d943b087670e7e1c9c34f846b016626cc4de812d134e07ac0ad4015811a01cc2d8806d013e084c2b784c1009a00942d3801500ee063c120817f08ea02ce17a878c80ef02dc0888331026606ac0428251039206d4333850d198202cc3b28761032647b439f8727072a11a42008423077e422459780770191023e30886210b62040c18d8ff305120bec0dc8788811b077427680790b6201b404f893d098201b42b7894d04f23d52039c48901790056310801480db188430885d525e6009423f86110cda09b410b85bb0ac6188402685b1004a10d4081823d0aba09142a2805f00ea28ac1a581d1025628e45278a51015e04a40a9808f011a1d445a0404d809a19b403980030ac6206c026807309d619b40128c6d04da16ec2ea806d023622f40ab810d128d01ce63685b1042600c4026866d00e6130431583230006027c03c8a2f004a1aec50b82770b6201e453380730982000c04f8a2f042600c401281af13722acc2f98b1f23aa0efc1ca81310aa901ce00185b1013e27d403c82130ade01cc6368a1714ce3d54125407380060094039847f136901ce198814e809b013437586f50bee184c0018025023604ac0f28079110e19a404d81d506c501362fa85f70c2617943258003004a046c0f2888701360764026831305060a7c0ef85d900e5079608d822283bf1bc44ab41d992be04344d8404d809a43cc4e541b78712071a075c11101d5007e114801e834b076493240a58a5202920c3cfe91cad053e0018a4c80ef10940aa403182e2128400dc17104f601dc0f98171091201e40f28667004a01d456987610e9e157c0ef805f003606dc0028031030e06941fa8253029e2a720d2c3bf079e069c254849f034901de03c805f000a01040188247083a061c1068221000a01da106c025000a083458442218fce294a0b8c005043504c62dd8021044e127c0e192df097a05c208fd0ff1e6500661488019044100f64f8836320aa1bf437d86a10e561e0408f803d033e133c0d9411f941e133c503403da4e641540ad8b1f0b0e00b408f8081098a0edc978403b807a04c401d422392c60e9c04d40a984460a9202dc05b0151022e02d808a81e3016c31a40b780b603c2048c05b0121000e02d8002814b029405b404980b601220eac05b03a9094e02d847284a3016c295412b80b604aa125c05b065d021602d8084848f016c4ff401180b600420f6c05b03d900ae02d802a8487016c84c404580b60112120c05b059908e605285fe846f016c42d4231814a1d52117c05b068908b602d8b24844f02942f84217814a16e210ac05b11c5084e05288248407016c8f240cf80b6033a100c05b114d07fe02d88be83ef016c45641f580b623020f9c05b11ad07c602d88e083cb016c46e41dd80b6228a0e8c05b11a5073e02d88b0839b016c46741cb80b623ba0e4c05b11cd071e02d88ea836f016c46a41b580b623e20d9c05b118906c602d8912835f016c47d41ab80b6240a0d3c05b11b5069602d88d8833f016c466419380b623c20c7c05b116505fe02d88ba82fb016c476416380b622920aac05b11f904ce02d8900825f016c48240f980b6231a064c05b11fd029612a805b84ae003c02f812f0192016c17e80a50266288c07c4133814a04bc00285d902c503e621782d50bb20e12052c12f01920d041a485f706060bf42de800f11a2337c2df80a501f2055457b813282ab42ec2be4133801e016c2c1884b0edd03e633685f7025e0bf42de800f11a21fa424f848501f205f4097859f05b22fba07cc12f031e169409940c980b604bc2cd802280b7160c02d81f30191016e02085831e66160c04c800f11a205fc097800502360bf40aa87e90b7a19b407c805b048d063e0078cdf20e105fe4f985830c060afc0bf40c981920ff40c9417f82fe07cc4f88041031e105c0c9c00f11a2337c26589e6831f160c4f7417f93e219842df80970b06063c501893702fe26320c7c05f0082160c799812f05ca063c244918d125e0c9c4c1418f825e0acc0c782e5231d063e2c180a082fb0e9410a4113822639ca097c5bf001e013c2eb805f01a7034c07141139bba08d467640c99e660102055c1a5231a04ba054c0ab122202a408982d2807f00fc3028461019105de02f8cea82e710e414c82c1019905be26a9078819303241c8415983d242c47a9408d86a202320a7c56b032500c61da80050061052e38c82968293176408c41378992026a075c49101d504be08d815701960ec207cc62b01f2026a096c18f00362a1a085c3390631041620480d681e72c7c3948fca80e701cc16e40eb899e16b494b81da815302a454182b101522ac2073cb0312660bd4500401596d219d47e480e701d603cc2f082fb002a3e241fc800281e719d481640eb8bb22da2073cb69000a17640b180e700be0bec33a805d20560e042e5838481cf2da402f81aa81bf004c08d40d3895e3e0407440cb82224082060c2531a71009e2178026807700ec6a0408ba41a005a01bc0370d9501ce03082de80b7))) (q (q (ReplayFast.packedGroup 6 0xfc02d4035824e043c24681408067054c1634023a1fe022a009c3bb0bae00cc2574011833a001e00382530672004c1b54009806a075c09b40078012001c02f804c800f00242eb80b90672090c00483b500be0bfc002800f0076011c03a80111e721fd414c800715f20c2c5a8838d09160ddc381870d0e1607ec39b86cf027634e46e88467021a15242409125047e16a410785268023176c004c05f001206e40e1815d011207b4067804f00220c3410240118012059c0ae801102d206e40e181ed00be0162008c00903720dc4004815d0112033c0dc81c303da14740b381c500be191433882690816014446583e71eb208bc00b40098cea3d0410d80df05f6433404b8011001e018c02482e500be008c03c8075125607fc4f7810d083a0024060406385f6433402f8023087e01d4495809906760f74465405186b6025c49e805103ba02bc03c82790ae6142420e81e902f2086400d869d0d3e13041468fb10ece254412c911b214208f44a585c700e901464a690cd128500b600a86928017096c028807f005a002a030c0791566106c0d7405380f207cc20d8a58809b175c124404b877600ca01fcad905d204ba00ec11105ea123400e403993e2263420e81f6805f0b0400340298052017c02640298052017c017402980be09240718039005237b201cc02503e20af40cb8d0d01f6470c66380d5002d00be12480e3008e01f43038029800203ec8af811d2386012c74d88f316a210e200cd2790e0e1dd4386869b0e061cdc29b91a123362d4c5e1856701a242aa003c4af0bc212bc6f687f5000e00a400c8cf680534ac474d86471c72137c381867b07663afc75184dd08763ae200cc00725623afc6f684af0fea3ce474d820900ca04e48fa912d0e1205cc3a68fb7020e3a8c24c8eb8800f0ee410487f5095e37b4002808f002e001c69583e307da00640148e39077233dc1d583b51d460cfc75f802f10163ae2014c017095e1fd47db8029076a4bf408f821c8033005c1dc8173076a018c97e838b142d001e25780051bda25bc12487f519ee082406a800702e600a400c82ff0616061a003d201068649a43668007021a1a3c035403785aa0062019c05f002e0ebc01883b50bae00dc1298195007e011c6638ded1bba377c03e80331f8e014c3cf87030e0e148c2a3867b0eea0e746f0856508360f9c3168de908c206c201bc031008e005c1d783b50bae00dc01c8cc71bda37746868fc70e1a1a6c7e28dd1002e34346ee80471bbe0c446f0855d0126035c4e388791662285a01fc03f0bae034a01fc00f000a037c01b4001832e0e141518000806f011c03085a7056e0af401b8cad191a347468f837f22f234846938461007e44b468c82290302345201bc3b500c20af42d380470a76005c0379201006e1b34385807b035248147278a051d062e8c747407ba4021b343858ced02ee1f3c8bc8cf280df0ed403082bd00de03640bb406f802e0ed403082bd056e169c023853b00de044c08c80e901c60ae41b0830b00f6460c12785a10ad101be1da83fb22f2457c0cb8b51085d0186023853b00c2175c67b83b51d36005c288870d0d3645dc5c540618bae34aa023c047001e33d2023c085075e3a840408e990066175c762853d071a1c0c0378017010e37ac11a82291c6e011c0308d2901760af40d08e551d163aa4049811b030604140a54047810e011c7f580a6810b3af40408e99010e021476083fb08aa251c09e80df1cfd0216042808d0229021675e80811d32021c04683f7010a080409e8e7f22f217647458deb057a3b12046d1b7010d02061d58ea1002e02341f683df1a520454754802d034202048e5408d876a3b0497e80170756021c1da8ebd011a026c50b80bf08ae3b1204dc0fd07560ed402580c7079e0f440cd82311929023675e80170a163a8475b844108de2bc48268a16810f021c6f5808d1ad5023e6b58087011b17642fd40879bd635ac15a8e7e810b116c2218ec5164e3ada037c0531d3201bc762853d243237ac1608d6b014e0af407d8e8b1efe0452037c0530bb2175c73f8ebd027a15dc037408380d2038203ecdeb1bb6181c6f6406d802a01b203bc16303ea0bc42de8192806f14ec01b40738582055a005c083072e02bc0a8814d001501b6018822725bd019e0a483550ede116c21c405b872a12b202bc02500be0054026c11b049100562ec85d7009e175c00a85b10cda05c402686530c9a084c04f83b9014501361138120802b017c00a8621009a009408d809b1272005c08d809b046e107427680ca802b13b400a802500e900562d8806d042608bc036807d011a009405b856f098202ac03c801500da01cc04680570656019c02681110b62084c310827900ee021451e805b2416023c522408585d608aa03bc0af06a2009405b806d0ade188435386ad1f621a7c12c825b01b608f4105816d011e016c04381251541019e01280b70b62027c519804d0b62027c31084c10a1a1d9435583d30fa2289a02dc2fb03f2222202bc015011a009405b804d022201cc2d8806d013e084c2b786210982169c301806706620cac04280770a1a1d943b086ab0e8a1cfc393874f07a611a4211805b15222a0c53f8a8701e647541df839521122cbc54680571515016e211850d0ec21c9c08d80af015609e402d82151576100c2ba8395077e2cbc8448acc8157) (ReplayFast.packedGroup 6 0x15c7eb4007800e012c00b8f3d21da3e24185801b20860074172800b0332042c165807903e629647b48a4c803b001c00b90ed06163e2479e804b02e2002c0b581950332042c16584cd103602d200dc007002e43b41858f891e7a012c191801d002a0b9400580250332042c16589f5149a01e453581f31ea2013436d8a66802f001c0258171001e00442ec82d5001600940cc8003122e0d543b7845500be29ac023860508710046003804b0435002e08d8007817e003c00b8007001623cc0088fb70779002e0058002802f1784003400b801608cc57c401180220334119802e8023003c14c822500aa06b2005c00f197e0b046824007800e003c47981bf046612ba003c0f700e6309a001c01713de008414a81ff0006005c005801b00ea045c001892b0016005c0108075003602c40f789f11f961d84393841d02ba001c00881a30212012c015804f05ca2bf44f5802313c20704953402393e243ac960839523aa279a010c01b13e5000e00d89f303fe005c005801b125627c44f783dd154e27c47e587630efa1d9439f86e30d5610740b58381064204340218002802f4334005c02d0036481c0058039004624ac019801b0076005c4f881e300be417c37d87810dfa1bcc37c87450ce619a425092dd250e13044c3898b0bd6008420d89850822030c1df90af131100864f880210b12261431e80c30312262200bc92b003600cc01180390076017c005867309424b7494384c1002e27c40f1905f0dfa1ae437c86ab083600d450480ad140d00d60f189f10822030c1df80dd1426286c83c80d5006900ee4c789f103c6017c82f86fd0d7219cc01e400b8036481c01c80230ce6017c495803303c6006c4f8905f0dfa1ae401d800b007b128496e9287143213040208a20801700ec00e89f10066078c02f905f0dea3ec47e981fd0dfa1ae437c86ab0ae619cc01884a1250e011c0458549083600f44098a13141204040b780c3001600d450d403d8dfa1ae40c6403b8ce600cc4f8898f09424b7494384c1130e262c2d680948073008c339805f125600cc0f1801b094200b40fb819f00664a1c0d9804901f100b6296802380be006c495802313de00cc17a803303c627c494486fd0ed201140cf81db0365008e02f801b0046099400b80230066006c4f8841d0666067a011c033003624ac4f8802313de10740cf91010365008e4f880331256078c82f86f90e8a006c3c3802d24e626a41708039007e00ec01183cf143a0e5485b8a1e807327c4019927303c6417c37d8781007100b60b58787003624ac05089f10066078c82f86fb0f0200ec0168a2500730084505402d93e2078c82f86fd0ed219a42e9803d03660564503401b92560144012803305ea27c43348c6d0406017c02b805325120c8c37e87690d72006c01c85d3130d006e3368c6d003600b437088331425014e3368c6d003600b4019898d143e0934533405198da27bc028819100ad014601289f10cce24ac03a821113d1011615f8fca808712442d680eb09ee0f4c3f8846b0bce49e44798703058a03bc1434041821e05ea00ec1cd003a277c02f800f00ba24f417d806905ee33a200eca2f00f2010401989df00be010c0e381e712a606dc17c81750df21bf435586a1003a044409f80ed152e048c2418a92808700cc4ef805f00860bcc7c786fd0ed201440e780450541014601281cb03b60772021c0790066277c20e82f3097e1a1c24884c1099e01b44aa40418066017c636804102fa2a7c0f386730a5a128494389ad145e012454d40418116073420d8a2d018628c401981e70cd2277c02f8015127a28bc1728069091a2b0a010c5710e450056007805f004212bc2eb816100be008425780150bae007c7eb85b3128e165c0a340218096013a00fc3b507560ee401081850bb2010403c822f21fe0e4c8f780a50462017c4258171008e33c474f8ebf1bce14dc00f8e33043a087c8af804280430ed428e8c6d00be00840f881d1256607cc03a812b009205940d34049a1461bf437986b9066a13542f5807102f6114c1ed402180be005c03c841b076a14741d583b925fa4b341f681bb19620084028894514b612340244051876a0eac1ef840f081a06f4894404d8cee0014339911f013901262668053002d00ce02f8033026a0742022c49103b900fe208808a806700cc529403b8742008a019c079009200fc8eb80c3007619840198155019207742f5848d024e14b40e9818f021e031402287530d56050c1728077111500ce01d803f23ae0124330804d12ce17ac29681d30066248a026c04d13ca01a4024848d00be1284147404d93ca00ec01f80c323ae012402f866112ca2b24250852d25ba4b3403489b7037a0114007904107be0eac2074049835e27944a38069007e475c061803b0a5a26d455f8ac1024e039c0c6904f034901162d38044807f128402f803f007627940248ab515664acc4d981b502ca25840418ab68093005c959803b0cc2106c0c781af02ca03242f5815302560b1a01fc16500be4acc01d866113ca4b342dd812b037612141ca803f0bd601040308049083600cc4d940498bd604ac3308033031d00fe0648ab712ce106c03484ac807731b44f2822d18da04bc4b681e100d219cc250852d259a4a1c4df8ac703762b5401d8acf091a049c0af8035084a18dc3a0403b98da04bc0618021157a)) (q (ReplayFast.packedGroup 3 0xcc07892890df21b5400180010bc2002c22d80908003000411d400d80023772005c0011bcd00260008dda800f00046ec40059bda0006018801500be001c00f85d9000a037c06c8000800f007c002800f000e176440687a31755001e1028005803e00442ec8011000a00240038283001e000c103800d0212017c06f8047001600a468f803702ee3a34741801904720e7c12f8e4c80170034025800f00ce002a006c00f03ae092411981768013001c007801500be003400485d90492012c0338002801b017c00a80070bb21054005c00f00160af474d84392259002e00780268013041c005800901f63fac00680a88017) (ReplayFast.packedGroup 1 0x2000c02f805d05f6004c10d400181fe017c003800101ca0004636803300be11fc1a480088003017c07f80070bb2001400f800d00f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24413 : (runProg 6 (evenMask 217) (s24413,get4 s24413 0) p24413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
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
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h22 h26 h76 h82 h86 h88 h90 h100 h102 h104 h106 h116 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u100 Z2681 100) 116) 124)
  have u114 := (R u124 (R u116 (R u100 Z2687 100) 116) 124)
  have u120 := (R u124 (R u116 (R u100 Z2690 100) 116) 124)
  have u84 := (R u124 (R u116 (R u100 Z2693 100) 116) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24413 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4190 u22 22) u84 84) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5261 u84 84) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2001,(R Z6423 u104 104),Z2001,Z2001⟩,⟨(R u127 Z3166 127),(R Z7237 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4656 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1202,(R Z5440 u120 120),Z1202,Z1202⟩,⟨Z2237,(R Z6639 u104 104),Z2237,Z2237⟩,⟨Z3323,(R Z7511 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z447 65),Z4855,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1452,Z5856,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6824,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3620,Z7681,Z3620,Z3620⟩⟩,⟨⟨Z702,(R (R (R Z5057 u22 22) u84 84) u86 86),Z702,Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6164,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2875,Z7112,Z2875,Z2875⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4266 u22 22) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z967 u84 84) u115 115),(R Z5306 u84 84),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6488,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z3222,(R Z7283 u82 82),Z3222,Z3222⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4734 u76 76) u84 84),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u26 Z1292 26),Z5594,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6688,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨Z3397,(R Z7537 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z4905 u22 22) u76 76) u86 86),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1499,Z6011,Z1499,Z1499⟩,⟨(R u49 Z2510 49),(R Z6949 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3666,Z7765,Z3666,Z3666⟩⟩,⟨⟨Z720,(R (R Z5084 u22 22) u86 86),Z720,Z720⟩,⟨(R u100 Z1796 100),(R Z6200 u82 82),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2956 113),Z7136,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4344 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1046 u22 22),(R (R Z5352 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2137,(R Z6544 u104 104),Z2137,Z2137⟩,⟨(R u127 Z3248 127),(R Z7355 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4773 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1308 26),(R Z5733 u106 106),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2348,Z6743,Z2348,Z2348⟩,⟨Z3463,(R Z7562 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z587,(R (R (R Z4940 u22 22) u76 76) u86 86),Z587,Z587⟩,⟨(R (R Z1547 u86 86) u90 90),Z6083,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2551 49),(R Z7043 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3716⟩,⟨⟨(R u79 Z746 79),(R Z5165 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1885,(R Z6240 u88 88),Z1885,Z1885⟩,⟨(R u127 Z3057 127),Z7172,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4526 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1171,(R (R (R Z5394 u22 22) u86 86) u120 120),Z1171,Z1171⟩,⟨Z2153,Z6588,Z2153,Z2153⟩,⟨(R u63 Z3266 63),Z7479,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z380,(R (R Z4798 u22 22) u86 86),Z380,Z380⟩,⟨Z1392,(R (R Z5820 u106 106) u120 120),Z1392,Z1392⟩,⟨(R u102 Z2376 102),Z6774,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3564,Z7626,Z3564,Z3564⟩⟩,⟨⟨(R u79 Z656 79),(R Z5004 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1629,Z6131,Z1629,Z1629⟩,⟨Z2764,(R Z7086 u88 88),Z2764,Z2764⟩,Z3758⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5195 u22 22) u84 84) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1956 102),(R Z6354 u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u124 (R u116 Z3117 116) 124),(R (R Z7207 u82 82) u88 88),(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩,(R Z4108 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4202 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z887 u22 22),(R Z5287 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2016,Z6446,Z2016,Z2016⟩,⟨Z3200,(R Z7251 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4664 u106 106) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1273,(R Z5457 u106 106),Z1273,Z1273⟩,⟨Z2242,(R Z6652 u104 104),Z2242,Z2242⟩,⟨Z3351,(R Z7516 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z459,Z4877,Z459,Z459⟩,⟨Z1470,Z5883,Z1470,Z1470⟩,⟨Z2454,(R Z6887 u88 88),Z2454,Z2454⟩,⟨Z3637,Z7718,Z3637,Z3637⟩⟩,⟨⟨Z706,(R Z5067 u84 84),Z706,Z706⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6172 u82 82),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2884 u52 52),Z7119,(R Z2884 u52 52),(R Z2884 u52 52)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4286 u22 22) u86 86) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z973,(R (R Z5315 u22 22) u86 86),Z973,Z973⟩,⟨Z2105,Z6496,Z2105,Z2105⟩,⟨Z3226,(R Z7308 u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u102 Z286 102),(R Z4747 u76 76),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u26 Z1296 26),Z5628,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2317,Z6712,Z2317,Z2317⟩,⟨Z3433,(R Z7544 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4918 u76 76) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1504,Z6027,Z1504,Z1504⟩,⟨(R u113 Z2534 113),(R Z6957 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3684,Z7833,Z3684,Z3684⟩⟩,⟨⟨(R u15 Z726 15),(R Z5095 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1846 100),(R (R Z6208 u82 82) u104 104),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u26 Z2972 26),Z7147,(R u26 Z2972 26),(R u26 Z2972 26)⟩,(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4442 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1071 u86 86),(R (R Z5362 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2141,Z6551,Z2141,Z2141⟩,⟨(R u127 Z3252 127),(R Z7398 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z353,(R Z4780 u84 84),Z353,Z353⟩,⟨Z1341,Z5738,Z1341,Z1341⟩,⟨Z2354,(R Z6751 u82 82),Z2354,Z2354⟩,⟨Z3489,(R Z7571 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z591,(R (R (R Z4946 u22 22) u76 76) u86 86),Z591,Z591⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z6102 u82 82),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2707 49),(R Z7052 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3725⟩,⟨⟨(R u79 Z750 79),(R Z5172 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1894 u38 38),Z6276,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u124 Z3101 124),(R Z7178 u82 82),(R u124 Z3101 124),(R u124 Z3101 124)⟩,Z4046⟩⟩,⟨⟨⟨Z158,Z4550,Z158,Z158⟩,⟨(R Z1179 u88 88),(R (R (R (R Z5400 u22 22) u86 86) u106 106) u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2159,(R Z6604 u104 104),Z2159,Z2159⟩,⟨(R u63 Z3273 63),(R Z7491 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4806 u106 106),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u26 Z1396 26),Z5831,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u102 Z2383 102),(R Z6794 u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3578,(R Z7645 u104 104),Z3578,Z3578⟩⟩,⟨⟨Z669,(R Z5008 u76 76),Z669,Z669⟩,⟨Z1645,Z6139,Z1645,Z1645⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7091 u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3762⟩,⟨⟨(R u15 Z767 15),(R (R (R (R Z5201 u22 22) u84 84) u86 86) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1960 102),(R Z6370 u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z3126 63),(R (R Z7211 u82 82) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4230 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z925,(R (R Z5292 u84 84) u106 106),Z925,Z925⟩,⟨(R Z2027 u104 104),Z6456,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3209,(R Z7260 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z237 65),Z4680,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1282 u90 90),(R Z5461 u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2255,Z6659,Z2255,Z2255⟩,⟨Z3359,(R (R Z7524 u88 88) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4886 u106 106) u120 120),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1481,Z5968,Z1481,Z1481⟩,⟨Z2478,(R (R Z6910 u82 82) u104 104),Z2478,Z2478⟩,⟨Z3644,(R Z7734 u104 104),Z3644,Z3644⟩⟩,⟨⟨Z711,(R (R Z5073 u22 22) u86 86),Z711,Z711⟩,⟨(R Z1737 u38 38),(R Z6182 u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2932 49),Z7123,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4294 u22 22) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z981,(R (R Z5321 u22 22) u86 86),Z981,Z981⟩,⟨Z2121,(R Z6507 u104 104),Z2121,Z2121⟩,⟨(R u63 Z3232 63),(R Z7314 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4753,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1300 26),(R Z5660 u120 120),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2327,Z6726,Z2327,Z2327⟩,⟨Z3439,(R (R Z7550 u88 88) u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4929 u76 76) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1512 26),(R Z6036 u82 82),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2538 113),(R Z6994 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3697⟩,⟨⟨(R u15 Z732 15),(R Z5131 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1853 100),(R Z6216 u82 82),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u124 Z2992 124),(R Z7157 u104 104),(R u124 Z2992 124),(R u124 Z2992 124)⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4458 u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1129,(R (R Z5368 u22 22) u86 86),Z1129,Z1129⟩,⟨Z2145,Z6566,Z2145,Z2145⟩,⟨(R u127 Z3256 127),(R (R Z7404 u88 88) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z364,(R (R Z4786 u22 22) u86 86),Z364,Z364⟩,⟨Z1364,Z5743,Z1364,Z1364⟩,⟨Z2361,(R Z6759 u82 82),Z2361,Z2361⟩,⟨Z3498,Z7592,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6114 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2732 113),(R Z7061 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3735⟩,⟨⟨(R u79 Z754 79),(R Z5177 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1900 102),Z6304,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u124 (R u116 Z3108 116) 124),(R (R Z7188 u82 82) u88 88),(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4634,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1188,(R (R (R Z5405 u22 22) u86 86) u120 120),Z1188,Z1188⟩,⟨Z2210,Z6612,Z2210,Z2210⟩,⟨(R u127 Z3294 127),(R Z7501 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z406,Z4827,Z406,Z406⟩,⟨Z1402,(R Z5839 u106 106),Z1402,Z1402⟩,⟨Z2390,(R Z6801 u88 88),Z2390,Z2390⟩,⟨Z3596,Z7655,Z3596,Z3596⟩⟩,⟨⟨Z689,(R Z5031 u76 76),Z689,Z689⟩,⟨(R Z1656 u88 88),Z6146,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u63 Z2814 63),Z7097,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3773⟩,⟨⟨(R u79 Z788 79),(R (R (R (R Z5205 u22 22) u84 84) u86 86) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1970 102),(R Z6398 u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z3151 127),(R Z7216 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4162 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4250 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z960,(R (R Z5297 u84 84) u106 106),Z960,Z960⟩,⟨Z2039,Z6472,Z2039,Z2039⟩,⟨Z3216,(R (R Z7274 u82 82) u104 104),Z3216,Z3216⟩⟩,⟨⟨Z258,Z4696,Z258,Z258⟩,⟨Z1287,Z5499,Z1287,Z1287⟩,⟨(R (R Z2266 u36 36) u60 60),Z6675,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨Z3378,(R Z7529 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4891 u120 120),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1494,Z5988,Z1494,Z1494⟩,⟨Z2503,(R Z6932 u88 88),Z2503,Z2503⟩,⟨Z3651,Z7755,Z3651,Z3651⟩⟩,⟨⟨Z716,(R (R Z5080 u22 22) u86 86),Z716,Z716⟩,⟨(R Z1786 u36 36),(R Z6190 u82 82),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2947 113),(R Z7130 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4302 u22 22) u86 86) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z995 u52 52),(R (R Z5341 u22 22) u86 86),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨(R Z2131 u106 106),Z6516,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3238 63),(R Z7319 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4763,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1304 26),Z5728,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2343,Z6735,Z2343,Z2343⟩,⟨Z3456,(R Z7556 u88 88),Z3456,Z3456⟩⟩,⟨⟨Z580,(R (R (R Z4934 u76 76) u84 84) u120 120),Z580,Z580⟩,⟨Z1529,(R Z6075 u104 104),Z1529,Z1529⟩,⟨(R u49 Z2547 49),(R (R Z7039 u82 82) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3704⟩,⟨⟨(R u79 Z742 79),Z5143,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z6228 u82 82),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z7163,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4490,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1153,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1153,Z1153⟩,⟨Z2149,(R Z6575 u104 104),Z2149,Z2149⟩,⟨(R u127 Z3260 127),Z7412,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z372,(R (R Z4793 u22 22) u86 86),Z372,Z372⟩,⟨Z1376,(R Z5751 u120 120),Z1376,Z1376⟩,⟨(R Z2370 u38 38),Z6766,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3524,Z7611,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z645 79),(R Z4985 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6123,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2743 113),(R Z7082 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3742⟩,⟨⟨(R u15 Z759 15),Z5186,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1911,Z6330,Z1911,Z1911⟩,⟨(R u124 (R u116 Z3112 116) 124),(R (R Z7203 u82 82) u88 88),(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩,(R (R Z4096 u76 76) u106 106)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4648,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1192,(R (R (R Z5412 u22 22) u86 86) u120 120),Z1192,Z1192⟩,⟨Z2217,(R Z6631 u104 104),Z2217,Z2217⟩,⟨Z3317,(R (R Z7505 u88 88) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z437 65),Z4851,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1411,(R Z5846 u106 106),Z1411,Z1411⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6806,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3616,(R Z7672 u104 104),Z3616,Z3616⟩⟩,⟨⟨Z693,(R Z5042 u76 76),Z693,Z693⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6151,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2847 127),Z7106,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3816⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5239 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1975 102),Z6404,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z3162 127),(R Z7226 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4174⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4191 u22 22) u84 84) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5264 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2002,Z6430,Z2002,Z2002⟩,⟨Z3177,(R Z7243 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z211 1),(R Z4658 u106 106),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1235,Z5443,Z1235,Z1235⟩,⟨Z2238,(R Z6640 u104 104),Z2238,Z2238⟩,⟨Z3324,(R Z7512 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z449 65),(R Z4856 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1464,(R Z5857 u120 120),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6828,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3632,Z7691,Z3632,Z3632⟩⟩,⟨⟨Z703,(R Z5062 u84 84),Z703,Z703⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6166,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2880 u52 52),Z7113,(R Z2880 u52 52),(R Z2880 u52 52)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4270 u22 22) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z969 u115 115),(R (R Z5307 u84 84) u120 120),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z2083,Z6490,Z2083,Z2083⟩,⟨Z3223,(R Z7285 u82 82),Z3223,Z3223⟩⟩,⟨⟨Z275,(R (R (R Z4735 u22 22) u76 76) u86 86),Z275,Z275⟩,⟨(R u26 Z1293 26),(R Z5601 u106 106),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2295,Z6696,Z2295,Z2295⟩,⟨Z3399,(R Z7538 u88 88),Z3399,Z3399⟩⟩,⟨⟨Z512,(R Z4910 u76 76),Z512,Z512⟩,⟨Z1500,Z6012,Z1500,Z1500⟩,⟨(R u49 Z2514 49),(R (R Z6952 u88 88) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3668,Z7808,Z3668,Z3668⟩⟩,⟨⟨Z721,(R (R (R Z5085 u22 22) u86 86) u120 120),Z721,Z721⟩,⟨(R u100 Z1798 100),(R Z6202 u82 82),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2958 113),Z7139,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z3910 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4356,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1048 u22 22),(R (R (R Z5356 u22 22) u86 86) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2138,Z6546,Z2138,Z2138⟩,⟨(R u127 Z3249 127),Z7357,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4776 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1311 26),(R Z5734 u106 106),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2349,Z6747,Z2349,Z2349⟩,⟨Z3464,(R Z7563 u88 88),Z3464,Z3464⟩⟩,⟨⟨Z588,(R (R (R Z4941 u22 22) u76 76) u86 86),Z588,Z588⟩,⟨(R (R Z1548 u86 86) u90 90),Z6088,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2610 49),(R (R Z7046 u82 82) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3718⟩,⟨⟨(R u79 Z747 79),Z5167,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1886,Z6242,Z1886,Z1886⟩,⟨(R u127 Z3063 127),(R (R Z7174 u82 82) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4034⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4530,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1174,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1174,Z1174⟩,⟨Z2154,Z6599,Z2154,Z2154⟩,⟨(R u63 Z3267 63),Z7482,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z390,Z4800,Z390,Z390⟩,⟨Z1393,(R Z5822 u106 106),Z1393,Z1393⟩,⟨Z2377,Z6775,Z2377,Z2377⟩,⟨Z3566,Z7629,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5005 u76 76) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1630,Z6132,Z1630,Z1630⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7088 u88 88) u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3759⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5196 u22 22) u84 84) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1957 102),(R Z6356 u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u124 Z3120 124),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u124 Z3120 124),(R u124 Z3120 124)⟩,(R (R Z4110 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4206 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R Z5288 u84 84),Z917,Z917⟩,⟨Z2022,Z6448,Z2022,Z2022⟩,⟨Z3201,(R Z7252 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z226 65),(R Z4672 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1274,Z5458,Z1274,Z1274⟩,⟨Z2243,Z6654,Z2243,Z2243⟩,⟨Z3352,(R Z7520 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u26 Z465 26),(R Z4883 u106 106),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1478,Z5960,Z1478,Z1478⟩,⟨Z2465,Z6890,Z2465,Z2465⟩,⟨Z3639,Z7722,Z3639,Z3639⟩⟩,⟨⟨Z708,(R Z5068 u84 84),Z708,Z708⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6174 u82 82),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2912,Z7120,Z2912,Z2912⟩,Z3848⟩⟩,⟨⟨⟨Z35,(R (R (R Z4288 u22 22) u86 86) u106 106),Z35,Z35⟩,⟨Z975,(R (R Z5316 u22 22) u86 86),Z975,Z975⟩,⟨Z2107,Z6499,Z2107,Z2107⟩,⟨Z3227,(R Z7309 u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4748 u76 76) u120 120),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u26 Z1297 26),Z5639,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2318,(R Z6714 u82 82),Z2318,Z2318⟩,⟨Z3434,(R (R Z7546 u88 88) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R (R Z4921 u22 22) u76 76) u84 84) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1506 26),Z6028,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2535 113),(R Z6958 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3686,Z7836,Z3686,Z3686⟩⟩,⟨⟨(R u15 Z727 15),Z5098,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z6210 u82 82),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2982,Z7151,Z2982,Z2982⟩,(R (R Z3986 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4444 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1072 u86 86),(R (R Z5365 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2142,Z6552,Z2142,Z2142⟩,⟨(R u127 Z3253 127),(R Z7399 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z354,(R (R Z4781 u84 84) u120 120),Z354,Z354⟩,⟨Z1355,Z5739,Z1355,Z1355⟩,⟨Z2355,(R Z6752 u82 82),Z2355,Z2355⟩,⟨Z3491,Z7573,Z3491,Z3491⟩⟩,⟨⟨Z618,(R (R (R Z4947 u22 22) u76 76) u86 86),Z618,Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6104 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2719 49),(R Z7054 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3726⟩,⟨⟨(R u79 Z751 79),(R Z5173 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1896 u38 38),Z6280,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u124 (R u116 Z3105 116) 124),(R (R Z7181 u82 82) u104 104),(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩,(R (R Z4054 u76 76) u84 84)⟩⟩,⟨⟨⟨Z162,(R Z4622 u106 106),Z162,Z162⟩,⟨(R Z1180 u88 88),(R (R (R Z5402 u22 22) u86 86) u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2162,Z6608,Z2162,Z2162⟩,⟨(R u63 Z3274 63),(R (R Z7494 u88 88) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4809,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 Z1397 26),(R Z5832 u120 120),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2384,(R Z6795 u88 88),Z2384,Z2384⟩,⟨Z3589,Z7646,Z3589,Z3589⟩⟩,⟨⟨Z671,(R (R Z5009 u76 76) u120 120),Z671,Z671⟩,⟨(R Z1653 u88 88),Z6140,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u102 Z2787 102),(R Z7093 u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3763⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5202 u22 22) u84 84) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1967 102),(R (R Z6374 u88 88) u104 104),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z3127 63),(R (R Z7213 u82 82) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4235 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,(R (R Z5293 u84 84) u106 106),Z926,Z926⟩,⟨(R Z2028 u104 104),Z6463,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3210,(R Z7267 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u65 Z239 65),(R Z4682 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1283 u90 90),Z5484,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2263 u36 36) u60 60),Z6660,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨Z3372,(R Z7525 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u26 Z478 26),(R Z4888 u106 106),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1482,(R Z5974 u88 88),Z1482,Z1482⟩,⟨Z2479,(R Z6912 u82 82),Z2479,Z2479⟩,⟨Z3645,(R Z7749 u104 104),Z3645,Z3645⟩⟩,⟨⟨Z712,(R (R Z5075 u22 22) u86 86),Z712,Z712⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z6184 u82 82),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2940 113),Z7124,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4296 u22 22) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z982,(R (R Z5323 u22 22) u86 86),Z982,Z982⟩,⟨Z2122,(R Z6508 u104 104),Z2122,Z2122⟩,⟨(R u63 Z3233 63),(R Z7315 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4757,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1301 26),(R Z5725 u106 106),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2329,(R Z6731 u82 82),Z2329,Z2329⟩,⟨Z3451,(R (R Z7551 u88 88) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4930 u76 76) u84 84) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1513 26),Z6055,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2539 113),(R Z7017 u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3699⟩,⟨⟨(R u15 Z734 15),Z5140,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z6218 u82 82),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R (R (R Z3016 u90 90) u106 106) u114 114),Z7158,(R (R (R Z3016 u90 90) u106 106) u114 114),(R (R (R Z3016 u90 90) u106 106) u114 114)⟩,Z4006⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4466,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1130,(R (R Z5369 u22 22) u86 86),Z1130,Z1130⟩,⟨Z2146,Z6567,Z2146,Z2146⟩,⟨(R u127 Z3257 127),(R Z7406 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z365,(R (R Z4788 u22 22) u86 86),Z365,Z365⟩,⟨Z1366,(R Z5744 u120 120),Z1366,Z1366⟩,⟨Z2364,(R Z6760 u82 82),Z2364,Z2364⟩,⟨Z3505,Z7596,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z622 15),(R Z4962 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6118,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2733 113),Z7063,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3737⟩,⟨⟨(R u79 Z755 79),Z5178,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1901 102),Z6310,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u124 Z3109 124),(R Z7191 u82 82),(R u124 Z3109 124),(R u124 Z3109 124)⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4636,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1189,(R (R Z5408 u22 22) u86 86),Z1189,Z1189⟩,⟨Z2211,Z6615,Z2211,Z2211⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z7502 u88 88),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4835 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1405 26),(R (R Z5840 u106 106) u120 120),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u102 Z2394 102),(R Z6802 u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3613,Z7662,Z3613,Z3613⟩⟩,⟨⟨Z690,(R Z5032 u76 76),Z690,Z690⟩,⟨(R Z1657 u88 88),Z6147,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 Z2815 63),(R Z7100 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3810⟩,⟨⟨(R u79 Z792 79),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6399 u88 88),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z3152 127),(R Z7217 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4164 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4254 u22 22) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R Z5298 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2040,Z6474,Z2040,Z2040⟩,⟨Z3218,(R (R Z7277 u82 82) u104 104),Z3218,Z3218⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4710 u120 120),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u26 Z1289 26),(R Z5500 u120 120),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u100 Z2273 100),Z6676,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3380,(R Z7530 u88 88),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4897,(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1495,(R Z6003 u104 104),Z1495,Z1495⟩,⟨(R Z2504 u104 104),(R Z6946 u88 88),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3661,Z7758,Z3661,Z3661⟩⟩,⟨⟨Z717,(R (R (R Z5081 u22 22) u86 86) u106 106),Z717,Z717⟩,⟨(R Z1787 u36 36),(R Z6192 u82 82),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2952 113),Z7131,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4304 u22 22) u86 86) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z996 u52 52),(R (R (R Z5345 u22 22) u86 86) u106 106),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R Z2133 u106 106),Z6530,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3239 63),Z7321,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4764,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1305 26),(R Z5729 u120 120),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2344,Z6736,Z2344,Z2344⟩,⟨Z3458,(R Z7557 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z581,(R (R Z4936 u76 76) u84 84),Z581,Z581⟩,⟨Z1530,Z6079,Z1530,Z1530⟩,⟨(R u49 Z2548 49),(R Z7040 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3706⟩,⟨⟨(R u79 Z743 79),Z5144,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z6230 u82 82),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7165,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,Z4026⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4494,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1154,(R (R Z5391 u22 22) u86 86),Z1154,Z1154⟩,⟨Z2150,Z6580,Z2150,Z2150⟩,⟨(R u127 Z3261 127),(R Z7427 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z377,(R (R Z4794 u22 22) u86 86),Z377,Z377⟩,⟨Z1381,(R Z5817 u106 106),Z1381,Z1381⟩,⟨(R Z2372 u38 38),Z6767,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3536,(R Z7617 u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z646 79),(R Z4987 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1606,Z6124,Z1606,Z1606⟩,⟨(R u113 Z2744 113),(R Z7083 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3745⟩,⟨⟨(R u15 Z760 15),(R Z5187 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1917,Z6336,Z1917,Z1917⟩,⟨(R u124 Z3113 124),(R (R Z7204 u82 82) u88 88),(R u124 Z3113 124),(R u124 Z3113 124)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z4650 u106 106),Z194,Z194⟩,⟨Z1199,(R (R Z5414 u22 22) u86 86),Z1199,Z1199⟩,⟨Z2229,(R Z6632 u104 104),Z2229,Z2229⟩,⟨Z3318,(R Z7507 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z440 65),(R Z4852 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 Z1427 124),(R (R Z5847 u106 106) u120 120),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6811 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3617,Z7673,Z3617,Z3617⟩⟩,⟨⟨Z694,(R Z5043 u76 76),Z694,Z694⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6152,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2852 127),Z7107,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3817⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5240 u84 84) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6408,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z3163 127),(R Z7227 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4176⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4192 u22 22) u84 84) u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5267 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2003,Z6432,Z2003,Z2003⟩,⟨Z3194,(R Z7247 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u1 Z213 1),(R Z4660 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1236 26),(R Z5451 u120 120),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2240,(R Z6647 u104 104),Z2240,Z2240⟩,⟨Z3325,(R Z7513 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z450 65),Z4858,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1465,Z5859,Z1465,Z1465⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6847,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3633,Z7692,Z3633,Z3633⟩⟩,⟨⟨Z704,(R Z5065 u84 84),Z704,Z704⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6168,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2881 u52 52),Z7117,(R Z2881 u52 52),(R Z2881 u52 52)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4272 u22 22) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z971,(R Z5309 u84 84),Z971,Z971⟩,⟨Z2084,Z6492,Z2084,Z2084⟩,⟨Z3224,(R Z7286 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u102 Z277 102),(R Z4740 u76 76),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u26 Z1294 26),Z5604,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2300,Z6698,Z2300,Z2300⟩,⟨Z3420,(R (R Z7539 u88 88) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4914 u76 76) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u26 Z1501 26),Z6015,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2518 49),(R Z6954 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3670,Z7811,Z3670,Z3670⟩⟩,⟨⟨Z722,(R (R Z5087 u22 22) u86 86),Z722,Z722⟩,⟨(R u100 Z1800 100),(R Z6204 u82 82),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2961,Z7144,Z2961,Z2961⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4422,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1064,(R (R Z5359 u22 22) u86 86),Z1064,Z1064⟩,⟨Z2139,Z6547,Z2139,Z2139⟩,⟨(R u127 Z3250 127),(R Z7379 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4777 u84 84) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1313 26),(R (R Z5735 u106 106) u120 120),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2351,(R Z6748 u82 82),Z2351,Z2351⟩,⟨Z3465,(R Z7566 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z589,(R (R (R Z4944 u22 22) u76 76) u86 86),Z589,Z589⟩,⟨(R Z1549 u90 90),Z6098,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2700,(R Z7047 u82 82),Z2700,Z2700⟩,Z3719⟩,⟨⟨(R u79 Z748 79),Z5168,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1892 u38 38),Z6246,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u124 (R u116 Z3099 116) 124),(R Z7176 u82 82),(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩,Z4036⟩⟩,⟨⟨⟨Z141,Z4538,Z141,Z141⟩,⟨(R Z1176 u88 88),(R (R (R Z5398 u22 22) u86 86) u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2155,Z6600,Z2155,Z2155⟩,⟨(R u63 Z3268 63),(R Z7489 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4801,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1394,Z5824,Z1394,Z1394⟩,⟨Z2378,Z6778,Z2378,Z2378⟩,⟨Z3572,Z7632,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z659 79),(R Z5006 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1631,Z6135,Z1631,Z1631⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7089 u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3760⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5197 u22 22) u84 84) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1958 102),(R Z6359 u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z3124,(R (R Z7209 u82 82) u88 88),Z3124,Z3124⟩,(R (R Z4126 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4210 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z922,(R (R Z5289 u84 84) u120 120),Z922,Z922⟩,⟨(R Z2024 u104 104),Z6452,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3203,(R Z7256 u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z227 65),Z4674,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1277,Z5459,Z1277,Z1277⟩,⟨Z2246,Z6655,Z2246,Z2246⟩,⟨Z3353,(R Z7521 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u26 Z471 26),(R Z4884 u106 106),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1479,(R Z5962 u82 82),Z1479,Z1479⟩,⟨Z2476,(R (R Z6903 u82 82) u88 88),Z2476,Z2476⟩,⟨Z3641,Z7723,Z3641,Z3641⟩⟩,⟨⟨Z709,(R Z5069 u84 84),Z709,Z709⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6176 u82 82),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2920 49),(R Z7121 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4290 u22 22) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z976,(R (R Z5319 u22 22) u86 86),Z976,Z976⟩,⟨Z2108,Z6500,Z2108,Z2108⟩,⟨Z3228,(R Z7310 u88 88),Z3228,Z3228⟩⟩,⟨⟨(R Z294 u86 86),(R Z4751 u84 84),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u26 Z1298 26),Z5643,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2319,(R Z6717 u88 88),Z2319,Z2319⟩,⟨Z3436,(R (R Z7547 u88 88) u104 104),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4922 u76 76) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1507 26),Z6030,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2536 113),Z6970,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3690,Z7839,Z3690,Z3690⟩⟩,⟨⟨(R u15 Z730 15),(R Z5099 u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1848 100),(R Z6212 u82 82),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u26 Z2984 26),(R Z7152 u104 104),(R u26 Z2984 26),(R u26 Z2984 26)⟩,(R (R Z3988 u22 22) u86 86)⟩⟩,⟨⟨⟨Z88,Z4446,Z88,Z88⟩,⟨(R Z1074 u86 86),(R (R (R Z5366 u22 22) u86 86) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2143,Z6555,Z2143,Z2143⟩,⟨(R u127 Z3254 127),(R Z7400 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z356,(R Z4783 u84 84),Z356,Z356⟩,⟨Z1356,(R Z5740 u120 120),Z1356,Z1356⟩,⟨Z2358,(R Z6754 u82 82),Z2358,Z2358⟩,⟨Z3495,Z7577,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6106,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2727 113),Z7057,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3729⟩,⟨⟨(R u79 Z752 79),(R Z5174 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1897,Z6290,Z1897,Z1897⟩,⟨(R u124 (R u116 Z3106 116) 124),(R Z7183 u82 82),(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩,(R (R (R Z4058 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4624 u106 106),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1181,(R (R Z5403 u22 22) u86 86),Z1181,Z1181⟩,⟨Z2189,Z6610,Z2189,Z2189⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7499 u88 88),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4810 u120 120),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1399,Z5834,Z1399,Z1399⟩,⟨(R u102 Z2388 102),(R Z6796 u88 88),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3593,Z7647,Z3593,Z3593⟩⟩,⟨⟨Z679,(R Z5011 u76 76),Z679,Z679⟩,⟨(R Z1654 u88 88),(R Z6143 u104 104),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R (R Z2801 u86 86) u114 114) u120 120),(R Z7094 u88 88),(R (R (R Z2801 u86 86) u114 114) u120 120),(R (R (R Z2801 u86 86) u114 114) u120 120)⟩,Z3764⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5203 u22 22) u84 84) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1968 102),(R Z6382 u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z3128 63),(R (R Z7214 u82 82) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4238 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,(R (R Z5294 u84 84) u106 106),Z940,Z940⟩,⟨Z2029,Z6464,Z2029,Z2029⟩,⟨Z3212,(R (R Z7272 u82 82) u104 104),Z3212,Z3212⟩⟩,⟨⟨Z244,Z4690,Z244,Z244⟩,⟨(R Z1285 u90 90),(R (R Z5491 u106 106) u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2264 u36 36),Z6670,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3373,(R Z7526 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z481,Z4889,Z481,Z481⟩,⟨Z1490,Z5982,Z1490,Z1490⟩,⟨(R Z2501 u104 104),(R Z6918 u88 88),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3647,(R Z7753 u104 104),Z3647,Z3647⟩⟩,⟨⟨Z714,(R (R Z5076 u22 22) u86 86),Z714,Z714⟩,⟨Z1765,(R Z6186 u82 82),Z1765,Z1765⟩,⟨(R u113 Z2943 113),Z7126,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4298 u22 22) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z984,(R (R (R Z5324 u22 22) u86 86) u120 120),Z984,Z984⟩,⟨Z2128,Z6512,Z2128,Z2128⟩,⟨(R u63 Z3235 63),(R Z7316 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4760,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1302 26),Z5726,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2338,Z6732,Z2338,Z2338⟩,⟨Z3452,(R Z7553 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4931 u76 76) u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1516,Z6056,Z1516,Z1516⟩,⟨(R (R (R u113 Z2540 113) u114 114) u115 115),(R Z7020 u104 104),(R (R (R u113 Z2540 113) u114 114) u115 115),(R (R (R u113 Z2540 113) u114 114) u115 115)⟩,Z3701⟩,⟨⟨(R u15 Z735 15),(R Z5141 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z6220 u82 82),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z3018,Z7159,Z3018,Z3018⟩,Z4018⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4486 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1141,(R (R (R Z5370 u22 22) u86 86) u120 120),Z1141,Z1141⟩,⟨Z2147,Z6568,Z2147,Z2147⟩,⟨(R u127 Z3258 127),(R Z7409 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z366,(R (R Z4791 u22 22) u86 86),Z366,Z366⟩,⟨Z1369,Z5746,Z1369,Z1369⟩,⟨Z2367,(R Z6763 u82 82),Z2367,Z2367⟩,⟨Z3510,Z7604,Z3510,Z3510⟩⟩,⟨⟨(R u15 Z630 15),(R Z4965 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6120,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2738 113),(R Z7068 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3739⟩,⟨⟨(R u79 Z757 79),Z5179,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1905 102),Z6315,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u124 Z3110 124),(R Z7197 u82 82),(R u124 Z3110 124),(R u124 Z3110 124)⟩,(R Z4078 u76 76)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4638 u120 120),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1190,(R (R (R Z5409 u22 22) u86 86) u120 120),Z1190,Z1190⟩,⟨Z2212,Z6616,Z2212,Z2212⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7503 u88 88),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4838,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1406 26),(R Z5843 u106 106),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R Z2397 u106 106),(R Z6804 u88 88),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3614,(R Z7668 u104 104),Z3614,Z3614⟩⟩,⟨⟨Z691,(R (R Z5038 u76 76) u106 106),Z691,Z691⟩,⟨Z1659,Z6148,Z1659,Z1659⟩,⟨(R u63 Z2826 63),Z7101,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3813⟩,⟨⟨(R u79 Z793 79),(R (R Z5215 u84 84) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6400 u88 88),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z3153 127),(R (R Z7220 u82 82) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4166⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4262 u22 22) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z965 u84 84) u115 115),(R Z5299 u84 84),(R (R Z965 u84 84) u115 115),(R (R Z965 u84 84) u115 115)⟩,⟨Z2050,Z6476,Z2050,Z2050⟩,⟨Z3220,(R Z7278 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4720,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u26 Z1290 26),(R Z5503 u120 120),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u124 Z2274 124),Z6682,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3392,(R (R Z7532 u88 88) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z4898 u120 120),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1496,Z6007,Z1496,Z1496⟩,⟨(R Z2505 u104 104),(R Z6947 u88 88),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3663,Z7759,Z3663,Z3663⟩⟩,⟨⟨Z718,(R (R Z5082 u22 22) u86 86),Z718,Z718⟩,⟨(R Z1788 u36 36),(R Z6194 u82 82),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2953 113),Z7132,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4310 u22 22) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R (R Z5348 u22 22) u86 86),Z1023,Z1023⟩,⟨(R Z2134 u106 106),Z6532,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3241 63),(R Z7336 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4765 u120 120),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1306 26),Z5731,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2345,Z6737,Z2345,Z2345⟩,⟨Z3460,(R Z7559 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z585,(R (R (R Z4937 u22 22) u76 76) u86 86),Z585,Z585⟩,⟨Z1536,Z6080,Z1536,Z1536⟩,⟨(R u49 Z2549 49),(R Z7041 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3708⟩,⟨⟨(R u79 Z744 79),(R Z5145 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z6231 u82 82),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u127 (R u124 Z3051 124) 127),Z7166,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4502 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,(R (R Z5392 u22 22) u86 86),Z1167,Z1167⟩,⟨Z2151,Z6583,Z2151,Z2151⟩,⟨(R u127 Z3262 127),Z7429,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z378,(R (R Z4795 u22 22) u86 86),Z378,Z378⟩,⟨Z1389,(R Z5818 u106 106),Z1389,Z1389⟩,⟨(R Z2373 u38 38),Z6769,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3540,Z7618,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4988 u76 76) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1627,Z6128,Z1627,Z1627⟩,⟨(R u113 Z2745 113),(R Z7084 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3746⟩,⟨⟨(R u15 Z761 15),Z5189,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1923,Z6348,Z1923,Z1923⟩,⟨(R u124 (R u116 Z3114 116) 124),(R (R Z7205 u82 82) u88 88),(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4652 u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1200,(R (R (R Z5416 u22 22) u86 86) u120 120),Z1200,Z1200⟩,⟨Z2230,(R Z6634 u104 104),Z2230,Z2230⟩,⟨Z3320,(R Z7508 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z441 65),Z4853,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5849 u106 106),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6817,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3618,Z7677,Z3618,Z3618⟩⟩,⟨⟨Z696,(R (R Z5044 u76 76) u120 120),Z696,Z696⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6155,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2855 u115 115) u120 120),Z7108,(R (R Z2855 u115 115) u120 120),(R (R Z2855 u115 115) u120 120)⟩,Z3823⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5251 u84 84) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,Z6410,Z1977,Z1977⟩,⟨(R u127 Z3164 127),(R (R Z7231 u82 82) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4186⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4194 u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u26 Z878 26),(R (R Z5285 u84 84) u106 106),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z2015,Z6436,Z2015,Z2015⟩,⟨Z3195,(R (R Z7250 u82 82) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4662 u106 106) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1261,Z5456,Z1261,Z1261⟩,⟨Z2241,(R Z6651 u104 104),Z2241,Z2241⟩,⟨Z3326,(R (R Z7515 u88 88) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z452 65),(R Z4876 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1468,Z5865,Z1468,Z1468⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6864 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3635,Z7696,Z3635,Z3635⟩⟩,⟨⟨Z705,(R (R Z5066 u84 84) u106 106),Z705,Z705⟩,⟨Z1712,(R Z6170 u82 82),Z1712,Z1712⟩,⟨Z2883,Z7118,Z2883,Z2883⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4284 u22 22) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z972,(R (R Z5314 u22 22) u86 86),Z972,Z972⟩,⟨Z2104,Z6494,Z2104,Z2104⟩,⟨Z3225,(R Z7300 u104 104),Z3225,Z3225⟩⟩,⟨⟨Z284,(R (R Z4744 u76 76) u106 106),Z284,Z284⟩,⟨(R u26 Z1295 26),(R Z5605 u120 120),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2316,Z6700,Z2316,Z2316⟩,⟨Z3432,(R Z7541 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z519 15),(R Z4917 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1503,Z6016,Z1503,Z1503⟩,⟨(R u49 Z2524 49),(R Z6955 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3680,(R Z7826 u104 104),Z3680,Z3680⟩⟩,⟨⟨Z723,Z5091,Z723,Z723⟩,⟨(R Z1817 u115 115),(R (R Z6207 u82 82) u104 104),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2965,Z7146,Z2965,Z2965⟩,Z3980⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4426,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1070 u86 86),(R (R (R Z5360 u22 22) u86 86) u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2140,Z6548,Z2140,Z2140⟩,⟨(R u127 Z3251 127),Z7391,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z349,(R Z4779 u84 84),Z349,Z349⟩,⟨(R u26 Z1314 26),(R Z5737 u106 106),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2352,(R (R Z6750 u82 82) u88 88),Z2352,Z2352⟩,⟨Z3488,Z7567,Z3488,Z3488⟩⟩,⟨⟨Z590,(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),Z590,Z590⟩,⟨(R (R Z1551 u86 86) u90 90),Z6100,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2706 49),(R Z7048 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3722⟩,⟨⟨(R u79 Z749 79),(R Z5169 u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1893 u38 38),Z6252,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u124 Z3100 124),(R Z7177 u82 82),(R u124 Z3100 124),(R u124 Z3100 124)⟩,(R Z4038 u120 120)⟩⟩,⟨⟨⟨Z152,(R Z4542 u120 120),Z152,Z152⟩,⟨(R Z1177 u88 88),(R (R (R Z5399 u22 22) u86 86) u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2156,(R Z6603 u104 104),Z2156,Z2156⟩,⟨(R u63 Z3272 63),(R Z7490 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z401 u104 104),Z4802,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u26 Z1395 26),Z5828,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u102 Z2382 102),(R Z6793 u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3575,Z7642,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z660 79),(R Z5007 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1644,Z6136,Z1644,Z1644⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7090 u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3761⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5200 u22 22) u84 84) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1959 102),(R Z6362 u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z3125 63),(R (R Z7210 u82 82) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R (R Z4128 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4226 u84 84) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z924,(R Z5291 u84 84),Z924,Z924⟩,⟨(R Z2025 u104 104),Z6455,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3208,(R (R Z7258 u82 82) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z232 65),Z4678,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1280,Z5460,Z1280,Z1280⟩,⟨Z2249,Z6656,Z2249,Z2249⟩,⟨Z3357,(R Z7523 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z472,(R Z4885 u106 106),Z472,Z472⟩,⟨Z1480,(R Z5964 u82 82),Z1480,Z1480⟩,⟨Z2477,(R Z6907 u82 82),Z2477,Z2477⟩,⟨Z3642,Z7726,Z3642,Z3642⟩⟩,⟨⟨Z710,(R Z5072 u84 84),Z710,Z710⟩,⟨(R Z1736 u36 36),(R (R Z6178 u82 82) u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2921 49),Z7122,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4292 u22 22) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z978,(R (R (R Z5320 u22 22) u86 86) u106 106),Z978,Z978⟩,⟨Z2109,Z6504,Z2109,Z2109⟩,⟨Z3229,(R (R Z7313 u88 88) u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4752 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1299 26),(R Z5656 u106 106),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2326,Z6721,Z2326,Z2326⟩,⟨Z3437,(R (R Z7548 u88 88) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4926 u76 76) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1510,(R Z6034 u82 82),Z1510,Z1510⟩,⟨(R u113 Z2537 113),(R Z6975 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3691,Z7845,Z3691,Z3691⟩⟩,⟨⟨(R u15 Z731 15),(R Z5120 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z6214 u82 82),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R Z2986 u60 60),(R Z7153 u104 104),(R Z2986 u60 60),(R Z2986 u60 60)⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4454,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1075,(R (R Z5367 u22 22) u86 86),Z1075,Z1075⟩,⟨Z2144,Z6556,Z2144,Z2144⟩,⟨(R u127 Z3255 127),(R Z7401 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z359,(R (R Z4784 u22 22) u86 86),Z359,Z359⟩,⟨Z1362,Z5742,Z1362,Z1362⟩,⟨Z2360,(R (R Z6757 u82 82) u104 104),Z2360,Z2360⟩,⟨Z3496,Z7587,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R (R Z4949 u22 22) u76 76) u86 86) u120 120),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6108,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2731 113),Z7058,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3733⟩,⟨⟨(R u79 Z753 79),(R (R Z5175 u106 106) u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1899 102),(R Z6294 u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u124 Z3107 124),(R Z7184 u82 82),(R u124 Z3107 124),(R u124 Z3107 124)⟩,(R (R (R Z4060 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4628,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1187,(R (R Z5404 u22 22) u86 86),Z1187,Z1187⟩,⟨Z2191,Z6611,Z2191,Z2191⟩,⟨(R u127 Z3293 127),(R Z7500 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4812,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1400,(R Z5838 u106 106),Z1400,Z1400⟩,⟨(R u102 Z2389 102),(R (R Z6799 u88 88) u104 104),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3595,Z7651,Z3595,Z3595⟩⟩,⟨⟨Z688,(R (R Z5029 u76 76) u106 106),Z688,Z688⟩,⟨Z1655,(R Z6144 u104 104),Z1655,Z1655⟩,⟨Z2806,Z7096,Z2806,Z2806⟩,Z3765⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5204 u22 22) u84 84) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1969 102),(R Z6388 u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z3140 63),(R Z7215 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4242 u84 84) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,(R (R (R Z5295 u84 84) u106 106) u120 120),Z941,Z941⟩,⟨Z2038,(R Z6467 u104 104),Z2038,Z2038⟩,⟨Z3215,(R (R Z7273 u82 82) u104 104),Z3215,Z3215⟩⟩,⟨⟨Z247,Z4694,Z247,Z247⟩,⟨(R Z1286 u90 90),Z5495,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2265 u60 60),Z6672,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3375,(R Z7527 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4890,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1491,Z5984,Z1491,Z1491⟩,⟨(R Z2502 u104 104),(R Z6925 u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3649,Z7754,Z3649,Z3649⟩⟩,⟨⟨Z715,(R (R Z5077 u22 22) u86 86),Z715,Z715⟩,⟨Z1783,(R Z6188 u82 82),Z1783,Z1783⟩,⟨(R u113 Z2946 113),Z7127,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4300 u22 22) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z987,(R (R Z5326 u22 22) u86 86),Z987,Z987⟩,⟨(R Z2130 u106 106),Z6514,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3237 63),(R Z7318 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4761 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1303 26),Z5727,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2342,(R Z6734 u88 88),Z2342,Z2342⟩,⟨Z3454,(R Z7555 u88 88),Z3454,Z3454⟩⟩,⟨⟨Z579,(R (R Z4933 u76 76) u84 84),Z579,Z579⟩,⟨(R u26 Z1519 26),Z6060,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2546 49),(R Z7037 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3703⟩,⟨⟨(R u15 Z741 15),Z5142,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1859 100),(R Z6226 u82 82),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u63 Z3037 63),Z7162,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4022 u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4488 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1142,(R (R Z5372 u22 22) u86 86),Z1142,Z1142⟩,⟨Z2148,Z6571,Z2148,Z2148⟩,⟨(R u127 Z3259 127),(R Z7410 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z369,(R (R (R Z4792 u22 22) u86 86) u106 106),Z369,Z369⟩,⟨Z1375,(R Z5747 u120 120),Z1375,Z1375⟩,⟨(R Z2369 u38 38),(R Z6765 u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3517,Z7607,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4984 u76 76) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6122,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2739 113),Z7071,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3741⟩,⟨⟨Z758,Z5183,Z758,Z758⟩,⟨(R u102 Z1907 102),(R Z6323 u104 104),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u124 (R u116 Z3111 116) 124),(R (R Z7202 u82 82) u88 88),(R u124 (R u116 Z3111 116) 124),(R u124 (R u116 Z3111 116) 124)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4640 u120 120),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1191,(R (R Z5411 u22 22) u86 86),Z1191,Z1191⟩,⟨Z2214,Z6628,Z2214,Z2214⟩,⟨(R u127 Z3300 127),(R Z7504 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4846 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1408 26),(R (R Z5844 u106 106) u120 120),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2401,(R Z6805 u88 88),Z2401,Z2401⟩,⟨Z3615,(R Z7671 u104 104),Z3615,Z3615⟩⟩,⟨⟨Z692,(R (R (R Z5039 u76 76) u106 106) u120 120),Z692,Z692⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6150,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2846 127),Z7102,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3814⟩,⟨⟨(R u79 Z794 79),(R Z5218 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6402,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z3154 127),(R Z7222 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4264 u22 22) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z966 u84 84) u115 115),(R Z5303 u84 84),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6480,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z3221,(R Z7282 u82 82),Z3221,Z3221⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4733 u76 76),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u26 Z1291 26),(R Z5507 u120 120),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6686,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨Z3395,(R Z7534 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4904 u76 76) u84 84),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1497,Z6008,Z1497,Z1497⟩,⟨(R u49 Z2509 49),(R Z6948 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3665,Z7762,Z3665,Z3665⟩⟩,⟨⟨Z719,(R (R Z5083 u22 22) u86 86),Z719,Z719⟩,⟨(R Z1789 u36 36),(R Z6196 u82 82),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2955 113),Z7133,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4312 u22 22) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1045 u22 22),(R (R (R Z5349 u22 22) u86 86) u120 120),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2135,(R Z6543 u104 104),Z2135,Z2135⟩,⟨(R u63 Z3247 63),Z7338,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4768 u22 22) u84 84) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1307 26),(R Z5732 u106 106),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2347,Z6738,Z2347,Z2347⟩,⟨Z3462,(R Z7560 u88 88),Z3462,Z3462⟩⟩,⟨⟨Z586,(R (R (R Z4939 u22 22) u76 76) u86 86),Z586,Z586⟩,⟨Z1542,Z6082,Z1542,Z1542⟩,⟨(R u49 Z2550 49),(R Z7042 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3710⟩,⟨⟨(R u79 Z745 79),Z5147,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1871,(R Z6232 u82 82),Z1871,Z1871⟩,⟨(R u127 Z3056 127),Z7169,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4510,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1168,(R (R Z5393 u22 22) u86 86),Z1168,Z1168⟩,⟨Z2152,Z6587,Z2152,Z2152⟩,⟨(R u127 Z3263 127),(R Z7446 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z379,(R (R (R Z4796 u22 22) u86 86) u120 120),Z379,Z379⟩,⟨Z1390,(R Z5819 u106 106),Z1390,Z1390⟩,⟨(R Z2374 u38 38),(R Z6772 u104 104),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3553,Z7623,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4995 u76 76) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1628,Z6130,Z1628,Z1628⟩,⟨Z2753,(R Z7085 u88 88),Z2753,Z2753⟩,Z3756⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5193 u22 22) u84 84) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1955 102),(R Z6350 u88 88),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u124 (R u116 Z3115 116) 124),(R (R Z7206 u82 82) u88 88),(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩,(R Z4106 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4654 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1201,Z5432,Z1201,Z1201⟩,⟨Z2236,(R Z6635 u104 104),Z2236,Z2236⟩,⟨Z3321,(R Z7510 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z446 65),Z4854,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1447,Z5853,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6822 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3619,Z7680,Z3619,Z3619⟩⟩,⟨⟨Z697,(R (R Z5051 u76 76) u120 120),Z697,Z697⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6156,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2863,(R Z7111 u104 104),Z2863,Z2863⟩,Z3826⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5260 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1978,Z6415,Z1978,Z1978⟩,⟨(R u127 Z3165 127),(R Z7233 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R (R Z4189 u22 22) u84 84) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24413 ok24413)
