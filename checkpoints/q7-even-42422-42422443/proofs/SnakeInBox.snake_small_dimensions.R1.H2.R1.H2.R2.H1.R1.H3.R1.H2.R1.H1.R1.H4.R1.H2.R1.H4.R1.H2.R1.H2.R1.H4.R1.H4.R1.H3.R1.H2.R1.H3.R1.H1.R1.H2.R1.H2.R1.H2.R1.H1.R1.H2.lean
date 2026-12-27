import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s34956 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 8560118005998136262698) (lf 57349)) (node (lf 352291) (lf 138546786959400) (lf 352291) (lf 352291)) (node (lf 12175328513094859710474) (lf 1080976074177642572) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 68726792478765) (lf 127558314983528) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11476770955) (lf 3457393) (lf 101162318168120) (lf 11476770955)) (node (lf 12886327440) (lf 109962840096812) (lf 12886327440) (lf 12886327440)) (node (lf 50033618214931) (lf 9298239990318203011150) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147495) (lf 909801898767892488) (lf 8121147495) (lf 8121147495))) (node (node (lf 720655664502898824) (lf 123154966347792) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524816023593) (lf 918844286823923758) (lf 66524816023593) (lf 66524816023593)) (node (lf 1117015867454570696) (lf 76973062479884) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139105067049149) (lf 7969903243938975268876) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1286173) (lf 7084360458003596869660) (lf 1286173) (lf 1286173)) (node (lf 864795044787683484) (lf 109963377279030) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 876647) (lf 1044957721042681906) (lf 876647) (lf 876647)) (node (lf 3326217) (lf 972888576092618772) (lf 3326217) (lf 3326217)))) (node (node (node (lf 873778601320824964) (lf 3293515) (lf 7305739413381651562546) (lf 873778601320824964)) (node (lf 126456052433063) (lf 918834384642424872) (lf 126456052433063) (lf 126456052433063)) (node (lf 51132727140427) (lf 123159665246294) (lf 51132727140427) (lf 51132727140427)) (node (lf 7449731119) (lf 801715503818244104) (lf 7449731119) (lf 7449731119))) (node (node (lf 42334217805837) (lf 3187075) (lf 8117477222917199183932) (lf 42334217805837)) (node (lf 102816619585683) (lf 123157516566572) (lf 102816619585683) (lf 102816619585683)) (node (lf 5704933397) (lf 1135043453861691476) (lf 5704933397) (lf 5704933397)) (node (lf 8121147449) (lf 990868890009632780) (lf 8121147449) (lf 8121147449))) (node (node (lf 46732801187861) (lf 9150449830861283524624) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558541550665754) (lf 9150404814656219037748) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8191345281055680184474) (lf 122609103093780) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 909407) (lf 828753594659684372) (lf 909407) (lf 909407))) (node (node (lf 121506840682637) (lf 900825489059872796) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806492703664705601592) (lf 1008911882130030650) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7986815079) (lf 103359462236220) (lf 7986815079) (lf 7986815079)) (node (lf 3391773) (lf 1044956066809085972) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617434119) (lf 3539287) (lf 909824988512075826) (lf 2617434119)) (node (lf 102816082649227) (lf 112163608428584) (lf 102816082649227) (lf 102816082649227)) (node (lf 100344827939109294114947084) (lf 9298086866831360507980) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577380161132323242088) (lf 6936741458422261956616) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1171471) (lf 1116991671687872547) (lf 1044943972449714246) (lf 1171471)) (node (lf 12416622771) (lf 13422460972) (lf 12416622771) (lf 12416622771)) (node (lf 103367511432038939215151126) (lf 1135043460572610680) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410315186392) (lf 765688907835981836) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12282159239) (lf 981863889644453904) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 1117002670831239220) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 105181121517887267174711324) (lf 860285396503117862) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 9445859000902036996286) (lf 1044928579017981972) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 188431) (lf 7896125283639350624284) (lf 188431) (lf 188431)) (node (lf 21743894532) (lf 9150566947541339553850) (lf 21743894532) (lf 21743894532)) (node (lf 66528037642343) (lf 122609103142986) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162411) (lf 6936804525309719674918) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1188972292462395396) (lf 3260771) (lf 8117414170323392626744) (lf 1188972292462395396)) (node (lf 11142328850567594819598) (lf 119852807913512) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131405532717199) (lf 963883575726997582) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315699) (lf 7969822176946659196936) (lf 16846315699) (lf 16846315699))) (node (node (lf 44531361898509) (lf 702640712344371216) (lf 1044953868054364248) (lf 44531361898509)) (node (lf 135801968320663) (lf 136347495596076) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 1044909887320743944) (lf 1777753) (lf 1777753)) (node (lf 16980598971) (lf 8117396131735627300876) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269787) (lf 918820090991149084) (lf 1269787) (lf 1269787)) (node (lf 68723839311917) (lf 9298122882434240004148) (lf 68723839311917) (lf 68723839311917)) (node (lf 1135030266232406172) (lf 1004403883382341674) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 17248952513) (lf 945857082320945172) (lf 17248952513) (lf 17248952513))) (node (node (lf 8191210140627507527822) (lf 9150566931048665137180) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466154191170060422) (lf 1008919579114192960) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117024664621465828) (lf 990907373118521426) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359031) (lf 909818391442309158) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 90119) (lf 3227973) (lf 846770193803214890) (lf 90119)) (node (lf 1867956) (lf 819754091852234792) (lf 1867956) (lf 1867956)) (node (lf 113813212455051) (lf 963883583377424462) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129722466349) (lf 6567671468958578475016) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11476885643) (lf 3178869) (lf 945857084065988664) (lf 11476885643)) (node (lf 131954281660560) (lf 819754091852234796) (lf 131954281660560) (lf 131954281660560)) (node (lf 133605361377491) (lf 1080981565829988436) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130803) (lf 8560280116893024223240) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422724115) (lf 900818891184701456) (lf 3422724115) (lf 3422724115)) (node (lf 136901614297269) (lf 927837186387722286) (lf 136901614297269) (lf 136901614297269)) (node (lf 104575551798932480008470554) (lf 105014769303572) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153060609606779068) (lf 945832893065330700) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 51129237020685) (lf 9297969746852769595420) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135011022429913244) (lf 9150503894947532996662) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1594336947366314018) (lf 122607492759602) (lf 1594336947366314018) (lf 1594336947366314018)) (node (lf 3326221) (lf 115454224498708) (lf 3326221) (lf 3326221)))) (node (node (node (lf 73733) (lf 3539279) (lf 8560118010396182773810) (lf 73733)) (node (lf 31338833174537) (lf 1135007169977434152) (lf 31338833174537) (lf 31338833174537)) (node (lf 5167996941) (lf 1080983770759037018) (lf 5167996941) (lf 5167996941)) (node (lf 16175194287) (lf 74772159561736) (lf 16175194287) (lf 16175194287))) (node (node (lf 112709673787531) (lf 3506557) (lf 1044938474622943292) (lf 112709673787531)) (node (lf 1089971177462849682) (lf 918836583665713196) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 5973385237) (lf 1080987070233444438) (lf 5973385237) (lf 5973385237)) (node (lf 8121032793) (lf 6567788564747913576460) (lf 8121032793) (lf 8121032793))) (node (node (lf 83418980840616371454885892) (lf 123158725263376) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138001394393267) (lf 9297996781644673400884) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810525) (lf 122609640030228) (lf 1810525) (lf 1810525)) (node (lf 2105583) (lf 972868784883023892) (lf 2105583) (lf 2105583))) (node (node (lf 990879889489084556) (lf 9150449837458353291292) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953559225) (lf 109963645714490) (lf 12953559225) (lf 12953559225)) (node (lf 7986798663) (lf 1044938474622804028) (lf 7986798663) (lf 7986798663)) (node (lf 3359007) (lf 6789167522324991524902) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 1044932977064804402) (lf 11208302727)) (node (lf 128655344124075) (lf 119860189937704) (lf 128655344124075) (lf 128655344124075)) (node (lf 120960038027404) (lf 1080976068271833164) (lf 120960038027404) (lf 120960038027404)) (node (lf 13577380161132188991568) (lf 8117333079141820743688) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 9731956875) (lf 123158993141795) (lf 972888577434910794) (lf 9731956875)) (node (lf 1499191) (lf 131954818023468) (lf 1499191) (lf 1499191)) (node (lf 135804250415315) (lf 122608834625599) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302006923448) (lf 6936777489418304241676) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14563860617) (lf 1134986279256752144) (lf 14563860617) (lf 14563860617)) (node (lf 35738222026781) (lf 9150503893848021368884) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053766861) (lf 860290894061338662) (lf 139103053766861) (lf 139103053766861)) (node (lf 8658067521) (lf 891810587452260372) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319055) (lf 9298077833243826683932) (lf 1319055) (lf 1319055)) (node (lf 1468229559387799623) (lf 918844288031883328) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1621361844068098150) (lf 1044957722653294666) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3457325) (lf 8560118003799113007142) (lf 3457325) (lf 3457325)))) (node (node (node (lf 110510650499207) (lf 3211625) (lf 891813886658396216) (lf 110510650499207)) (node (lf 11745419407) (lf 138546787287080) (lf 11745419407) (lf 11745419407)) (node (lf 1071978770998018190) (lf 1117005965339295822) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121114709) (lf 7305757404690416893960) (lf 8121114709) (lf 8121114709))) (node (node (lf 44532435656713) (lf 810727101253877776) (lf 44532435656713) (lf 44532435656713)) (node (lf 9076653869361651826838) (lf 123159932780588) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549304248486510676) (lf 76972189450252) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16846250171) (lf 7453331359479384997900) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107144219) (lf 1134992876326158364) (lf 6107144219) (lf 6107144219)) (node (lf 68723570810909) (lf 1080987067951743028) (lf 68723570810909) (lf 68723570810909)) (node (lf 778319) (lf 1004421475568648234) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 101162317971476) (lf 3187075) (lf 3187075))) (node (node (lf 4362346513) (lf 9298275991627431346204) (lf 4362346513) (lf 4362346513)) (node (lf 128106595147913) (lf 981890277923520576) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117024664621449416) (lf 115455969452114) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3277113) (lf 8560280133385698639910) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 846770195682263082) (lf 1106053)) (node (lf 1368103) (lf 98961684070440) (lf 1368103) (lf 1368103)) (node (lf 120410416439435) (lf 1135020369217814606) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788191944845393964) (lf 7453115184498247565320) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1155085) (lf 3252619) (lf 8560280143281303289912) (lf 1155085)) (node (lf 92487031319406406334308386) (lf 98961684070444) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1089990970752647314) (lf 1080983764853276756) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880279) (lf 801717702841499660) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422773267) (lf 9297969740255699828752) (lf 3422773267) (lf 3422773267)) (node (lf 12953526453) (lf 123156979941422) (lf 12953526453) (lf 12953526453)) (node (lf 138003542139091) (lf 122607894986772) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056891) (lf 76973062357004) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663781805736280084) (lf 9150404801462079504412) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516151) (lf 1135007169977679926) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 1004418177973239864) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 7248412692) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9463472261) (lf 3162451) (lf 846774591849726002) (lf 9463472261)) (node (lf 1333096278779019272) (lf 123157785034792) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 7315529805) (lf 136354475868280) (lf 7315529805) (lf 7315529805)) (node (lf 16040911023) (lf 74774038609928) (lf 16040911023) (lf 16040911023))) (node (node (lf 112710479126669) (lf 3408255) (lf 8117540273311982485564) (lf 112710479126669)) (node (lf 3825639475) (lf 109964048203820) (lf 3825639475) (lf 3825639475)) (node (lf 696341) (lf 9298239994716249522262) (lf 696341) (lf 696341)) (node (lf 113643749955258445145505848) (lf 7453232280287582666764) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5838921751) (lf 918813494458548240) (lf 5838921751) (lf 5838921751)) (node (lf 102816351084699) (lf 1008911881727377460) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605901) (lf 127550328922132) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056431) (lf 801734195516096532) (lf 2056431) (lf 2056431))) (node (node (lf 990895282853224588) (lf 109961632448540) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17248559289) (lf 1117002671233892410) (lf 17248559289) (lf 17248559289)) (node (lf 15638257863) (lf 1004418178912763974) (lf 15638257863) (lf 15638257863)) (node (lf 3522847) (lf 765703201487142950) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3539291) (lf 972875383295377458) (lf 11208417415)) (node (lf 59927477723179) (lf 138551887888424) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535523139655) (lf 1008923977966075980) (lf 44535523139655) (lf 44535523139655)) (node (lf 1990771) (lf 6936777487219280986120) (lf 1990771) (lf 1990771))) (node (node (lf 11745222795) (lf 123159128334414) (lf 115455969345616) (lf 11745222795)) (node (lf 93696104730989123407757334) (lf 112155823800364) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164807) (lf 122604673466376) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615723) (lf 7748434228663000907788) (lf 8389615723) (lf 8389615723))) (node (node (lf 14564139169) (lf 1008926172962832400) (lf 14564139169) (lf 14564139169)) (node (lf 68723570860085) (lf 9150512901047276126260) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890863261) (lf 1004418176765280294) (lf 123709890863261) (lf 123709890863261)) (node (lf 17249050873) (lf 972875381952888852) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269903) (lf 963856087936303132) (lf 1269903) (lf 1269903)) (node (lf 118211393167559) (lf 1080973874617516096) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803303) (lf 122609640030288) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457327) (lf 846767994779959334) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13490069641) (lf 3195245) (lf 909828285167910968) (lf 13490069641)) (node (lf 131403384971431) (lf 123159932780584) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843434513) (lf 9298122896727891165262) (lf 62127843434513) (lf 62127843434513)) (node (lf 8120868917) (lf 7969840191345168711688) (lf 8120868917) (lf 8120868917))) (node (node (lf 10035389081661512728584) (lf 918813493921382416) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 31339772813353) (lf 138553498501164) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101272279) (lf 801717703714160652) (lf 15101272279) (lf 15101272279)) (node (lf 8389615725) (lf 8117414146134136815628) (lf 8389615725) (lf 8389615725))) (node (node (lf 12550643867) (lf 109961632120860) (lf 12550643867) (lf 12550643867)) (node (lf 139101174472891) (lf 9298276004821570879540) (lf 139101174472891) (lf 139101174472891)) (node (lf 1827023) (lf 846774590708875314) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 945859281344233492) (lf 3285391) (lf 3285391))) (node (node (lf 15100813469) (lf 105557411594280) (lf 15100813469) (lf 15100813469)) (node (lf 127556839325832) (lf 1135012667535818816) (lf 127556839325832) (lf 127556839325832)) (node (lf 7181262891) (lf 1044957723592818776) (lf 7181262891) (lf 7181262891)) (node (lf 3473723) (lf 801734197529428010) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 8560199070791429079082) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 1116991671687872552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8634058123378647646346) (lf 131954818023508) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584211047) (lf 8559919828922833928200) (lf 7584211047) (lf 7584211047))) (node (node (lf 15944059559941) (lf 3449251) (lf 891816085681651772) (lf 15944059559941)) (node (lf 100617462112403) (lf 864791188308672556) (lf 100617462112403) (lf 100617462112403)) (node (lf 6241820755) (lf 136354475212884) (lf 6241820755) (lf 6241820755)) (node (lf 16577650871) (lf 909804095509004300) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 9150404794865009737744) (lf 12013756563) (lf 12013756563)) (node (lf 1116998273120780468) (lf 1008923975952810030) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 138003407855819) (lf 122608163454996) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007727) (lf 990868891083964428) (lf 1007727) (lf 1007727))) (node (node (lf 103914386186381) (lf 837755298235498524) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564855) (lf 1117015865104990262) (lf 1564855) (lf 1564855)) (node (lf 1089999768121016514) (lf 1044957721445335096) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3293461) (lf 115455969345556) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1006706695) (lf 3342675) (lf 8560136024794692288562) (lf 1006706695)) (node (lf 32438747504683) (lf 105558753935400) (lf 32438747504683) (lf 32438747504683)) (node (lf 7315628109) (lf 1135043458961997944) (lf 7315628109) (lf 7315628109)) (node (lf 62129856946257) (lf 747672310303211528) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 918813498284261508) (lf 109960826740752) (lf 990895279363031100) (lf 918813498284261508)) (node (lf 3825639445) (lf 1116998268757737516) (lf 3825639445) (lf 3825639445)) (node (lf 65426915254343) (lf 1135030266030424154) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303956185305) (lf 6567806579146423091212) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1499287) (lf 9298077826646756917264) (lf 1499287) (lf 1499287)) (node (lf 7010609527555859234970) (lf 109963243061300) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51132995575837) (lf 7248535572) (lf 51132995575837) (lf 51132995575837)) (node (lf 2023647) (lf 909820588183601172) (lf 2023647) (lf 2023647))) (node (node (lf 778273) (lf 1117002669220626460) (lf 778273) (lf 778273)) (node (lf 1663171) (lf 981886979388637242) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 1044957722384859206) (lf 16577781959) (lf 16577781959)) (node (lf 3375401) (lf 6789203551122010554406) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1122313) (lf 3514795) (lf 7305757431078695960632) (lf 1122313)) (node (lf 11068532865973856059404) (lf 1135019264605519912) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100949364644900102929432590) (lf 1080987069562355788) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7718199347) (lf 7305739390291907379208) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892968591) (lf 136347495596067) (lf 127550597431376) (lf 13892968591)) (node (lf 101717107859607) (lf 1135019264605519916) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 1004411577682149384) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255135803) (lf 7305739392490930634764) (lf 8255135803) (lf 8255135803))) (node (node (lf 118759605141654) (lf 85764860084252) (lf 118759605141654) (lf 118759605141654)) (node (lf 35738221977645) (lf 1116991671688134708) (lf 35738221977645) (lf 35738221977645)) (node (lf 1008927827197264028) (lf 1044940128051331110) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 17249018097) (lf 846777889042399252) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564823) (lf 1116978477548601372) (lf 1564823) (lf 1564823)) (node (lf 127008023109831) (lf 1008918479602548800) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789388489) (lf 127558314950736) (lf 132506789388489) (lf 132506789388489)) (node (lf 3277107) (lf 846767996659007526) (lf 3277107) (lf 3277107)))) (node (node (node (lf 5033271307) (lf 3342701) (lf 945857082321141816) (lf 5033271307)) (node (lf 12953444497) (lf 138553498501160) (lf 12953444497) (lf 12953444497)) (node (lf 1513271052884082704) (lf 1080987069696573518) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 1675405039730589748) (lf 8560181037701221892104) (lf 1675405039730589748) (lf 1675405039730589748))) (node (node (lf 88520417976457) (lf 1134986279256391696) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524279136297) (lf 9150395804158429397038) (lf 66524279136297) (lf 66524279136297)) (node (lf 136904298930377) (lf 76972189941772) (lf 136904298930377) (lf 136904298930377)) (node (lf 8389500989) (lf 891789697402585100) (lf 8389500989) (lf 8389500989))) (node (node (lf 12550627467) (lf 1080949679992438812) (lf 12550627467) (lf 12550627467)) (node (lf 106115557138589) (lf 1008911881861595190) (lf 106115557138589) (lf 106115557138589)) (node (lf 1013431976714764448) (lf 97862910869554) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178761) (lf 103361341259796) (lf 3178761) (lf 3178761))) (node (node (lf 12953329809) (lf 117653515894824) (lf 12953329809) (lf 12953329809)) (node (lf 50033081294923) (lf 1135030264285593664) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250155) (lf 1044957723861254236) (lf 16846250155) (lf 16846250155)) (node (lf 3408193) (lf 7305739408983605051434) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 828755797172748330) (lf 90117)) (node (lf 417827) (lf 95663149137960) (lf 417827) (lf 417827)) (node (lf 12175328519691929477130) (lf 1117004871196672076) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 59930564993069) (lf 630578715964833800) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 13624254603) (lf 3482023) (lf 7969939296925250109496) (lf 13624254603)) (node (lf 16107700398) (lf 95663149137964) (lf 16107700398) (lf 16107700398)) (node (lf 12470512453668972429395) (lf 9298276019115222040654) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 8121147479) (lf 945830694042075144) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 1116971880478507024) (lf 1204243) (lf 1204243)) (node (lf 11511056563710617616424) (lf 109962840408110) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1794139) (lf 122604942622732) (lf 1794139) (lf 1794139)) (node (lf 141304224522429) (lf 8117477196528920117260) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15944730714125) (lf 810733700471226396) (lf 15944730714125) (lf 15944730714125)) (node (lf 1135012671898730676) (lf 1117002670965456950) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 942183) (lf 97863783145522) (lf 942183) (lf 942183)) (node (lf 3178765) (lf 990902974870536212) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3490125) (lf 828760193340211250) (lf 1089541)) (node (lf 126455515504774) (lf 100061195714600) (lf 126455515504774) (lf 126455515504774)) (node (lf 59928820162635) (lf 1117010368754810966) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175194347) (lf 828737101985120264) (lf 16175194347) (lf 16175194347))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 8560199080687033729084) (lf 81000834017446539126980612)) (node (lf 133603213631667) (lf 1116992771199516716) (lf 133603213631667) (lf 133603213631667)) (node (lf 6241853525) (lf 1008926177660452950) (lf 6241853525) (lf 6241853525)) (node (lf 8658034793) (lf 1044912086343385100) (lf 8658034793) (lf 8658034793))) (node (node (lf 10182981046450943836164) (lf 918844284810657808) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 94905178124558541550600218) (lf 7084387492795500675124) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675162) (lf 6375997460) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138689183988937637950) (lf 846767993437601812) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121508719763613) (lf 7527136358968959959068) (lf 121508719763613) (lf 121508719763613)) (node (lf 96718788228421268288241696) (lf 9150449853951027707962) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274567) (lf 103360469008444) (lf 7047274567) (lf 7047274567)) (node (lf 3473693) (lf 120953527566356) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4765048839) (lf 3211609) (lf 945853783786258482) (lf 4765048839)) (node (lf 129205167055019) (lf 113263120072744) (lf 129205167055019) (lf 129205167055019)) (node (lf 121509793849485) (lf 963882476215369804) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577312605488510992464) (lf 7305676339897124077576) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3154255887) (lf 1116999922052169780) (lf 972888576092667978) (lf 3154255887)) (node (lf 12685058227) (lf 117661166649388) (lf 12685058227) (lf 12685058227)) (node (lf 103367511432038939215052822) (lf 105012488036360) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058410315186360) (lf 8560054939110678544396) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14429642887) (lf 123154966675472) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 1135017069340753972) (lf 1548349) (lf 1548349)) (node (lf 123709890977997) (lf 1004400584578973734) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105473) (lf 93465736462356) (lf 2105473) (lf 2105473))) (node (node (lf 86441664369572614215221262) (lf 1008918477186629660) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 21743960068) (lf 1117015865373425722) (lf 21743960068) (lf 21743960068)) (node (lf 62129454243881) (lf 1004421477716131914) (lf 62129454243881) (lf 62129454243881)) (node (lf 3244331) (lf 7305739406784581795878) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1188972292932182022) (lf 3309923) (lf 8560136028093227171896) (lf 1188972292932182022)) (node (lf 11745452199) (lf 15033073704) (lf 11745452199) (lf 11745452199)) (node (lf 1071978770998051014) (lf 981897974504915022) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16309182643) (lf 8117396129536604045320) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361898505) (lf 1008892088101863440) (lf 1044956067077619804) (lf 44531361898505)) (node (lf 7010591510958326464662) (lf 138546787287084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882133) (lf 1044957718224109576) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846315739) (lf 8560117989505461846028) (lf 16846315739) (lf 16846315739))) (node (node (lf 1946378259) (lf 85767544438812) (lf 1946378259) (lf 1946378259)) (node (lf 68723839311901) (lf 1008926175378751540) (lf 68723839311901) (lf 68723839311901)) (node (lf 1826911) (lf 1004406082405629994) (lf 1826911) (lf 1826911)) (node (lf 17248821441) (lf 972878680487821332) (lf 17248821441) (lf 17248821441))) (node (node (lf 1318945) (lf 1080987066341130268) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 9150512907644345892928) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1080992019110461640) (lf 1004423677276291154) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3424567) (lf 945847186716491814) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155655) (lf 3260741) (lf 7969840210036866383914) (lf 155655)) (node (lf 1867908) (lf 864790088797028392) (lf 1867908) (lf 1867908)) (node (lf 129207314784459) (lf 123159128375374) (lf 129207314784459) (lf 129207314784459)) (node (lf 68726792233005) (lf 6789032397843495747592) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624369291) (lf 3228021) (lf 8117540271112959230008) (lf 13624369291)) (node (lf 16107700368) (lf 837768490630152236) (lf 16107700368) (lf 16107700368)) (node (lf 1089990970954113218) (lf 1117010363385823316) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130791) (lf 1044909887589253128) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 810727103401459728) (lf 5570207763) (lf 5570207763)) (node (lf 12953526455) (lf 1008919577906233390) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608357357961242) (lf 93464864047124) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606779068) (lf 972854491232206860) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 51131384569877) (lf 7084369465202851627036) (lf 51131384569877) (lf 51131384569877)) (node (lf 1135012671898681500) (lf 981884780365381686) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1892581) (lf 1004406083345154104) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 118753162035220) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409392645) (lf 3178833) (lf 828760195219259442) (lf 1409392645)) (node (lf 57728185999399) (lf 109963645501480) (lf 57728185999399) (lf 57728185999399)) (node (lf 59929625469003) (lf 1117012567778066522) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943823) (lf 945830694041583624) (lf 16040943823) (lf 16040943823))) (node (node (lf 112710479093899) (lf 3539325) (lf 103361341423676) (lf 112710479093899)) (node (lf 1089973376486105234) (lf 102260219002924) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 761941) (lf 1117015867252473942) (lf 761941) (lf 761941)) (node (lf 8121032761) (lf 6789149493632830849036) (lf 8121032761) (lf 8121032761))) (node (node (lf 10182981059645553156100) (lf 1080973871396290576) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 103916399583387) (lf 900825490670485556) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398294605) (lf 118753631862804) (lf 51133398294605) (lf 51133398294605)) (node (lf 2105567) (lf 990883183660941332) (lf 2105567) (lf 2105567))) (node (node (lf 990895282853224602) (lf 9298023790048298139676) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12953559201) (lf 963880283903017018) (lf 12953559201) (lf 12953559201)) (node (lf 6912794663) (lf 1044957721713770556) (lf 6912794663) (lf 6912794663)) (node (lf 3408159) (lf 6936741474914936373286) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355786375) (lf 3440987) (lf 97863783284786) (lf 13355786375)) (node (lf 128654538793098) (lf 15034023976) (lf 128654538793098) (lf 128654538793098)) (node (lf 120960038027404) (lf 1117004865827668044) (lf 120960038027404) (lf 120960038027404)) (node (lf 16175194345) (lf 8560054936911655288840) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956871) (lf 1080976068271767587) (lf 990902975944425546) (lf 9731956871)) (node (lf 31339772796967) (lf 136352864600108) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748119) (lf 115461539487826) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153058409375531192) (lf 7305712370893166362636) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14564139159) (lf 1008923973939544080) (lf 14564139159) (lf 14564139159)) (node (lf 68723839311931) (lf 9298077846437966217268) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733389981) (lf 1004406082137194534) (lf 121510733389981) (lf 121510733389981)) (node (lf 8658034801) (lf 909824986230177812) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564833) (lf 927827290783072284) (lf 1564833) (lf 1564833)) (node (lf 1468220762757849094) (lf 927851487286640704) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1621357445551800360) (lf 111057922941002) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3506477) (lf 828753598149492774) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13490004103) (lf 3309929) (lf 7969885253729721565240) (lf 13490004103)) (node (lf 16040452263) (lf 123159664312360) (lf 16040452263) (lf 16040452263)) (node (lf 8781650092016033906830) (lf 1135020364117213262) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389550133) (lf 7453331357280361742344) (lf 8389550133) (lf 8389550133))) (node (node (lf 10035172900632860393480) (lf 819734300642836496) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653868811560468630) (lf 1117012562409111596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 189124053770324) (lf 122604941901836) (lf 189124053770324) (lf 189124053770324)) (node (lf 16846119099) (lf 846753701128798220) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107389979) (lf 810733698323677212) (lf 6107389979) (lf 6107389979)) (node (lf 68723570745373) (lf 1117015864970772532) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843423) (lf 1004423674591936554) (lf 1843423) (lf 1843423)) (node (lf 3219847) (lf 891816085010481172) (lf 3219847) (lf 3219847))) (node (node (lf 1319069) (lf 98959536521256) (lf 1319069) (lf 1319069)) (node (lf 128107668906121) (lf 123158187900992) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925227) (lf 122609640243282) (lf 1925227) (lf 1925227)) (node (lf 3359035) (lf 1044926380263669798) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 891806190077001770) (lf 1138821)) (node (lf 30239724216359) (lf 981883680853491752) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478226456770) (lf 117661166649428) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13429788193594314162220) (lf 630578719991365640) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 15944059559947) (lf 3375481) (lf 990893080339775544) (lf 15944059559947)) (node (lf 92487031301390908245950482) (lf 123157382332460) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929206034056095482002) (lf 1117012562409111636) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 828739301008375820) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570453523) (lf 7084369458605781860368) (lf 5570453523) (lf 5570453523)) (node (lf 136902151184565) (lf 1080959575597416494) (lf 136902151184565) (lf 136902151184565)) (node (lf 121510733439131) (lf 103358321360916) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056879) (lf 8560262104693537964044) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736280076) (lf 7084387479601361141788) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516143) (lf 1008923976489680950) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 972882535221231672) (lf 1925351) (lf 1925351)) (node (lf 3522833) (lf 972892974139195412) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1122437) (lf 3227987) (lf 7748479285549995622450) (lf 1122437)) (node (lf 1333122668064743462) (lf 1135009369000722472) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 5436448781) (lf 138553499123836) (lf 5436448781) (lf 5436448781)) (node (lf 16040714415) (lf 6272640657369000624136) (lf 16040714415) (lf 16040714415))) (node (node (lf 112710479093893) (lf 3441023) (lf 8560262131081817030716) (lf 112710479093893)) (node (lf 33538661834773) (lf 918839882200645676) (lf 33538661834773) (lf 33538661834773)) (node (lf 1761367) (lf 9298276023513268551766) (lf 1761367) (lf 1761367)) (node (lf 136905775456473) (lf 747674509326467084) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10256777044238822162438) (lf 1008918476381323280) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 138001260109995) (lf 9150449850652492824628) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398229021) (lf 127558314950676) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056415) (lf 828755793682972692) (lf 2056415) (lf 2056415))) (node (node (lf 270363) (lf 981894680399265820) (lf 270363) (lf 270363)) (node (lf 17248559265) (lf 1135017069743407162) (lf 17248559265) (lf 17248559265)) (node (lf 15638257831) (lf 1004421477447696454) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 8117333095634495160358) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3244381) (lf 8560280139982768406578) (lf 13355901063)) (node (lf 59926403964941) (lf 112155823800360) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028331806795) (lf 9150548943038434689100) (lf 61028331806795) (lf 61028331806795)) (node (lf 1007731) (lf 801715505831755784) (lf 1007731) (lf 1007731))) (node (node (lf 13892706443) (lf 1080977167783411747) (lf 1044953867785797712) (lf 13892706443)) (node (lf 101717107957927) (lf 123158993141804) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 1004393985495842824) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 8560090967907697573900) (lf 8389615707) (lf 8389615707))) (node (node (lf 14564139145) (lf 1080987065535823888) (lf 14564139145) (lf 14564139145)) (node (lf 33539064438813) (lf 9298086853637220974644) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218653) (lf 972868785353195558) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050865) (lf 990889780730806292) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564827) (lf 981870486714220572) (lf 1564827) (lf 1564827)) (node (lf 127007486189767) (lf 1117002671636545600) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789404873) (lf 118753631862864) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522863) (lf 7969840207837843128358) (lf 3522863) (lf 3522863)))) (node (node (node (lf 900799099506311300) (lf 3244397) (lf 7969903268128231079992) (lf 900799099506311300)) (node (lf 131403384971407) (lf 1117012562409111592) (lf 131403384971407) (lf 131403384971407)) (node (lf 62127843418129) (lf 1008926177123582030) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389304373) (lf 8117414143935113560072) (lf 8389304373) (lf 8389304373))) (node (node (lf 10035389081661512712200) (lf 79170474672144) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 66524279136309) (lf 1135039055815114796) (lf 66524279136309) (lf 66524279136309)) (node (lf 136903762043081) (lf 1004403881369075724) (lf 136903762043081) (lf 136903762043081)) (node (lf 8389615677) (lf 8560136003903971360780) (lf 8389615677) (lf 8389615677))) (node (node (lf 14698127515) (lf 918820090991181852) (lf 14698127515) (lf 14698127515)) (node (lf 103916399665309) (lf 900825490804703286) (lf 103916399665309) (lf 103916399665309)) (node (lf 141302345474265) (lf 846774592856358962) (lf 141302345474265) (lf 141302345474265)) (node (lf 3293443) (lf 972880879511109652) (lf 3293443) (lf 3293443))) (node (node (lf 1319057) (lf 13422133288) (lf 1319057) (lf 1319057)) (node (lf 1044953874296258696) (lf 1008926176184057920) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040943819) (lf 118754504335448) (lf 16040943819) (lf 16040943819)) (node (lf 3506491) (lf 8560090984400371990570) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 1044928579018293290) (lf 1204359)) (node (lf 100617059360903) (lf 1135006070465789992) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 136352864600148) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 630578721870413832) (lf 7584211023) (lf 7584211023))) (node (node (lf 24740957921293) (lf 3473785) (lf 8117459208518689669180) (lf 24740957921293)) (node (lf 133602945179827) (lf 109963377033260) (lf 133602945179827) (lf 133602945179827)) (node (lf 51132995624981) (lf 138553498501204) (lf 51132995624981) (lf 51132995624981)) (node (lf 9150697582724241866934) (lf 76971182817292) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161240211) (lf 900825488254566416) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 1008926174976098350) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 108858027065364) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007711) (lf 1044912086612508684) (lf 1007711) (lf 1007711))) (node (node (lf 121506572230797) (lf 1008908581581832220) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564847) (lf 900825491073138746) (lf 1564847) (lf 1564847)) (node (lf 1908965) (lf 122607895412792) (lf 1908965) (lf 1908965)) (node (lf 3326229) (lf 990910671452045332) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1543577607) (lf 3408215) (lf 846774593728774194) (lf 1543577607)) (node (lf 90068884478223274941366282) (lf 123158187737128) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6241755149) (lf 927853679062138956) (lf 6241755149) (lf 6241755149)) (node (lf 62129856913489) (lf 8117315064743311228936) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 918820095555379338) (lf 13422133283) (lf 1044938474891575356) (lf 918820095555379338)) (node (lf 4094074901) (lf 1135012667535654956) (lf 4094074901) (lf 4094074901)) (node (lf 65426781003847) (lf 9298276025712291807322) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956185273) (lf 6789167508031340363788) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1761431) (lf 927820693713305616) (lf 1761431) (lf 1761431)) (node (lf 9224227824150620029098) (lf 963880283500363828) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718556701) (lf 14966161428) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023615) (lf 93463857414164) (lf 2023615) (lf 2023615))) (node (node (lf 221207) (lf 1135017067730141212) (lf 221207) (lf 221207)) (node (lf 1728707) (lf 123157785247802) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 108858899685446) (lf 16577781927) (lf 16577781927)) (node (lf 3424553) (lf 6936777503711955402790) (lf 3424553) (lf 3424553)))) (node (node (node (lf 22541129293829) (lf 3162467) (lf 7453331383668640809016) (lf 22541129293829)) (node (lf 1351139265865949196) (lf 123159127375912) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 100949364644899552838074382) (lf 1117015866581385292) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577880275) (lf 7453313342881852227592) (lf 16577880275) (lf 16577880275))) (node (node (lf 7600842263877932630150) (lf 702640709391581200) (lf 972892975481421906) (lf 7600842263877932630150)) (node (lf 135802102669479) (lf 123159127375916) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 74773166686216) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599027) (lf 7453313345080875483148) (lf 16980599027) (lf 16980599027))) (node (node (lf 118759605059720) (lf 819740897712603164) (lf 118759605059720) (lf 118759605059720)) (node (lf 35738221977629) (lf 1135006070466052148) (lf 35738221977629) (lf 35738221977629)) (node (lf 1135030266232520860) (lf 1044957720237375526) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249018081) (lf 891813885987192852) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826967) (lf 1134992876326518812) (lf 1826967) (lf 1826967)) (node (lf 8486466157489772093634) (lf 9150503900445091135552) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835899593) (lf 7248535632) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309875) (lf 891803991053746214) (lf 3309875) (lf 3309875)))) (node (node (node (lf 5033517067) (lf 3285391) (lf 972878680488017976) (lf 5033517067)) (node (lf 16174817455) (lf 1117024657037197352) (lf 16174817455) (lf 16174817455)) (node (lf 1728595) (lf 1117015866715603022) (lf 1728595) (lf 1728595)) (node (lf 1675407238753845300) (lf 891787500258377736) (lf 1675407238753845300) (lf 1675407238753845300))) (node (node (lf 9731940489) (lf 109960826814480) (lf 9731940489) (lf 9731940489)) (node (lf 35737953542185) (lf 900825490267832366) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101272265) (lf 1004421473555382284) (lf 15101272265) (lf 15101272265)) (node (lf 8389369917) (lf 8560181039900245147660) (lf 8389369917) (lf 8389369917))) (node (node (lf 14698111115) (lf 1134992876326191132) (lf 14698111115) (lf 14698111115)) (node (lf 139101174472885) (lf 9150449851752004452406) (lf 139101174472885) (lf 139101174472885)) (node (lf 9445746397716005191840) (lf 122607492530226) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3211529) (lf 1044943972181000212) (lf 3211529) (lf 3211529))) (node (node (lf 15100813457) (lf 119852807585832) (lf 15100813457) (lf 15100813457)) (node (lf 50033081278475) (lf 927853686846767180) (lf 50033081278475) (lf 50033081278475)) (node (lf 15772246187) (lf 120953527591004) (lf 15772246187) (lf 15772246187)) (node (lf 3440961) (lf 7453313361573549899818) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 7305757423382114566186) (lf 155653)) (node (lf 15369412741) (lf 1116988373152940072) (lf 15369412741) (lf 15369412741)) (node (lf 120410416455883) (lf 1135019269706186828) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930637) (lf 6124949611188743929864) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476787339) (lf 3506545) (lf 8117513249515194957880) (lf 11476787339)) (node (lf 16107552912) (lf 123156979630124) (lf 16107552912) (lf 16107552912)) (node (lf 12470512451469814947858) (lf 981902372551442516) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 8121147447) (lf 1044909887320621064) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 783705505637187600) (lf 1543675923) (lf 1543675923)) (node (lf 106115288719541) (lf 123158725509166) (lf 106115288719541) (lf 106115288719541)) (node (lf 51133398278219) (lf 105014500835348) (lf 51133398278219) (lf 51133398278219)) (node (lf 140754468946140) (lf 8560199054298754662412) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 18143888187405) (lf 1008905283046899740) (lf 18143888187405) (lf 18143888187405)) (node (lf 9298023808194401697948) (lf 918834385179476022) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 942187) (lf 105015306715186) (lf 942187) (lf 942187)) (node (lf 3244301) (lf 1044946171204288532) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3359055) (lf 7748461271151486107698) (lf 872488965)) (node (lf 126456052375686) (lf 123157516566568) (lf 126456052375686) (lf 126456052375686)) (node (lf 6241755211) (lf 1135024767264325718) (lf 6241755211) (lf 6241755211)) (node (lf 16175194343) (lf 846751500763037704) (lf 16175194343) (lf 16175194343))) (node (node (lf 81000834017453136196747268) (lf 3391869) (lf 909830486070214716) (lf 81000834017453136196747268)) (node (lf 837769598330101906) (lf 864793387331960876) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 729173) (lf 9150566962934502342742) (lf 729173) (lf 729173)) (node (lf 8658034777) (lf 76973061865484) (lf 8658034777) (lf 8658034777))) (node (node (lf 10182981059645553156114) (lf 109960827142160) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 103916399648939) (lf 1008908583192444980) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029609626) (lf 14965932052) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 91264834125844) (lf 2105595) (lf 2105595))) (node (node (lf 121508719730829) (lf 864776895999770652) (lf 121508719730829) (lf 121508719730829)) (node (lf 11806492703664705601568) (lf 9298023806540972556346) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274535) (lf 1004418178241675324) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 127550597431316) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597689991) (lf 3277145) (lf 972875381953134642) (lf 9597689991)) (node (lf 129204361715851) (lf 13422460968) (lf 129204361715851) (lf 129204361715851)) (node (lf 14765629642) (lf 981896874993287244) (lf 14765629642) (lf 14765629642)) (node (lf 13577380161132323242064) (lf 7453250292487068925960) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5301739535) (lf 1135006070465789987) (lf 1044946171204337738) (lf 5301739535)) (node (lf 12685090997) (lf 119860189937708) (lf 12685090997) (lf 12685090997)) (node (lf 103367511432038389123694614) (lf 14965792788) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153058410315055288) (lf 765688909715030028) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14429905047) (lf 1080943082922999824) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026805) (lf 918833285667848244) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218715) (lf 860288695038050342) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067577) (lf 828760191729549332) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319067) (lf 8855355975473992138780) (lf 1319067) (lf 1319067)) (node (lf 178126521466884) (lf 1135030263882940474) (lf 178126521466884) (lf 178126521466884)) (node (lf 66527500754985) (lf 1004423676739420234) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309867) (lf 828753596270444582) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1188972292932182020) (lf 3342691) (lf 846777892263657528) (lf 1188972292932182020)) (node (lf 11745452175) (lf 131948912214056) (lf 11745452175) (lf 11745452175)) (node (lf 999912930287337614) (lf 123159127425102) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1126035163082014898) (lf 8560117987306438590472) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 18143082815497) (lf 9150287701274697891856) (lf 18143082815497) (lf 18143082815497)) (node (lf 9076653869361651925158) (lf 123159664312364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549304248486510676) (lf 74774039224328) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16846315707) (lf 828739304498331660) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946378251) (lf 123155771621404) (lf 1946378251) (lf 1946378251)) (node (lf 33538661785629) (lf 9150566944242804670516) (lf 33538661785629) (lf 33538661785629)) (node (lf 778331) (lf 1004411579963850794) (lf 778331) (lf 778331)) (node (lf 9482761497348356702400) (lf 990893079265738772) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 2214830097) (lf 1117015863360159772) (lf 2214830097) (lf 2214830097)) (node (lf 128107668906183) (lf 9298086860234290741312) (lf 128107668906183) (lf 128107668906183)) (node (lf 1117020816129425608) (lf 1044950569250971730) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473719) (lf 1044926379995037734) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 155659) (lf 3293509) (lf 8117414162626811232298) (lf 155659)) (node (lf 15302295684) (lf 109963242799144) (lf 15302295684) (lf 15302295684)) (node (lf 120410282221707) (lf 1080977173689270350) (lf 120410282221707) (lf 120410282221707)) (node (lf 13429788193594314408012) (lf 6936606350433440595976) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 13624500363) (lf 3277173) (lf 8560262128882793775160) (lf 13624500363)) (node (lf 1466419) (lf 864790088797028396) (lf 1466419) (lf 1466419)) (node (lf 981902380672499858) (lf 1135024762163740756) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130775) (lf 747674506507747340) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422740499) (lf 1008905282241593360) (lf 3422740499) (lf 3422740499)) (node (lf 136902151184567) (lf 963865983540953134) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357895706) (lf 122606955347988) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104999932092) (lf 990868890010124300) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 51131384569869) (lf 900819991501651996) (lf 51131384569869) (lf 51131384569869)) (node (lf 532543) (lf 123157516812342) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 1004411580903374904) (lf 1925349) (lf 1925349)) (node (lf 3408145) (lf 120952453726228) (lf 3408145) (lf 3408145)))) (node (node (node (lf 106501) (lf 3211601) (lf 7305757427780161077298) (lf 106501)) (node (lf 57727112241161) (lf 918836583665713192) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710733) (lf 1135026966287581274) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943791) (lf 990866690986377224) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720901) (lf 3359103) (lf 8117513251714218213436) (lf 86321394720901)) (node (lf 1089973376620322962) (lf 123157785034796) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 6241820693) (lf 1135030265761988694) (lf 6241820693) (lf 6241820693)) (node (lf 8120901689) (lf 6936723446222775697420) (lf 8120901689) (lf 8120901689))) (node (node (lf 1237015) (lf 1117002668415320080) (lf 1237015) (lf 1237015)) (node (lf 138001394393259) (lf 7527136372163099492404) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718605909) (lf 120952655151124) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105535) (lf 1044926379994693652) (lf 2105535) (lf 2105535))) (node (node (lf 8117414157133615939724) (lf 918844285615964188) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17248559293) (lf 981894682412531770) (lf 17248559293) (lf 17248559293)) (node (lf 16040927463) (lf 122608163848252) (lf 16040927463) (lf 16040927463)) (node (lf 3440927) (lf 7305676356389798494246) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208351879) (lf 3473755) (lf 8560235103986494619698) (lf 11208351879)) (node (lf 128655344099466) (lf 131954818023464) (lf 128655344099466) (lf 128655344099466)) (node (lf 14765629580) (lf 1135019264605585484) (lf 14765629580) (lf 14765629580)) (node (lf 17248952553) (lf 765686710691774472) (lf 17248952553) (lf 17248952553))) (node (node (lf 11745239183) (lf 1135019264605519907) (lf 1044946171472969802) (lf 11745239183)) (node (lf 93696104730989123407855654) (lf 138551887888428) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 120959097626716) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056315) (lf 7453286323483111211020) (lf 2056315) (lf 2056315))) (node (node (lf 12416458889) (lf 9150548910053085855760) (lf 12416458889) (lf 12416458889)) (node (lf 33539064504365) (lf 927840484922605620) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103053766813) (lf 1004411579695415334) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034753) (lf 97861903990804) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826977) (lf 1008919576698273820) (lf 1826977) (lf 1826977)) (node (lf 1468229558850871302) (lf 109964048367680) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1621361843598311464) (lf 122609103372362) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3359023) (lf 7305757421183091310630) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9731907717) (lf 3342697) (lf 8560181064089500958776) (lf 9731907717)) (node (lf 16040452239) (lf 1117010363385823272) (lf 16040452239) (lf 16040452239)) (node (lf 62127843434573) (lf 1008923978100293710) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389599317) (lf 846751502105542664) (lf 8389599317) (lf 8389599317))) (node (node (lf 10035389073414974177288) (lf 864770297587630096) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1515577) (lf 131956428636204) (lf 1515577) (lf 1515577)) (node (lf 123709622509769) (lf 860278797688422412) (lf 123709622509769) (lf 123709622509769)) (node (lf 9298289549712696230074) (lf 7748479264659274694668) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361555) (lf 819740897712635932) (lf 10537361555) (lf 10537361555)) (node (lf 106115557187765) (lf 1135030263480287284) (lf 106115557187765) (lf 106115557187765)) (node (lf 1827035) (lf 1044957720505810986) (lf 1827035) (lf 1827035)) (node (lf 3227907) (lf 909830483788398612) (lf 3227907) (lf 3227907))) (node (node (lf 10805813393) (lf 100059182366760) (lf 10805813393) (lf 10805813393)) (node (lf 127557845983430) (lf 1080969471202066496) (lf 127557845983430) (lf 127557845983430)) (node (lf 7315742795) (lf 990910671653404760) (lf 7315742795) (lf 7315742795)) (node (lf 3391803) (lf 6789203553321033809962) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 8560181056392919564330) (lf 1204357)) (node (lf 56628540137479) (lf 123157382332456) (lf 56628540137479) (lf 56628540137479)) (node (lf 8043708269824413548682) (lf 119860189937748) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 7748263089678137262088) (lf 1957999) (lf 1957999))) (node (node (lf 24740152582155) (lf 3408249) (lf 1044936275868319800) (lf 24740152582155)) (node (lf 92487031319405306755432466) (lf 1116991671687872556) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5973385299) (lf 1135026961187029076) (lf 5973385299) (lf 5973385299)) (node (lf 16577781975) (lf 846753699786293260) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 7527091316375616405520) (lf 12013723795) (lf 12013723795)) (node (lf 16711622837) (lf 1116988373153251374) (lf 16711622837) (lf 16711622837)) (node (lf 138003542139083) (lf 105015977410580) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056863) (lf 972854492574449676) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663780156267462668) (lf 900822190524940316) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581247) (lf 8855401025763917086774) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 1004421476508172344) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 990907372917112852) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1155205) (lf 3277139) (lf 7969840214434912895026) (lf 1155205)) (node (lf 1333122668064743432) (lf 109964048203816) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 59929625501773) (lf 1117024662405972080) (lf 59929625501773) (lf 59929625501773)) (node (lf 8855513644349823500462) (lf 6789149491433807593480) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 702640716170477700) (lf 3506559) (lf 972880880853516348) (lf 702640716170477700)) (node (lf 4094074931) (lf 105558753935404) (lf 4094074931) (lf 4094074931)) (node (lf 48934106587207) (lf 1080987070501879898) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775456441) (lf 8560036924712169029644) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1237139) (lf 8855355968876922372112) (lf 1237139) (lf 1237139)) (node (lf 138001260109979) (lf 9298023803242437673012) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718605853) (lf 7248273428) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056383) (lf 846770192460890132) (lf 2056383) (lf 2056383))) (node (node (lf 270359) (lf 123158725361692) (lf 270359) (lf 270359)) (node (lf 9445602264933595545760) (lf 918836584202731578) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040911047) (lf 1004423676470984774) (lf 16040911047) (lf 16040911047)) (node (lf 3309863) (lf 8560054953404329705510) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 3277149) (lf 990889781804892210) (lf 13356032135)) (node (lf 59927477723149) (lf 123158993141800) (lf 59927477723149) (lf 59927477723149)) (node (lf 61028331806791) (lf 9298122895628379537484) (lf 61028331806791) (lf 61028331806791)) (node (lf 942163) (lf 801715507710803976) (lf 942163) (lf 942163))) (node (node (lf 11745222791) (lf 15033983060) (lf 1044956066809086032) (lf 11745222791)) (node (lf 101717107957911) (lf 1080976068271767596) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 1004406080123928584) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615675) (lf 801717706734059532) (lf 8389615675) (lf 8389615675))) (node (node (lf 101165808402568) (lf 1117015862554853392) (lf 101165808402568) (lf 101165808402568)) (node (lf 68723570860077) (lf 981883680853753908) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103053652125) (lf 1004421475300212774) (lf 139103053652125) (lf 139103053652125)) (node (lf 17249050849) (lf 1044932977064558612) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826971) (lf 123155771981852) (lf 1826971) (lf 1826971)) (node (lf 113812943986823) (lf 1135017070146060352) (lf 113812943986823) (lf 113812943986823)) (node (lf 136904835915977) (lf 120952655151184) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162419) (lf 8117414160427787976742) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1138699) (lf 3260781) (lf 8560199078488010473528) (lf 1138699)) (node (lf 131403384938639) (lf 131956428636200) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513271052884099148) (lf 9150566958536455831630) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 1675407239156744276) (lf 8560136001704948105224) (lf 1675407239156744276) (lf 1675407239156744276))) (node (node (lf 9731956877) (lf 123154966315024) (lf 9731956877) (lf 9731956877)) (node (lf 35737953558569) (lf 1135043453861691436) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564384969) (lf 1004406080392364044) (lf 14564384969) (lf 14564384969)) (node (lf 8658067565) (lf 846753703007846412) (lf 8658067565) (lf 8658067565))) (node (node (lf 12550627475) (lf 85767544471580) (lf 12550627475) (lf 12550627475)) (node (lf 139100906021045) (lf 7527136373262611120182) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709890961569) (lf 1004406082942500914) (lf 123709890961569) (lf 123709890961569)) (node (lf 3318163) (lf 990895278289027092) (lf 3318163) (lf 3318163))) (node (node (lf 1581217) (lf 112155286667304) (lf 1581217) (lf 1581217)) (node (lf 127557845983368) (lf 1080987068757049408) (lf 127557845983368) (lf 127557845983368)) (node (lf 16040943787) (lf 122610042896472) (lf 16040943787) (lf 16040943787)) (node (lf 3350935) (lf 801734199408476202) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3195211) (lf 93465736773674) (lf 1204363)) (node (lf 127005875364007) (lf 864791188308672552) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 138551887888468) (lf 1679437) (lf 1679437)) (node (lf 7584210991) (lf 747672307484491784) (lf 7584210991) (lf 7584210991))) (node (node (lf 42333143965709) (lf 3506553) (lf 8560181066288524214332) (lf 42333143965709)) (node (lf 102816485367955) (lf 918834384642424876) (lf 102816485367955) (lf 102816485367955)) (node (lf 696403) (lf 1117024657037197396) (lf 696403) (lf 696403)) (node (lf 2039929) (lf 945832893064839180) (lf 2039929) (lf 2039929))) (node (node (lf 14161436819) (lf 864770298930003984) (lf 14161436819) (lf 14161436819)) (node (lf 33539064487979) (lf 7084369478396991160372) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407790235) (lf 122608834625556) (lf 138003407790235) (lf 138003407790235)) (node (lf 974959) (lf 765703198936973332) (lf 974959) (lf 974959))) (node (node (lf 121508719730843) (lf 9150422815860589019164) (lf 121508719730843) (lf 121508719730843)) (node (lf 1581121) (lf 7527136375461634375738) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 1004411581171810364) (lf 1892455) (lf 1892455)) (node (lf 3227927) (lf 1044953867785797652) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 891810590002561074) (lf 2617319431)) (node (lf 90068884532266470469812234) (lf 1116998268757737512) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7315496973) (lf 1008919579919499340) (lf 7315496973) (lf 7315496973)) (node (lf 62129722695761) (lf 747672312182259720) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 918820095354028164) (lf 138546786959395) (lf 1044943972181082182) (lf 918820095354028164)) (node (lf 11363464596172608782356) (lf 112163608428588) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 65426780905495) (lf 1117024664016584816) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303956054201) (lf 6936741460621285212172) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12282159251) (lf 1008919575892967440) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029082) (lf 123158725558324) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718491165) (lf 860280998456541222) (lf 68725718491165) (lf 68725718491165)) (node (lf 1958111) (lf 945849385739436052) (lf 1958111) (lf 1958111))) (node (node (lf 221199) (lf 7600977378459460927516) (lf 221199) (lf 221199)) (node (lf 21743960140) (lf 1135009369000935482) (lf 21743960140) (lf 21743960140)) (node (lf 15503777959) (lf 122608834936902) (lf 15503777959) (lf 15503777959)) (node (lf 3457321) (lf 801731998506172454) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1188959098322862084) (lf 3195235) (lf 846777890384609336) (lf 1188959098322862084)) (node (lf 1433647) (lf 1117005965339246632) (lf 1433647) (lf 1433647)) (node (lf 131405532717255) (lf 1135030265090900044) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880243) (lf 828737103596027912) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187857) (lf 900805697044971536) (lf 8560280157574954451026) (lf 1187857)) (node (lf 100617327796375) (lf 1135020364117164076) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061472918) (lf 945830694914506760) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599019) (lf 828739302619283468) (lf 16980599019) (lf 16980599019))) (node (node (lf 972878685320429704) (lf 864776894657396764) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 68723839311925) (lf 1008923976355463220) (lf 68723839311925) (lf 68723839311925)) (node (lf 9298167940976811278492) (lf 105014501408806) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17249018049) (lf 909828284765110292) (lf 17249018049) (lf 17249018049))) (node (node (lf 1564815) (lf 1008923974744850460) (lf 1564815) (lf 1564815)) (node (lf 7896134315035445444742) (lf 9298077853035035983936) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803273) (lf 14966161488) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326259) (lf 891803992932794406) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9597722763) (lf 3375473) (lf 990893079265935416) (lf 9597722763)) (node (lf 16174669969) (lf 1135039055815114792) (lf 16174669969) (lf 16174669969)) (node (lf 50033618231379) (lf 1135030265225117774) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675407239156498484) (lf 909801896888844296) (lf 1675407239156498484) (lf 1675407239156498484))) (node (node (lf 10805715085) (lf 918813493921415184) (lf 10805715085) (lf 10805715085)) (node (lf 66524816023605) (lf 864786791604420654) (lf 66524816023605) (lf 66524816023605)) (node (lf 16711950553) (lf 1004423672578670604) (lf 16711950553) (lf 16711950553)) (node (lf 68726792364093) (lf 891789699281633292) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698373275) (lf 900815593455075356) (lf 14698373275) (lf 14698373275)) (node (lf 139101174472861) (lf 918844287360794678) (lf 139101174472861) (lf 139101174472861)) (node (lf 1153045214564941984) (lf 1004418177570586674) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3260681) (lf 108858899480596) (lf 3260681) (lf 3260681))) (node (node (lf 15101075617) (lf 15032746024) (lf 15101075617) (lf 15101075617)) (node (lf 12175328519692063703115) (lf 112163608494156) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1126030764498567338) (lf 122610311331932) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3473729) (lf 828755795293700138) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 7453331375972059414570) (lf 286725)) (node (lf 1474692) (lf 1135002771930857512) (lf 1474692) (lf 1474692)) (node (lf 129206509478091) (lf 113263120121934) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727060930605) (lf 6272523563778688778248) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624270987) (lf 3539313) (lf 8560235107285029503032) (lf 13624270987)) (node (lf 131954281660560) (lf 1116988373152940076) (lf 131954281660560) (lf 131954281660560)) (node (lf 12470512453668838203410) (lf 123159664312404) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 7986667575) (lf 74774039101448) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812111379) (lf 1008901983706660880) (lf 1812111379) (lf 1812111379)) (node (lf 12416639157) (lf 1008918478394589230) (lf 12416639157) (lf 12416639157)) (node (lf 104576584825608357357961290) (lf 122606686879764) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140754468946108) (lf 909804097791148044) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 33537050976269) (lf 9150395794262824747036) (lf 33537050976269) (lf 33537050976269)) (node (lf 1135012671898730652) (lf 1008918478931460150) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942115) (lf 97863783407666) (lf 942115) (lf 942115)) (node (lf 3260685) (lf 111057922768916) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409359877) (lf 3408207) (lf 7969822200036403380274) (lf 1409359877)) (node (lf 1035927981531652230) (lf 1116992771199516712) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7315497035) (lf 123159933681754) (lf 7315497035) (lf 7315497035)) (node (lf 16175194319) (lf 909801896485748744) (lf 16175194319) (lf 16175194319))) (node (node (lf 86321394720907) (lf 3416479) (lf 990895278289190972) (lf 86321394720907)) (node (lf 1089973376620331187) (lf 109963645501484) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 5973385237) (lf 9298140915524447191126) (lf 5973385237) (lf 5973385237)) (node (lf 8658034745) (lf 6272640659568023879692) (lf 8658034745) (lf 8658034745))) (node (node (lf 10182981059645083369476) (lf 981894679593959440) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 103916399648923) (lf 9150422829054728552500) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956382669815962) (lf 115455096930324) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 945847186716147732) (lf 2105591) (lf 2105591))) (node (node (lf 846764701413228684) (lf 1008911880116764700) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11806492703664705568800) (lf 927851486883987514) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449927751) (lf 1004423675799896124) (lf 7449927751) (lf 7449927751)) (node (lf 3522845) (lf 6567806593440074252326) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 990889780731052082) (lf 10134560903)) (node (lf 102266259726474) (lf 117661166649384) (lf 102266259726474) (lf 102266259726474)) (node (lf 13758972044) (lf 123158993207372) (lf 13758972044) (lf 13758972044)) (node (lf 13577380161132323209296) (lf 765686708812726280) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5301985295) (lf 113263120072739) (lf 111057922818122) (lf 5301985295)) (node (lf 103366442524850) (lf 15034023980) (lf 103366442524850) (lf 103366442524850)) (node (lf 119311441748167) (lf 122606687084582) (lf 119311441748167) (lf 119311441748167)) (node (lf 1121531562716496056) (lf 6789203536828359393292) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12416376969) (lf 1116971880478834704) (lf 12416376969) (lf 12416376969)) (node (lf 35738222026797) (lf 1008918478797242420) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709890977949) (lf 1004403883113906214) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067569) (lf 846774590507466772) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319063) (lf 9150503880653881835548) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 9298276008120105762874) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 1044946171204460618) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391789) (lf 7969822193439333613606) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9731907719) (lf 3178857) (lf 7453376419664914595896) (lf 9731907719)) (node (lf 16040452267) (lf 136347495596072) (lf 16040452267) (lf 16040452267)) (node (lf 1071978770998050958) (lf 1080977167783460942) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8389599347) (lf 828737105475076104) (lf 8389599347) (lf 8389599347))) (node (node (lf 44531361882121) (lf 79167790317584) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925142) (lf 1117010363385823276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 189121973370964) (lf 105012755857420) (lf 189121973370964) (lf 189121973370964)) (node (lf 16846250203) (lf 7305757406889440149516) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959660571) (lf 1116978477548240924) (lf 3959660571) (lf 3959660571)) (node (lf 68723570810925) (lf 9298140896832749518900) (lf 68723570810925) (lf 68723570810925)) (node (lf 778327) (lf 93464864358442) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 1044936275599491092) (lf 3162371) (lf 3162371))) (node (node (lf 4362346525) (lf 1135030261869674524) (lf 4362346525) (lf 4362346525)) (node (lf 119310502125705) (lf 963875879145603136) (lf 119310502125705) (lf 119310502125705)) (node (lf 1117024664621465800) (lf 1044957723190165586) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3506487) (lf 91266713518118) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 9518673074317735018500) (lf 3342661) (lf 8560136020396645777450) (lf 9518673074317735018500)) (node (lf 15302295684) (lf 918833285130780712) (lf 15302295684) (lf 15302295684)) (node (lf 129207314800843) (lf 1117005970708299854) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429734148749316948012) (lf 7305541231908302716936) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 7453250302387237781643) (lf 3309941) (lf 972878681830260792) (lf 7453250302387237781643)) (node (lf 32439284441139) (lf 109963242799148) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089988771729391762) (lf 123159932780628) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130743) (lf 765688905285664780) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570224147) (lf 9150395787665754980368) (lf 5570224147) (lf 5570224147)) (node (lf 16711622839) (lf 981880382318870574) (lf 16711622839) (lf 16711622839)) (node (lf 121510733439179) (lf 122607492284436) (lf 121510733439179) (lf 121510733439179)) (node (lf 140754468700348) (lf 1044912086343876620) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 85835946946058649289785356) (lf 1008906382558543900) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516155) (lf 1116992771199762486) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 1004413779926663224) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 127550328799252) (lf 3457297) (lf 3457297)))) (node (node (node (lf 172037) (lf 3244369) (lf 7453331380370105925682) (lf 172037)) (node (lf 57728185999369) (lf 102260219002920) (lf 57728185999369) (lf 57728185999369)) (node (lf 6241787981) (lf 131956429357168) (lf 6241787981) (lf 6241787981)) (node (lf 16040911055) (lf 1044909887320129544) (lf 16040911055) (lf 16040911055))) (node (node (lf 112709673787525) (lf 3383707) (lf 8560235109484052758588) (lf 112709673787525)) (node (lf 1482805) (lf 1135009369000722476) (lf 1482805) (lf 1482805)) (node (lf 6241820693) (lf 9150666042126304673878) (lf 6241820693) (lf 6241820693)) (node (lf 66527500640313) (lf 7305658327697637818380) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5838659591) (lf 1135017066924834832) (lf 5838659591) (lf 5838659591)) (node (lf 138001394393243) (lf 864790090139303988) (lf 138001394393243) (lf 138001394393243)) (node (lf 51133398294557) (lf 122610311200788) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056439) (lf 91266713174036) (lf 2056439) (lf 2056439))) (node (node (lf 990895282651873420) (lf 927851484870721564) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953526433) (lf 1080973874214862906) (lf 12953526433) (lf 12953526433)) (node (lf 16577798375) (lf 945864779774967878) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 7453250308979743342630) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 945853785531105330) (lf 13355835527)) (node (lf 33538124898317) (lf 136352864600104) (lf 33538124898317) (lf 33538124898317)) (node (lf 1695823) (lf 8043744298613848326220) (lf 1695823) (lf 1695823)) (node (lf 140753663541480) (lf 6789203534629336137736) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13892722831) (lf 113255335444515) (lf 990907372917112912) (lf 13892722831)) (node (lf 93696104730989123407855638) (lf 927853678659469356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 127556167467103) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615731) (lf 801717704855011340) (lf 8389615731) (lf 8389615731))) (node (node (lf 14563942537) (lf 9298122862643030704144) (lf 14563942537) (lf 14563942537)) (node (lf 33539064504349) (lf 1008919578308886580) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103322218701) (lf 1004413778718703654) (lf 139103322218701) (lf 139103322218701)) (node (lf 8657969217) (lf 945853783786012692) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269911) (lf 9150512887853136592924) (lf 1269911) (lf 1269911)) (node (lf 1468229559387742214) (lf 123158725656640) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1621361844068098088) (lf 115455096930384) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3408175) (lf 7453331373773036159014) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13490004101) (lf 3178861) (lf 891813888537444408) (lf 13490004101)) (node (lf 96218744414351) (lf 1135024762163740712) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523155985) (lf 9150548944137946316878) (lf 44535523155985) (lf 44535523155985)) (node (lf 8389599285) (lf 7748479262460251439112) (lf 8389599285) (lf 8389599285))) (node (node (lf 10035389081661512728588) (lf 109960826781712) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 35737953558581) (lf 136354475212844) (lf 35737953558581) (lf 35737953558581)) (node (lf 136904298930391) (lf 1004393985764278284) (lf 136904298930391) (lf 136904298930391)) (node (lf 2072701) (lf 7969840193544191967244) (lf 2072701) (lf 2072701))) (node (node (lf 10537361547) (lf 864776894657429532) (lf 10537361547) (lf 10537361547)) (node (lf 106115557187741) (lf 9150666023434607001652) (lf 106115557187741) (lf 106115557187741)) (node (lf 1827031) (lf 1004403883919212594) (lf 1827031) (lf 1827031)) (node (lf 3252619) (lf 103359462211604) (lf 3252619) (lf 3252619))) (node (node (lf 12953329821) (lf 102258474057768) (lf 12953329821) (lf 12953329821)) (node (lf 118760746303624) (lf 1116998268757901376) (lf 118760746303624) (lf 118760746303624)) (node (lf 7315742763) (lf 1044953867785855064) (lf 7315742763) (lf 7315742763)) (node (lf 3440955) (lf 6936777505910978658346) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 891806191956049962) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 1080962874132037672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634004080183119200394) (lf 15034024020) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584211051) (lf 8117197971152999383048) (lf 7584211051) (lf 7584211051))) (node (node (lf 24740957888523) (lf 3424633) (lf 7453376421863937851452) (lf 24740957888523)) (node (lf 102816619602099) (lf 1135006070465789996) (lf 102816619602099) (lf 102816619602099)) (node (lf 5973385299) (lf 131956428636244) (lf 5973385299) (lf 5973385299)) (node (lf 16577781943) (lf 891789696731086860) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 819734302656217104) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 1135002771931168814) (lf 16711688377) (lf 16711688377)) (node (lf 121510733373595) (lf 103360468844564) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007735) (lf 8560280119092047478796) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736230924) (lf 7527109337371195686940) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564859) (lf 1008926175512969270) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 1004423675531460664) (lf 1990891) (lf 1990891)) (node (lf 3277077) (lf 1044950569250865172) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1105927) (lf 3293523) (lf 8117414167024857743410) (lf 1105927)) (node (lf 1400875) (lf 918839882200645672) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 1135039060915486832) (lf 59928820162573) (lf 59928820162573)) (node (lf 1974385) (lf 6936723444023752441864) (lf 1974385) (lf 1974385))) (node (node (lf 7526974222789667537028) (lf 3539327) (lf 8560280145480326545468) (lf 7526974222789667537028)) (node (lf 3557187605) (lf 123158187737132) (lf 3557187605) (lf 3557187605)) (node (lf 48934106587159) (lf 1117015867520909402) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775325369) (lf 747674511205515276) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1237127) (lf 9150503874056812068880) (lf 1237127) (lf 1237127)) (node (lf 138001260044443) (lf 918844287226576948) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725718556749) (lf 12818677780) (lf 68725718556749) (lf 68725718556749)) (node (lf 2023663) (lf 891806189405683732) (lf 2023663) (lf 2023663))) (node (node (lf 270351) (lf 1080973872201596956) (lf 270351) (lf 270351)) (node (lf 1630403) (lf 9298077849736501100602) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 1044943972181205062) (lf 16040911015) (lf 16040911015)) (node (lf 3326247) (lf 765703203366191142) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 1044932977333436466) (lf 7305658333200028598407)) (node (lf 1351112876580225036) (lf 1117004865827602472) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 100949364644900102929465358) (lf 1008926176989364300) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 942131) (lf 6936804508817045258248) (lf 942131) (lf 942131))) (node (node (lf 13892706439) (lf 131948912214051) (lf 120953527566416) (lf 13892706439)) (node (lf 135802102669491) (lf 1117004865827602476) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061571270) (lf 891787499385962504) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8255266907) (lf 6936804511016068513804) (lf 8255266907) (lf 8255266907))) (node (node (lf 118757994446984) (lf 1135030261064368144) (lf 118757994446984) (lf 118757994446984)) (node (lf 68723570860061) (lf 123157382594612) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232520908) (lf 1004423674323501094) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 17249050817) (lf 97863783038996) (lf 17249050817) (lf 17249050817))) (node (node (lf 1237135) (lf 1080949679992766492) (lf 1237135) (lf 1237135)) (node (lf 127008023060679) (lf 918839882737614912) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803301) (lf 122610311200848) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227955) (lf 8560136018197622521894) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2885787659) (lf 3309933) (lf 909828287046959160) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 136354475212840) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716465226540220432) (lf 9298140911126400680014) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1675407239156744244) (lf 846751503984590856) (lf 1675407239156744244) (lf 1675407239156744244))) (node (node (lf 9731956873) (lf 1116971880478474256) (lf 9731956873) (lf 9731956873)) (node (lf 66524816023607) (lf 1008905284254859310) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711885015) (lf 1004411577950584844) (lf 16711885015) (lf 16711885015)) (node (lf 8389501021) (lf 7453376395475658784780) (lf 8389501021) (lf 8389501021))) (node (node (lf 14698111123) (lf 123155771654172) (lf 14698111123) (lf 14698111123)) (node (lf 139100906021021) (lf 864791189650931766) (lf 139100906021021) (lf 139100906021021)) (node (lf 1153045214564942040) (lf 1004411580500721714) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3350935) (lf 1044938474622779412) (lf 3350935) (lf 3350935))) (node (node (lf 1843361) (lf 5637505064) (lf 1843361) (lf 1843361)) (node (lf 1663051) (lf 1117015865776078912) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 1044956066809110620) (lf 16846250187) (lf 16846250187)) (node (lf 3375425) (lf 6936804527508742930474) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597579) (lf 3244363) (lf 1044928579286925354) (lf 1597579)) (node (lf 100067236438150) (lf 109963377033256) (lf 100067236438150) (lf 100067236438150)) (node (lf 5436448843) (lf 981902379933450326) (lf 5436448843) (lf 5436448843)) (node (lf 7449927759) (lf 765686706262409224) (lf 7449927759) (lf 7449927759))) (node (node (lf 42334217707533) (lf 3539321) (lf 891816087560699964) (lf 42334217707533)) (node (lf 133603213615283) (lf 100061195714604) (lf 133603213615283) (lf 133603213615283)) (node (lf 5704933397) (lf 1135039055815114836) (lf 5704933397) (lf 5704933397)) (node (lf 8121147497) (lf 972854491231715340) (lf 8121147497) (lf 8121147497))) (node (node (lf 945853788618670227) (lf 1008911879311458320) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 67624059232307) (lf 1008906384169156660) (lf 67624059232307) (lf 67624059232307)) (node (lf 9224371956933029675210) (lf 111057050353684) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 974943) (lf 801731996492808212) (lf 974943) (lf 974943))) (node (node (lf 103914654638221) (lf 9297996768450533867548) (lf 103914654638221) (lf 103914654638221)) (node (lf 11806208975238779568160) (lf 864793388674187322) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449944167) (lf 1004413780195098684) (lf 7449944167) (lf 7449944167)) (node (lf 3375389) (lf 118754504278036) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764803079) (lf 3490135) (lf 909824986633027634) (lf 4764803079)) (node (lf 90068884532267569981440010) (lf 1135012667535654952) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59929625468941) (lf 9150512914241415659596) (lf 59929625468941) (lf 59929625468941)) (node (lf 70926084186193) (lf 6789167505832317108232) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 918820095555379332) (lf 123157382332451) (lf 108858899562566) (lf 918820095555379332)) (node (lf 103916265447603) (lf 113263120072748) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511432038939215151174) (lf 1135039062526099568) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136904835801273) (lf 7305676342096147333132) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14429642899) (lf 963849490866536464) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150619963546) (lf 1080973873812209716) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12839492372788973043788) (lf 1004396186532397094) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 1958079) (lf 990885382684229652) (lf 1958079) (lf 1958079))) (node (node (lf 778267) (lf 918820091528314908) (lf 778267) (lf 778267)) (node (lf 178126521466884) (lf 1008923976758116410) (lf 178126521466884) (lf 178126521466884)) (node (lf 1908841) (lf 111057050402890) (lf 1908841) (lf 1908841)) (node (lf 3522857) (lf 801732000385220646) (lf 3522857) (lf 3522857)))) (node (node (node (lf 9740061023700435124228) (lf 3228003) (lf 7969840217733447778360) (lf 9740061023700435124228)) (node (lf 11142328850567594852366) (lf 1135020364117164072) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 113813078204559) (lf 9298276018015710412876) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315731) (lf 7748461248061741924360) (lf 16846315731) (lf 16846315731))) (node (node (lf 9346855575561) (lf 7526974222785304559632) (lf 1044950569519480914) (lf 9346855575561)) (node (lf 135801968418983) (lf 15033073708) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798001593970114710) (lf 1004423672310235144) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 7969822179145682452492) (lf 16980599003) (lf 16980599003))) (node (node (lf 118759605141640) (lf 109961632088092) (lf 118759605141640) (lf 118759605141640)) (node (lf 35738221912093) (lf 9150548929844295155764) (lf 35738221912093) (lf 35738221912093)) (node (lf 1135028616763637916) (lf 122606687453222) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 17248952545) (lf 101160438923284) (lf 17248952545) (lf 17248952545))) (node (node (lf 1826959) (lf 1008926173768138780) (lf 1826959) (lf 1826959)) (node (lf 8486430125394151096454) (lf 927847081992372288) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052579048063176) (lf 972892974609006674) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3391797) (lf 8560199068592405823526) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10403029131) (lf 3408241) (lf 1044936275599687736) (lf 10403029131)) (node (lf 16174817425) (lf 1135043453861691432) (lf 16174817425) (lf 16174817425)) (node (lf 63228026216531) (lf 9150666037728258162766) (lf 63228026216531) (lf 63228026216531)) (node (lf 2023543) (lf 8560199052099731406856) (lf 2023543) (lf 2023543))) (node (node (lf 10805715081) (lf 79170474704912) (lf 10805715081) (lf 10805715081)) (node (lf 66524279119913) (lf 9150449847353957941294) (lf 66524279119913) (lf 66524279119913)) (node (lf 16711885001) (lf 1044957718492545036) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672121417788) (lf 909804095912099852) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8043618171440365453450) (lf 783712102706954268) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100905971869) (lf 927851486615552054) (lf 139100905971869) (lf 139100905971869)) (node (lf 1153045214564909216) (lf 1004423675128807474) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3293449) (lf 111056043720724) (lf 3293449) (lf 3293449))) (node (node (lf 319523) (lf 136347495268392) (lf 319523) (lf 319523)) (node (lf 12175256455500821782538) (lf 123158994157644) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 62129722712109) (lf 127550597431391) (lf 62129722712109) (lf 62129722712109)) (node (lf 3506497) (lf 7969822195638356869162) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p34956 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1da4418914522723d8a8a2c075003e39842c8858d0832106c20e8443089e423c83d8edf01ce18f423b514189623d8a40dc5910b1a0f041e1841d095612748ad841880eb007c730801d01063b7c012807522820f0c8a79149211501d684788090ede1e1400f8e6101063b7c0468fff22a201d407c907a887f1bdc21f861081f3009421b80e70145007e00f86552106161407c8075003a16442c79189211612ac8a783bd100a1da440d91451dbe020c8bc9072a28b462484584ab01f2453c1de88090ede21cc40287690f8245148399161011a3ffa8c4c01f0b0a03e400e918920e6023404191491ffe3b7c8a8907b08660ef484788090c7a1dbc439860ea317444c4025189a312107c83d518981f2007c32a90830b0a01d400e85910b1e45044028769103645e620185030921458600f8657204e161c2c280f900ea0074009908f22c2094482f82c3040d45862c79178a28b007c32b90270b0e16142c180f900ea00742c784292282451484788050ed21f048b08fff04a645e6308823d0df20c6c82f82c305554586016917922a6457e12a905e803f007c847514f887610948af51498b22163c24e914e803f03e48b0914110121dbc00f887320e602340418fff1dbe17bc1299148a30f08041018fff22a6409a00fc5ed01f2458403a85bf0b1641ec8c487691036461c20083ed003d46264029140a30f17b407c916100ea007400c85910b1e162c40d883108061004281844f07c612442599083093a12140858f62a28b01d400e85910b1e21bc43987690ede206c4048403077a140c24e9144a30b16248c1c86f1142216a8c0c25d044545fe2f68588a2fb195432b9083023a409a8b4c6f7095e19ea8a3c5ed0c1d1e5e01880fb017103e607c8033211e1e5c76f843d228e450410382af211e10f42c880330042040c2c6880510121da43b787d510e645a416190270406195c14a831b049a3ffc8b7c5ef04a6183a8b4d08f20be45bc8aec6f90c25451e8a3908e8f2f03e4847879720be45748b7914722d145ee0f58158a2d3423c37c91690c2545be82f859100660084847858d04a23ffc1268207053a0b1a8b4c8730ede20248a0479781f2164401980210206423c7b1802f096220440c081a5211610e489f880b0ee21e5c0949159855e081a408c03322dd03e607c802f1ec503e60238045002216346c98d95211e45a47ff88111dbe092c126825d22f6417c07c81e102e203ec89740f98df2012c83580491f8e07fc2d18037002203e405c841d07823d8c402880910160aec25887690ede1dc48ac87b310e6223430682170b8e19f28bdc047008a00448b6883586560782408d1691ffe01247e3908f009641ac0ff85a3006e006c008858d087a0f0440287690faa20441e6844f106a0954126905f0636454c81382070cae0abc14a81091ec520d6847843d078207fc2c8858d22f216142f690730836202c3b8908f040e0abc41a5179878220143b4885b211e16248bb86570df2409c8a9905ea2d3423c2f7916920be094437c915d22ef0f043089175901245ae4488872a2d301247e3908f0bde07fc8b591691dbe10f403b83c1100a20243b4876f0f821e14439823b0146183c8b9c25d01ba45c631b8284a2d3011c02280111b2636548b4516f81f602d28b6c19f01f202d28b5c047008a00446c98d9504a63b7c8b4c0fb016a067c0cc81e0a2cf123c84151658b1a092a41ac8351ec5458e37c867aa297452c3e05161884e10f48afd07301063b7a8aec43120f520d641a84af0942456e845850f210520d641a888d227219ec37b908aa2b317b483984b10b0a1074221913f2116202c37b91578ee2223433d51558d32051417351538b1e0b0c19282aaa2a3094c847508d8b3642328a7d0830a1e12428a6c81b2297228440251498c1e451e31e907a803f007c00c844f08a20f7c83551458922420a8a1c019002601ca8a0cf63227f00bc25883c4a27b12840858128a2771a640a284daa273140c2879083226f19540858486a26b21ec3cb51338d621f844578892a263166c104512f810202d2896c56b0afd43e621190f8a2571acc35c8740a24b0ee4892512985b2449e0288224a24b17ec0468416a23b1ba419d4007800e001488e51238102098c12551218faa2284444510fa21e1eca88fc63308cd1c3e2b8863308d51c3638687250e1d43e600190f8a23b195c149511b82720c1c0aa47b78ae2119a3bbc7770f6d44663da881990ae2062410c8210f81445e3918647115a22bc43e51159142206a889c7691021444600380010b4a085a87dc007000a0ad487d510f9142219a886c8a10f81442e409881ca213001c00185ef0475441e09d81e0a20b1dc441a5103800244062d183cca1ff173487ec76b10d143ee18e865705291f663b887d890271dac40950f98bda100287bc59b04151dd620087750f8943d640d8821914221ba3bac775104143ce45087b28f8722443e150f18b4a17323c7c8830f1d04fe09f8143004143be0a0813d00412dee09b813500411106305809f088128f602a8224944f15b42028466874b0e341d24a1d813603aa177ca1d05fa0bbc17d8a26943b28745bd82f11479287617982ff143943b60b78173083143ae8758ef5087642e2875c43d08723bc2874c72d0e4a05c419e50e788da302a251c04d00a2078224ac49509463e52872c4a7077d) (ReplayFast.packedGroup 6 0x1eae3d581c2a44f00bc1e15225a3ce04a23ccc8570f32049a3ddc8990f75488e2968b588fcf1f9c41fc859107d1f8e44c87e2a4431bac5b2521f89f62daa106c21f044200442c5820ca43b0d8454a521b8cf248661e19217901a223a90ac10923d1484e1329211810a092a907d1a7111d48362dd85b30d850fce024805507e509d63a0827503c1482e02a85bd07c5035606a80d10041005e00b8591041548261cc868f02720b9a7c9c4a5093a12c47c9448f8776123a794c4a509623ca2793c49d09623c9a903c03323b248162c5820aa40716cc87b8011044948060bd80c903c11e9e40187a6a3ff05ac36c847d0a1547f60f98154a3f71b8419d51f989c629aa8fbc5b30bc947d631286230b3147ce1cc813905c5225e44c8896a3df39d470c81871c5d385e8f78e17031606347014e179c5a061c70b51f18b6617828f7ce251c1a062473951ed84d6192c14151eb8e4e1cbc38251e9805e049c8f3d19f0785123e331811d091d47960b4847d0a11478e1dc85fb0b3147862b584fb03ee1d542bd433d872e0cf28efc1c5039e05528eec1cd03b605528edd1d303d6073c0d551d9809208928ebc56d0ade122a8eac5bb0b6e1d02149c2030525474e0f58154a3a31b8419e47718ea61dc28e7c757076947361dd848ea39721ac3bfc8570efd472609c82e8a38f0edc1f285b107bd47162d98220a3870e540fa837b076947060618260867f0e5c19f51bf872e1b8419f51bd82e206b28ddc5fb011a09328dcc6310c5a16628dbc20100ee08f22bfc75f0afd46d649189ad01362af28d9c955013627928c6cb6f16ca46345b84f039e0646cc2138f18a3671094781cf0708723c0a8d8d10d0f0546be09d84da8eeb17c43ba91a8a35b00b41e251ab838a073c0ab51a9840201ec11e480d90ae20328d3c8570f314696326864b0e81468e01a8206a34300d4107519f901e1e6e3fa879aa33b1cc4392859b0c9d466e0f887330e4a15442be51998b26165437651978b1a163c3764a3d8b7a28f28cac1210321119e2b580cf08cd464e1ca876303fa0ed28c8c7630af9463e30e83930186097a8c6c7470da6181429886ff0c8a21fe45288a710fd462630e86070c89461e3a483a2a30710c41e0518180ee03e28bfc6f90c2145f632b84a90212049c14987958faa1e528bcc3b70ae215bc1f1515b8ec6456a8b3c6b50d761d028b0c4a9024d457e13b808701b2105a3eac8a10fa9456e2b581fd0afd45660f9815f819e04020adc15b038e057a8a8c11d09250b3e1c882cea29f00a41e0805d0cd719ac403514980520f028a0c20104063fc289cc26b0445448e1698a3ca23f020c20a50c78fee1f3645787cca11f072c0ee81008f43229c3d0415d8276057205fc6dd0db6166205dc0bb002602fa846c083082d41ce8398429084e3c42839d0c7087a3bfa73ece87084e39f2835c1bd01dd409e36f854d0e153ffe0b4850c9f8f15c406c911e9cc3020c20c4d93887210ec78848739e1a10f486b48698b361f0601a820a8f671b640b583208ef70e5c37487718c461d020d8c663023a0aa20d7c1af038a06c23b7c589230618423b5c2b70962042409447698b56010c1e7466b91461dea00fc01f2119161e01f806080eb060428186ef0abd007e00f8e61005201d483985bf211e109c1e08805100e1da43b587b310b61dec43485870cd61dbc7e3877110e641ac2d187c122fd21ce2c8858b00aa0fd41f047c18b1a162c10082031ffe409c1318249052e08823b8c5910b1e19548be91668edf07fc2d2822d007a085c02f91730b9519ae00f8e61005201d4839908f084e0f04404876f10e6201c3b5877b100a1da43e087b30bda19ac30691770c6e1dc47e381ff0b4a08b401e821700be097406e82848ee3423c1038011006a1dc48af8ede8cd7007c730802900ea41cc84784270782201c3b58869100a1da442d85bf0d8e1be482f8d931f8e448c00d8055230e41ac1f985a322fe199c3358b40a247007c730802900ea41cc8478427078220143b4885b100e1dac4348d931f8e1be482f87c10ee1364e0ff85a5045a45fc33385cc8ee3423c2f6858b040e088c00a803504ba098c8c38edf1ffe01e48a8823a8b0f007c730802900ea41cc8478427078220143b488310f8217b42c7858b1b26365425991392282161c15582a90636051434c84dd05d201543b886f920be454c7ff807b230e460411f4771a272163c00f8e61005201d4839908f084e0f044028769106212cc8a08587055205146c9869905d2365426e80550bda162c8bb8207044600d41318edf22a23ffa2c3c01f1cc200a403a9073211e109c1e088050ed220c425991392282202c3b8888d10121dbc43987b30bda16442c682af040a0b0c82f8f630df212c430691770cf619f412882550b06161c2e38fff1dbe02041259123004209747e38037042d4506081917d023a420c24e8484a273007c730802900ea41cc8478427078220143b4885b0b16364c81391550406195c8bf85a30b4a41ac51e8fc68d971b843a046c78d961c9c363508b834a02f240dc7530e0901d603a85910b1a206c404880b0ede1dc4439888d228244e484591490832107483d908f089a1bdc31e80350c1a16148ac867aa29344e48a0801f211616fc84786f720f60fd431e8c1d18321d4c8a2c6df0e0944e68a080751036201c3b5882d100a)) (q (ReplayFast.packedGroup 6 0x1b64191478f83261e3c0774385870a2daa94ac16b0a1945861fb840522c22d92949c1c903ae055a948c0c1019e097c3108b50a51f16cc946c04904454a2e0eb8158a0d741ac0c94385870a48ce3af9232a5131d7c91852878c52193a942c5b304454a0e3a483a4a3031e443d29180a46b14a42a18b6516b205a4369850b09420642590c4e1036a13c41858b5f164211f49248687246a212a8c0d18101d54a0627d8b40870b0e145b5527f82e6149293ec61b08ad487e2de83e0870b0e1490f8b410aa207c4367527b835249460e88100a43f48cc3b18755071546360fd8579243e2d0250cc1690a6a1c5e369850c870b2dac5a492330e862dbc1a187550ec62dc45998605070a243c0f48473074a1fe43fe888d1102191438c92510dfd0e1650c8b6f24661d0c394872b0e5a2d243aa8763070a0d0c38b8b4103e21b3c5b78b710c0a151c8c6861b16a2033c3db846907ee0f44460c5c316bd1c5e50c8b6f24661d0c394872b0e5a2d243aa8763070a07c45b88605068611b45a88b41019e1edc23483f707a22d7c2e186cf89f615e22e1c5290a8e2d945ac86d308fa1bfc28387f511510e165998b710c0a0d0c4608987070a14f493687fb0ff21ff441e888d11021bfc38b87190da21b4c36786450c822d94239846d0b8605f44878b5116821ec40fd80cf08d222240f083c707a219e40968b5f0986125c2625279880a149293bc1f70af949d62028fc6a4e71b54457861d0472493643e87cd0fd6493412f527183e215442be526f880a05f437585248c930f44234873709b9190e32487130c8549b60f3926b8e9e0e92934c5470af9499e37f87190c8949963c887fea4a7154c9295233a4662daa931c033041d498609c8318a4bf059c0c9525d810602f292dc801110d49663b38804a4af07ec2be525580664792929c1f10af9494629b8b58a49f06942be524d837a0c8a925d1c100e549260b486d3248f11f428552458c36191a921c3a90715490629d8b58a47f1884130523d8b66476291dc0f10f26191a3d1c19301e61e3e3c787a2a473441440552378da6142a43fc87f0dfd48d641e84c0a4672d04918c4fb245f07dc896522d816206a2900c1f1225947fe40687aca3cb166c10751c9889a111c202855aa383011402381e0a35b003c3d648638386218a8c8c0ef0c8a1e4e3c98886a3131f1c12d51878c4e11a28c0c1bd032545f6313864ea2db0f4426e51618da6215a8afc0c501e1439601982069fff00bc90d4d93823a198c1554275873609d250ec399239122de101917c916b0ee48af48b38aca4792458c02722c122be3a3918890e7364c43948ad83ca2872453c56d240122962b291fe914710f48d648a180520f0a3b8c6dd0ee11dd603d877491330e4c8e048918ad64642441c38d230d2166129918090af15947ff484f806245b23b5c02f0ed50e9e1c683a684bf0e4c12f423d840208f211fc201047d08ee100823a85a30e44168421983fe086210bc1ff042d09861c98260859b0e44166429584060a52148c20305210e8e1c683a287430e341d0439f871a0e7a401c02f21c914262b285088a1b159428644578ad2115a283c5650a0d1ea640187a89003200c40047d390061f4a3dfc8030f7d1e4e4018792838721640e147a590b21e92411c85910451fd642c884e8f2321643c847898fea1e223c0c7f50f011f763fa87dc801f215c007483790ae20da440c88311011f4644187d08f93220c3e447bd91061ef241ec8991079223645388a49093229c42447ed914e1fb23efc8a70fbd1f1e45387c690bf22bc42f4773915e1dca423c8af108d209645788248fd722bc3f547e1915e1f8243dc87b1119215643d8854908b21ec42247e990f61fa2429c89110a520be448882e903f224440f478591221e12421c8a3108520b6451882c8f6322843d8476791421d9a418c8a110611c8e45b872290cb22c43914863916a1c8a430c8b30e45217e45687228b1321842c4485d90be162242dc85d0b111ec642d85888f5f21942c447ad90c616220e1c7af03851ea63d881c28f3b1eb40e147738f52070a099c79d0265003e3b9800e8edb1db400747678ece003a915c44d08310c861c7832086470e3c191450b8aca142a25fc567097d13062b384c0898b159c26244c38ace130a22dc56908b511662b48458892b129c24a51fb872e47ea2bfc56b0afd473e1ca91cea35f15bc8d751d1872e47428e1c3112385448e2de9122a35317c48d4511f8772447a8a8c66322a139861dc8e608f670e3c3d9508d8772423288ec397223909de1cd827688d715c4235451f8ada147a20dc3b9083510561dc841488270ee420944658ae21192231c57108c511a62b8846885cb0e6417242e987320ba2175c39905d5122e1dd848a86830e5c1a0433b872e0cea19cc3970671124e1dd8492891b0eec24643e1876e0f8226fc56f09bd13762b784dc89b715bc26d42e387320b8a173c39905cd0f8e1db83e287bf0edc1ef43db876e0f6a1eec3b707b9105e1dc841688330ee420c44918776124226bc56f09ad13662b784d8876b0e541da457b8ad615ea513c627144d149e2b685268a4715b429145218ada1482292c56d0a4943b61dc90ec8af315ac2bc45778ad615da2bec56b0af9482e1db920aa4130c3c90451d78776475a89dc56f227545561cc9154a4533aac7e582531f51) (q (ReplayFast.packedGroup 6 0x1fba94dd0ef00420a6417352978a6a14bc64d52958d521ab484a52458b8e4912948c14509bd432e7818429087a432a864c11b022e078278ad0c908523c52940c17106e6069a93cc95508de31ea920c39702e2078291ac171067d48ce4968c3508e2303a778c24b0c563bc2910ccbd12aa11c463d521d8c6603642344b4982622d228dfc34704724a5a8cdc377237d465636c9294a31b05c48e8506b82d214bc8ca4b41968205f494e833e8bd30744909833e8bcf179c2c585e896e307943c887a520d52dbe01880b496d700f410c4b658bf209325afc6d30dfd1ece14787b296b3051426e47cf82761372191c239231e1f3c1914b5182e206aa5a4c687059d2d06206817b0a492cce202890e964f1d1c0f2860701364642431c1310d0e218a54ac17703c1243e39287290a4a230e0e887b68fe74a640c947ed8f4a1fca3e7c7ed0f9d230694d8190915707442924823a1fa216a3e2c0a30b871e24407400f801e1f1212cd0fd100d06b612c85c3035a2dac1c2c1f1257506b60d685c304b22dac0f892530afa2dc43b1918c835b2dbc0d6890f04b207b42e18b410d9e2daa0d6c5c304b206b41c288c308e611c45a48b6b16822d440f89253233615f42bc8b710e861d8c2768b3316be2d640f483a50ffe1fd49578b650da611f429690ad0a1622948a88161067a2c9a2e1c2592466243c45585c3243a208a2e1c2590b86208e4118b708b872dac919890f04b248845a481ed115609fc5998749152a182c4608b51019e189c3db83f70ebe170c89684f116bd23065a08b6b0a8e15fc5b284ed07f22302455c25916d62d049298b7111562a541b08457166522ae12c922116922dbc5b5925316e2151c5b286d30c0a1d1c5ac8b410a520e1437f88a911561fd440084fb22b642d45998497074a06cc2855233a4422d2412c81ad08e62dbc5b58b4103e213ec2bf522184b215445b5521d84fe463690e8b328d9b0fa40ab444989623dca12cc44904b246345b5425984b22dac96f8b4084b309645b786cd16813bc62fd87b6930f16e41f046cda5122daa12ccef11692261c9708b3303ce2dc494187f90f8e1d241b18529089206b41c2846d0c0a2dac5a08b51256e07ec36686d50da62c9c5b2817d067e08dc038815f0122096454a4ef1930e4b8459981e716e20d8c9618b6a889311247788b6b23c22d028b0c6df24f13bc622481ad121e3bc45a4923316d53bc62a78b6a8893243c9708b33130e0e145b88363246a11245a4809d0a7a02ec7784449921e48d45b5844916de1d7c93b4449a46a261c9708b3303ce4a0c3ff87a50fea06b42388b5108920244920836303ce45840c992c502d24acc9108b268893261c92081ad08e22d4491a898725c22ccc0f392830ffe1fd48b08448a46b2dac4c392e11666079c94187ff0f4a1fd41b181ad246a2d24919c47324662dba57cc7a10325115e27d915a835b468c0d6845703da2be48728100964304e40ac4af9835a115c0f6838503a2069a414c17d0679115e5b58b210eaa06b422b80fd250244b222bca9525ae2d244c380a1164206b41c28eeb06be0d4c5998b2703f21d5c8e782790dc22be45b5915b0afa15145b28153035a0e14080815f018207445a8833f08ae08dc41487d325214b7e3aa9230a5af06b459092ad16d54a7612582470bf64a72951c2070412004c8b24b21930e2dc45908b4916e20e1454a836b0c1642aa590cb21130e0e1454a836b25ad2c864c392a30a520e140f38b6b1666150c8c9915b16ca2c845ac52a38a52261c0d68b6b0a862d943698a9506d64b0c599827904fe2be49518b6ea5874a0c3ff87f50f4a48d2951c6070e8e21fc45752a18dba09320d6d2c3035a208e9298b6a888308dc19f41ada5862a541c28b7125ce2ccc1b08b6b03e206b42be875f25be2dba0d6cb7125ce2ccc48781e9152a0d843a481ad01224a840628b5125462be47e38b6b07ee0e943ff8823258614a42a88441169106b654a8b7125ce2ccc1b0890f25860e147758b6b013e06b45a452e7a3464b0c0f78b71152a243c1c28b6b0ec615f42a88b49013e3bac1aa8b2702e2069a961ca95121e0e144c3809b25862dc49708b3306be3bac05d8b6b0a9e1c32972c5290eaa49da971c54f0af94b0e54a890f130e026c9618b3325c32dac940915aa5bf181c855522383e2154495d51bd88fa141a0d6c1f1070a15440d691bd02e62c9c5b2834b2446429a96ec3a503264b6e3d287fea5b3031407752c3921e079494187ff0f4a1e441b192c301de41ac57c80c50a7a14d45a88b4924ea2d9296bd241214d494e3aa9252a5ab04ec26f52d38b36179295ec16725794b460b6816f00414af61ab92bca56705840b492b2a59f078416e8276904f212441351bf82e246fa22cc3c708b121e6308878910f14ad63a483612569115e1fc862108ad4b3632e8740a597188412f52c9805a0292963c0c30c3a4642962c1670692064a941c36325054b0e06180eea58308dc8c752bf82ce4af636a8322a5771d7c2be51078ade441a95cc749256f0e9437f888d0ff14ad60f4809f25414ace2928b64a56313c40ae52af82e649e2956c7550a9e495a955c1d702a9143636c83f90a194aa687782e88f271e4c07752a78dd6149a952c13905cd4a8e06192a1874a4994077529fa4b6191294ec17d0a494a6e3d087aaa5331e9c455529782d6) (ReplayFast.packedGroup 6 0x482c0258d5b22f207fc2ce87b0a7b3380424c8dc9084e17b42b78571005245244029115080211446dc920b1ab607fc01e876687f74f5c24c8dc90ad615c41fd8c64a7af12c469953d18ada15ac6474df9a2ae202a67fc429078920de2ca82a8887f094c21f44998ade15b424c8de70ae220dc20d801d091920de24c8de70b2e475a24cc5710ada20dc67f911f088637e424c872b0e661c1470086f7279715ac64d4df18e661cac3824837906e34ca6d5c56d0ae2366604685fb083520de70088371adb00ac085849f024644d440588a2906f06246fc8181278a076c0e684a127ae20dc6f88157096a36e49e5804b00de45e46ec858b08624f44157820e906f06246fc81810ad615b42ac81871b5610746ec93d1227e0ae415b880f1b3236043c4815319c6216441b8d6ca7af15ac2b693d58dde156a9e9c01901694f462b7856d005e44fc407880b0f3621ec093867b0206042c32884931bcd4f3e1928382a79b15bc2b693c0a79715bc2b6857107b60f742c9801908354f2621d83c4a41f483c33d52cb818e4b2a9e3c3e7277d210e4218806a78b4f1439e872b0c9d4f169e293c70ad615bc2b88c6d18a211b46ec53c78ad615bc65453c59bb210742b5856f0ae231b465484711842252c0388ce307e2482c6ad803d229d4f0e0c08122a7830eec8a84cf7858a0822677ccf7241633ba9dfc04b07b94ef6038828aa7771bac0be833ea56f1d2436992b6a43f015490f53b986ea47429dbc7590d911b2e3a986ca8f2b042432b82b7024e1e5414a53b584b2172a928c1c524a14ece18d824ca763010c10b53af8d7e17929d6c5b107bd1e1e89a8786a7570aac9d4c597049920de19291ba8fb720dc3ed53a78eb21b049d2c7370c9d4e8e15d818722794e8636f851ea73f098c125859304454e762fd8418a737098c111539980f210b405153978026092a9cac151029607829c9c55702e6158299bc5ed0c7a4cda9c4c0790bda4e229c8c5a3007e0f32682c5a31a094e3e15d9163030e223c8d3913ca36f17bc12991b6a71b0b4c112538b8dc21c1a5b5c5a516d54e262168400a6cb181460c4839a6ca20e29c3c43d07814e16045808d067d4a4634c9290a7070f6c1f1804b07e94e0614a876b26ff0d5c33d537da5061dcc3fb52dd83ce4b723f7c6b1112e1fba9bdc1130cb2121a9bcc4270bda18429bbc00d05294dd61a58a8ca6e7200444f531588864c523eec2950fba1eba9b8c74d074d4dbe1b18aaea6db203c3cd81228f33042401787988eef1ddc407536b86ae2e7a9b4d13f26cf203c9b2c79b024d4d8e00a801d01714d862f7860ea6bf006405c535d8b2a163c2f2535b802a007405b5359878a45d43075163894219548b153578d5619e2881c39b072a0a2221fc5ef087d341601f910292db1cfc396896d1a094d562d193538c7a172a9a8c05f2217472c2e5510388a20f3287cc45121f2442c881534f8b46172a9a6d10b08014d2e3278288a69319ac1e1534780520f0c335805ea68b12cc8e6481990321eb29a1c22f00524d06407878100c14cfe008820a971f0bd45c7533d8a1e122a99dc4b124294ce603b80a2a66f108c30753358bde1ec24b6d32712d94cce2f88400a65f0adc9975331a20a205a997c6571a894cb6605846f12514cae2de8055044d4c9e1cc839b23894c962ee86c0a63f006405b52dba5b606421e4c5a307914c562878e60a627131c986c04b07c1356603d85f108052ef61a483631779352628785569a8b1aa425486789a7b0d5c5524d0587360e5498a4ba383b2072c0aa47d3823a198c15647238fa61c8a4b6d32b12d92bfe1cb839b263d25b69968d45072e1cb439d839b072a35244b68d051ab21b0c3558ba315fe08e469e8d5d8492091c6a0c58d0026082a682d32d03b2072c676d31321ed25b6676930d12da341401582c31a824cb46a282af09624c9a6a4cced261a25b4682802b058635049968d45055e0e546a49327264a27c26a4c4b11a0925b66768d491aba4cb46a281cb03a60e641ca8d05034e061c4b6896f05ea25626aec2551ab94cb698682c5058235246a08d05265633b40c384b10ed644d440588a31ab94cae39f872d07360e54994c86926294c9e32b81090f320bdc99153258cae04243cc82f92647049c9078678a64301dc05247e78fce4aca98fc081048d4c762d1931b807e0f3a98cc4c707ca4c462d883e0a61f19640898484a61b4c346a0930f1a0a4c4401784b12632195c3ccc2930f321f6a98cd30d056e350298bc6570cf14c563278282a6230e5c1cc810302120a946a0530fa6224c3c396873b1a0a12c498a93170d8213fc59c531783b2072c35f859b24c6055a98ad31103b21cb40e5873b0d86166c107931380660552988d30f07320e540d683191a8a0bdc17c8a0aa61f4c346a082b71a094c361cb839926170a9c152858f002a083a984c39907364c1e024821ea60b0e3c36a885ea60730bc605847112514b3633092cca60302740f28192a5ff1d7c92b52fd83f615fa97dd21d08354be60e78526a5ef04ec0ab52f5810e01f422352f3807a00a403092f18cd60efa977c17d0dd6148a976c75b0d894bae06480cb00414ba60b7816d25cf01b40338020a5c707dc970c75525c522b64569265a4ca0e9a96bc6d506414b0e0fe8890a57f07ec89652b38d0e04c416852af86d608e495f529d8fc6)))) (q (q (ReplayFast.packedGroup 6 0x12046a88d0719c6355432a91e9057214146a386ef19de19d46a7815319a6357c2c384270bda171c30645058902354432a84b10b7e34841e188051062341c243880f0f3615ac2b68cef1a9e14146ab93c30ab533be25885bf1a420f0c40282cd1b5634fc99a8d5e890315bc2b683bb22a2350c68384b10901338e2df88cb0b7e348467180390ade12c41e1880b10f633bc6a884b5182533be2b7856d19dd341e2b7856d021604246a893c11a8533be1dd9151265e350a671c03909c20f1c2df83ec99b3009c2c34cc78e0e156a509c2bb142500e62df88cb0962343466c88a1101e1e6c01c8d4d0b7e232c6d8802723ba47a409182af056e338c8d182d31ffe33bc10681891b6a098c9f08d64807334cc69d85bf119612841db8d9d1a6634ec2b8856f2416343466c85bf1196009c01c822f1a0e331c8bc858b0f8233bc450880f0f364e8c67b8d4a998f343466c85bf1196009c166856d0ae2004400c8fff198e163420d8d4f114217b440287b10406338c1608206998f3ffc3e0820f19de0b149c78d4a80730edc6ce85bf119636c46868cd9004e331c2b191a70d521a7c4508805101e20c43cd8781090a121c09181690071469e6868cd9059a1734435880d11413ffe2b7857127b936c608581091b6234ec3318ce29a9715bc2b88d4a9b6718f46de4db18ade15b4081810b092634ea6cec56f0ada195432b8d3b22a2338a686cd0d0b1634a6019820a9a1b16fc6948ce3279a343469d8d0711960ae43558655021600bc24f93229b2b128433c4d81893e33fa694c47f1a9a01240ed8739051a34a417382249aef1f5410187b1052a17ac9d94d2988fe35348ec8d29056e0a340a98307241236cc35481ac999300c407d8072859b16742d285a31992336423f82cd1a51343623f91a6859b16942d18cc919b20b34157859d24c6163c15c82b71a0e338c6a682d30552006c9c64cc98b7e232c2d185a519920b34157859d056e338c6868011040d34368bc938d1a99338e2b785711b2900e6032806103ca00ec01c8ce30985332602c91dc9427062c37d8d80859b34a425882cc90c3006c11242cd9a5200bc2d185a51b6236cc68685a10b3e160c2ce921b07861a8c2e2880f0f020b346a6917923ae00dc0308cd8859b00bc1e1880b10f619ec1768cc70ade158c2b8920b142621843f192151aee0b3416082d31411284e2b8856f241615b436986f314260b146ce4cc78ade15c4664920b198d36c62df8db11ffe232a8d3cd4d00924e327ffc6a90b063ffa6a5cd9d2416352a6f3c80922d618326d8c5bf0952232a6cacd772416350a686c1db039a34340ac4d3b8ade15c46a8920b1b6134a62df88ca9a1b477468693cd0b46475c6d893c5093e34a408585a51a0e049c8d3888f0b064d5a694c5bf1a4300bc4654d0d83b61ce417385a30b4a16748ee91d723b2353266cc56f0ae233649058cd29a0f15bc2b88d8d2416351a677c56f0ae233ba65dd0f30ef1234e040824a919b15b42b880830835232e69d857127da15b4469911f1a4217b469483fb278a109c68388cd27a2232c6ca48cd8ae24fb42b688d3223e34842138d070bda34a465d83fb278a00d4399872b0c6e36549e38d190e0e2332683c57127da15b4469911f1a4217b46948cbb07f64f1401a87330e56341c31b85c9278e219c68c87070f62233637c88cc9a0f15c42b6911f1a4217b49e293d11196208c2e448d39a520fec9e293ed1a1a1cf4395841d0886348469d864f1a4a17b431e88d310b636546f348d38ade15c40ff88d31a0e11449904d9590ba1eb48b5880d0c1a19b41de4d298ade15b432a86571a524f046874cbb87f64f149f68d0d0e7a1cac39c85711a221b0c3558cbb083a110c6908d3b0c9e349431e935318fe33442288d9523ae347265dcd110d5615ac2b68571223e348465d81a50ab132ee69d87330e5615b42b88d190e0e1be46418cbb07f2317a6cac72b0e721b0c9f6803507f615bc2b88d9527de0fb49029382a7df15ac6185353845e452412c9352a7db10fc67553e9892e322a99ac201266934366978d3b0dee1ccc39587051a194f1e16282069a1b34ec1fd873d0e5615ac3278d250c7a32fa21fd3c71a7610fc6d593e91a1910fe9e38dab1a1a34ec21f8d2ea7d714d464753e9887a00b41e093e18bde094c03b843d005a4f829f3c259078110fe255843f22ea228a9f2c11305294dfe2288db8869f0d3c9bf53e18ad615b49f053e39bce201a9f0c80f10121e248b580a50c224f560c093d4a7bf169401e822d042d4f766de920b1abd4f6e2238c58a7b30ea414553d780660a2c1bc8206a78f4f1c69d53d18c7a34929e3cd2107f610a4048873d0e5615ac3278d25088e18f462c53c58ade15c42d285a31a0e4c869058d1c9b2b1aac3548d94a3af15bc2b893c69b6715bc2b88d55241636ca700cd57241636d26f3d0fd0b91170e99085c30789376644b88609b93110c88f4db9808616ac1e64d818caa483c89e4d338ade15b424691d7003616548bc476d8eda207c9c44ce3907a1e72419c4270bda20cc882881f1016100c00183c489331634126447f809645e21fdc56f0ada37649eb93d107f611fc6f383bb22a212346c08d330206120615b91e888ff380424c8dc9084e4f14240847f27b2338c6dc8805077936e670084991b92109c2f6856f0ae2445420084511b72) (ReplayFast.packedGroup 6 0x537e1a98b9ca9bb1cfc39e90e7a1921232385c7310e521c2a4d9d0e7185d19d639f873d0fe514361cf87ff0fee1e9428687eb0e9a26cc96e867502d22eb27cac49d1f29536e162943aa9b308e458154d78e9e0e9a322c74f0c894a663a78640a4d71ca439b86c2a40b1d3c320925b24d546fe8fd920523a1432e0e381d7020126ce4d9899512fa46fc4b844bf8d0612fa850c42f083e42825e2cbc506960d8c4cd4bc5978a0d244f34bc18da605a429a850a93c34a6437f450d8fea1e945e089cf133a271c28689e097832f040c94f039e0610ec86554d58a9e11326c9cd93252108660218218816f00c405b54d388de31e2a68c4f102b1533e354907ea0f741ec35590d2a99b047424854a1852e528419e54cb8d0a0bdc1d1531f80224c7a9f2c65727c95166398873728b1532684a843d1dc52e864d38ba106ae2fe2a63c34b132953162da83e2a987033c23254c18e9a2fd21d1c74d0745015e0658056a97f0144a524b958d061a145ca54bd803a0aaaa5dc5b507b518d62c58634a9731d34a5bc74f186952d65fa8be108da2f6231ac58d0c692f060b48167178152ce29e853518ad529639f87310e7a1ca4a5254b18be6105aa44c74d2911526603f807d03c120d639f873d2932484441a54af809e0f7aa56c5f5049552ae1478b48a9530fc41fa84f507c5529e04481e0a94b475411354a385860d02a50c1cf05cd527e0088019017952762a992fea93702ec78854998bea0922a4bc83f0ffd525601a912ea80b0dcc14f9404a0d70d6c8355383a7060fb2a49c4fd25f952461a289eea91f16b42f1546d860e51b2a46c16106811c2e2a9837f0e15522e2ca85970c6952262b4850d0db22192a43c1c709b520a614f882882830b9c172814104454e369c6833ca40b05e4125479da40a1e72151c7310e6e0a8c17581cf068152160b88373052e0cf2a41c5f511a55206398872906fe1c1a432c84910c951fe2d685e0a8fb16b42ef4d478c5e351aa3dc29f067925be1b4896ea8f305f41c3547787760edc26b54758776198c2cc547380220064a38c19b017951be17b9408a8db0a6c952546b8e521cdc18486c4a8d31b640b5850aa8cf1ca439b83150d8551960b981a8a8c7036c0f054618ce219bc534545f84263c9aa2ed1cd0a4d516e61c8c1d0ce22d0a62fcc5f0ce22d2aa2cc527039e137a94cd2990321515e33981aca8ab19bc3368a1096170d8c4bb4b07960e11bc5855453813a25c2a28c29722a9513e0fe92e0a89b0deca1d544b82621302a24c30d0d85511e3558f0ea88b0a5c9dc525f86a6497aa21d20b07e1472e01f91cb269d334e29484448b2316446695441884e0f12a1fc17d02ea12429d8c14505d14ace2d593b0a26744cc959541d82325072441c1e706c6220aa1ec8490ff11fce8648490836705a43f98b5e832f1afc2f34195832a06cc0cb543b8e621ca438352058fc64812a1cd42500aa18cc6ce42598b9a09641de543789620b2ca1ac6570f3150ce18b85e6a83701fca0d5431808e137aa17c2c521c950b66248607189950ae3038609180950a62a48704a84f05f41a0542580aa088a887c5a527be443c2e543a38746508e9b986b0a84305f40b98388a83f014c26783e0a83b0c9c15553d380224f4aa0dc199016950662139148a82f01fc0cc80bca82b13c43e75413900a444c1e7541189621e520dac893113e1f8440082d1036a0e8aa07c32b049950360d280baa397472c02f4a9195222b8c3378ae0a817007405a54098d0a1ac2335c0290cd5501e8ff913ea75b0fa402593ac8cd7017c3359148a80b05c419e5403888642326eccdd90d615006406914884e309c431a4aa5954a0d741a28aae954b2a941a88abaa7ff020405c4af58ce619c457a53fd822a0aa29fdc33f246a05e405e53f9805200f49ef8cbb00bd4fde01880b8a7eb07b40d353f3805e12c432b921aa7e309749ef511180960f7a433c5a50b96219c43590f3101a44441e053ef8cae042414a53eda76a0f029f0ca3f06d625729eec10905254f4600c824aa71b02241254a138b1e162c169938d00360ab2456c1e91159126e24d8a129b0300bc6c051638576458a5a0c6eb168149ce1aa9272a49f07c492748b7856e22da45ac39b11694f2625283c29aa304646a84cff805a33fa365c3970d954e8e01593a2a78b00b49e4450d82d61432924c52f249122ce29788b2a65f094c99753c386be49b25b5c22d16d549a60f89268a507079c94151618a924582958c1f7256122460fc8890a76700cc87b51c3819e461a6adc757238512062408d5aa7370e0c9a9c38b02e20d02997c0770bde08ea990c50f08312d6634c8b58a58b16b42d78740a42b16cc9cd52058d0a0b3a8d3c547070945e621383bca2a3014c1ee4fff839e071c0d44db58be6106a6d8c54b092136762da83de9afb013c0f04d6583da032c0f04d5f895612c47d04d558b4a085a6a8c1d503a6353e96682aa9a9b10e421390a09a97159c6554d478c561662599c543080a2ccc6a1c57d038a07242928d3f8e621eda69dc6070e8e1912699c08b0a2e1062690c0810499343639487310e09341e0f988a725ce2a562b68a9499df07b4058815e99c707bc1da4cd396f6055233ac1e725890a4e32b82928b0f042c0848d7c8a0b0c2c0ac44818b7e232c25880390b7e34841e1880922d6202c43d880f0f02)) (q (ReplayFast.packedGroup 6 0x19c43368b42aa4b2ac41808acaaa030f6ca5d94618b721d02391d4610e4553763ad84fd0af51c8e0d68a670ce629fa0f8d4dd0aa207c43919525019a0404a8092e9035154962a892c324460a2aa91d1bb04ed224602783dc8e471544911872311220a0aa90c1e907491c8e91182848c4315a41c986210e460982a8dd26501dd545609c8154aa030ee4222412b8c3604aaa7cc073008a012c23454dda44602c42a892c305154dd61f0804f0f6d2a2e5459375152d536e0258072a847508c1d341b383ca0dac04d81b2a98317dc209546d86f20c4467154398e621c9432754318ba6176405f54258bae174405f529f83ee13f45e2c75b225904ae3a7929f07410496095800502492e865e28ba0a80b30cc5e7836313694f260f992e9034d4e3e015938e84e317d413853c38e965302414c6eb10514ec601493c8a59f1a4ca3652ad8dca50128c6c69927613fee2de942497330ddc8c647dd84061f725c4c39b259d21e602594308b231644618480394c62e645f5450d8a1a019c036950129b621e4a76950f235a037439b9139143a2e0c4014b758c66189c1414879aa1e50e443c864b278521e6a1c87290a1a495c2a2950f255a03fc07b80fb29b646b437780dd0e7e1cf439b926b029201b403384f103c244e4a6e8a1d0416162c2c6943b261a0dd45ba808b011221e25bac419049a21e68398879144328845c48b7517b52e2617a8301171121e683988792a3654847fd863d2a2950e628693b30e6e536c28680fb01fe1cfc07b873d02920784036950f24d63434105801725d2341c2c78559088e19d4a85862c96eb0be45ba4879a0e621e4a8d4b83a9f22dce5c182f906022dca2dbc5b728712e0e5c182f517a5200ea8e86ef055e43dc105858d2876007c1ba95231006099c1244803aa4221e431e8803100e202487e916b0c1a160435485c89007460c401802d1d25548e7b49295243141ce8398f0788623c1a43ccedd10f23ff2a90cee310f24002a8ed51d086210f476e551f84a63ff2a8ed08108663b92a8dd00320de3da4844909520ee08042d1913f0caa17c48ff55198c1a545e8ba83bcaa2b11e4306882d10e1538621d842f1db916462c88c1695072a7c1098a82a4bb110c92e4ab38be6104a4b9cab329c225ca783c433083e3c1aa89c6a9243154460a381e0aa1f01c4286550d87a22d62a85c5b508ba4442a84c04928bd541e29f885390a62022a82c533191d540e045851b02fd486601784b1243219f2a80c0fb0a1b1434a6d94ffa19647f2511c2f7144553f60fd815e96f32de45ccc2f506022e62a7dc5b70441496e92d94d6a9f328d452782f7143d53de17482ac84e316dc13845ad8b5a53d62cd85e29ff717b42f78ffaa9e7392c1158e32a9e338641158e04a9df27c44ff82f713d9288652b8a3705ee288271ed4eb1d1608ac71e54eb845e08a47f554e99cce3f2c5ca9094a9cb166ca3f4f01886e108c78051b190b246c499752999cae3f041169062a4b7496c94c5481819a04025bccbf705f22de2512ca3b144a0bdc53b533380f64cca555cab512ea0d2455551ad83f20dec8e74bcb808646b25becb7b23f914362868bcb01ea03f439887370e7e1cf48d283f10c4a189c39494810e0e1c141ba8b7c9ec312747b04a9986020be454c54738216127c8f44bcb97961f0273ece7d083e10c47404fe1883e3f82a2fc5b7044544e62db9138a89b00a490d4bcb8e521cc4382944d050618cc2c580fd01ea50ec1ba94810a1a21a41f88b7d96fa52a25cac22d27f12df639f873d0032006c029949f03c215240bf4afb8962127471549b3845a26be218866a92fb002c8f448878caa19ea385c301074516462718c208a1b03f428680a9015e1642316d2d50a0116463e094db0b21143639b862d0e621cfc39e91a50a1a50ec16287290d8603f4965450d8c5a09f413f87310e6e1cfc39e91a501fa03d4a4e92ff0a521514a1d850d058a49aa286d43b06ea0d0c312949f0446189c39b80910e161f0416282c30b1e050433a88870a1a2bec5e6945f16e514360f3850d06020bd45c14887936225f4a2f898c8e17293c51a895f29d628aa322c34929d118c64d98bfe8c5b18b4a1d82c502b518b63228d5b050618b43188633211a03f407a87290e6e1c2ca4488690d851c2e39f873d1a1a51cc18a814b0a020784a72819b0ab1191607e87290c2a1c2c95f857d09c214a42a2888704f218b4319826b1cc250ec1a183750c8a13c427e85e729b647f409c8b95135e2df42368e7d174f2e9c11782291fc92e9e83f822d1f892df66018b7d135a2f242e394e68c8b290452689f30c1219125bfd07f1f8a08b472e49af979626bc6078b7f174e079c2e3834929952e565ca8bd0a78713f42f348879ab60a0a322ca35149a290c52089f308da191444388012786292c929895ea8e71cfc39e941f1b3a51cc0f04b0196fa2ff4a2f8b00a9db1ca439b86c490f300b443c54cd805e12c490d548983e64b2a606c663299921e62f7825300ee21e40514baf807e00f47ed4b95871a30d45ca8c0d180230a4a448bae932b26544d08ab106a62e6a0aec4f502b926564ca835f06922a9a4cac971068e2652a75c74d29d3059c96e54e783ce532aa72c73f220e144ca2c52cb82aa056c09d8500975b05a40b38bac8fe31fc43e892caa9c73c44855824f203953861a4835f1551) (q (ReplayFast.packedGroup 6 0x205c66b8c7d0dbe206c2f34cd7880a15a43368c6497e71d548a2470b99ae13c42b28c8f0aca346c65b867116c619b465c881709c20f246ad870b17e51c7e06784688e17159438f81b90e1a0d0c3858a709a3713dc66b4cdd895637da66bc5670aca335c6528c850aca159c651866d25c6329a66bc5650ace328c27c8c1e99974a7c6524c0998c231bc3368c70902f30241e48ccb0a1e36dc1f5947d0ad2159c40b8cdd1b5e00a401f83cb222620148c18de8902f0f246048ccb0a1e51f46db83eb19ae379440b9105093a120a66bcd1b19ad37962b485670796000491c4db7a8fa15a42b38db71bca127491c848300024cc41e5547d87ce0f946708de51a3700a491c4ccb9812346c2b2856709f6328a604cd1b0aca159c6618c09183d330e2b38c209813346c2b485671812346c661850f07fe332c28a85730a8a5644313929f28f956462b1856708d207743a086b31826563e6128ccf8cda308a4a7c94f0cda2532665c3c90ace379424e8c129987346c2b3958f1842145c28a850f1a360f242b185750ae6564422f845d199e507c98681e1199600a46614ccf8ac616c42dc8ccf0e8156462b183db2a0216c4667558f9a364c862b28567183d36eeace8c269a37346c2b284f109ea309a698cc151a5730b43368c2a9a4f323c2768c149a3713c468d4ccba472332a68fc805106212c42418de89a37143c67484f5182d34066328ce9896212746934c77a58a1662620c5af0d22166261fcc410cda30fa63acc750cda31da627c49d1bc90f261e48d00905b131c28793210b2e122a23ac2631ff50f2631e85bf0862564c23a9591105620b48898807079244fc8c1802d19d2347c69583bd093a12ac8a48d1b189e378466e84431a61313e1de84ab227e131c69685650ace110c2878c4e9a0334046dd84b11a7136ee20e95911be6159c1de8805222620c41e484831b7637a4263958f2b2a150c643558f8aca159c6424dcb806a02d2417c82f102934062b285671a0210cc01695912b3e48e41e08df31b9637a4402958f222637ec1e4850f1b76131c6274d0187fe1f04680558fab22159429484ab077a563cacb84891889567e016957d229a0f02989c3e7262556762b485650ace328c1e88c72ab370ae49ab44758ad2108c1fe8475103b20b440e55998eb2193aa85c75f0c9d15462b2854b0aa2309a8aec25522b934c61f38bff1802542c2b9864e89cb060409243ff8b1e34c41ff84e5005e34b421784ab2b220ef440295971062120a272c58f24721394acb83c1230610bc6fd5597900a201c889882d0792564c6fd8de91b7610bc2558df3098e122cacac5690ace563c222840518c1564e2b484310c7a11d2272c567094a1aa427283c2ab1f159c62143ff9a62163c2b483ff086600b4ac89239078220144039113222a20b41e4957d08ea18f46f48dbb1b9637ccac5c50f2b0b131c24543ff87fe127491c8483005e441440583bd086234e21ffcd312b1e14a42c683ff0862107cac243ff8a52163c2b4856707fe0f24ac8958b096244fc403882d08ea18f46f48df31b76131c2458c870a86310aac8c567094a1aa41de84e5908613921ffc58d0ad2159440a9113105e207c4028475078218f400183ff2b09562e2b4958b08ea18f469c558b8b1a15a42b2882b105a445440383c100060ffcac5558f8ad23404218863d08ea20b4403913f19d15636276915aaafb15a42b2957cab17347c98a8d26ab0f143c6e3841f2292201488a83fd1bfd34c6ac3859b2b1612c4698558b88620ef4402880b222a20c442a83fd090614fc6e38de51bee143c2b485650ace30546318c85191e0f4427683ecab13042416582928a7f159429f5239893a48e2ac3c59b1bfd48e61e19239090556166fd8d011b964c546f444838aca159c32a8482ab07020c01055818aca159c24e86552b020f1229fc6f70a7d346e2588d1aab0348e4241557f80fa020c3db43fd8ad215942f683fc879315a42b383c8aafb01e41ff557b8ebe45f2abcc02926834d041e055778bda100a9a1c03d268555d627b8064aae711c45a75571949e01c447b479d820e0414084879caadf00cc0248072a65b4cb45ff556d8a8a4b0aab5c3990d1e1d029cec08d2739558e02a9562aad307dc2bc556786fe1c32ab2c5d70ba21662251c4a3044d514e04f9452aac716f41ef55618d2a13725b2c32d16c9557e2c9858d0bc9557696682a68fdb059c95e87ed2601516ea2d9457167219bc60d44259f4610947c354578cda515aaadc65f0cb61d02aaccc4d168a19bc6255557858a44c2aaac5b3044911e623c9553905e2022aa8c1e506d6026c0c9554f8cae044c14987db0909553673086e90bf60cfaaa5c1e906c20e92aa4c5dd0c9d551e19e811f0dd61b94245523f818e48faaa2c213113115ee0fb875522aa13c489d857b0a8a3032aa1c7a10ff20e7aaa0c68b0d121662a9fc75d062654c2078c1e901e1420e24e9082a5db1a3c18792ecaa7b0c3c50e553b8d1a54e61e8916d2a6f075c23455358bba4eda078d26501e154ce06c86332a463f1aa98c37919c554be2ea85db017d54b63a88704aa570f4490e471d8e3a191aa94d3b30201214e31387530c9e4ecc06786270ea607b408080ad21ee193a032c68d09b9018e032800100c51506257913f10a61502907c76b0cae483aa93c3732469170e21e85c29687) (ReplayFast.packedGroup 6 0x2fcc6048627183e0c8e34e866d129e11cc658430d82860ee41ff871b037e159c1db84d1091213747e3881b077622ac1e883d316321b8c36687b70e52189c654830d195619b43388cad16ba543c2b1847318a215249378709177e0d0c1918ae4861b0f442b387290e6e13747e38b190d8a29ac7fd8f2904262e4c1868b748d9b0ee41db81d70392122445583c90d9a205a455c4d10772050c24484dd1f8e0f2440b83b70ace0fbc23184650e6e189c0eb916d11562c64656866d0ce6352c5ae946b14d648f446a8b92903733a4244c4d1076e159c40d848909a20ee42b388d0891313440a183b907fe159c1dd848909a20edc2b3881a8913122464348d19846321a40dc3d1190d158e2b3894b07a212262448c208aa305dc01044dd894a12742558ddf0a1e37b2268c5690772137463284d118fa19b43398c7b169e134e18a815a89a30ee42b483ff028613741db83f507de16c42b38c6d11a2206c244859909a2134c2b18551187a055c0e581f3127a1dc42398c78903715a468044dd87920ee42b48c65102e4eb467483b700de15a4632856718da04ec1ff83b902860edc1f685670ad231b446884dd00ca1c9c3978737188231ec3368c7d0aa230f440d850f0a9a01c4783912f0bf9206e2b48c7b0cda1c1463e45518816206a1dbc5691816050c1dc83ff0ac61c541db83bb1986122460b8d47184213441ec86e30b32103c7e387b7160a07440ee80cf0a4a1d044948c4f185e11cc5ff855122c230cc3368c310eba2f3ca0295210fee17f43e692c0989f158c3b88759186619b46184c219a8e118c234840f03ae55842cc46918c4e523a1dbc567076e308226dc1cf03ae34fc29343b782860ee461183b70e6e1cc422e92f909b50ede09d83b918460f641db814307fe136c39786910a3e1edc20785988a3f074422f852682870ee42b485650ace050c28f8ca318e636ec611c4d909ae075c39b846892a307b40af451f8aca159c28f8ccb0ace15944a8851f196a329a28fc95102860ee41e483ff0a3e308c34a8c7507a20f6462785df121f07dc2bf4695978a1a34a43451f8a3e0ee40a184db038e2f1426b89510aca243c1e88d308a3f0ee42b485650e4e1cdc89681c90a3e1edc631451f8772050c393912d038e13641db857724021a54346869112a20ffc487851f0abd25461dc8c26828715942b3814312a231dc65292df194d32960a185670aca31dc4a892310eb6329465ac66d190931de1dc814312a2308c1e88c77253e243a63bc3b90286309e3aa922e984707dc5e2912d0e4e1ca43aa84dd2a6e243a5cbc3d30c5e11a24a8c5650772050c917875b12a12c6e2ef881692a31d54698490f8ad2159463a8c62828715940a18c26902f12946f741438aca323c2b2856918e6567490e8b1b0772159c6518b59172e0ffc0a18c57102e32d42398951019e11a439b84dd297e29c410984a51aa5205eace85690aca31cc2b38ca30c4e461c231953b03ae021c20c8cb722da17dc33686710e4e32e45b191eb0e0e0dfc2ac41438aca15a4639959d243a2c6c2b38ca316b22e5c1dd881703ae050c23494a514e223561098f28902f55848b687370d22118c28fc4070b310ee62b485650ace0ee4487851f194631cc7e38817098e118ca6186270509205e1dc890f0ad2159428f8c730ace328c6dd846308ca1cdc0eb84de8a3f0ee41e48c770a3e205ca3e846308ca1cc4461c1d10a4d205e63b83b91186118c1dc8c7711860eec48783ff0c4e205c66688ab8ace22ac65448c38a3e23541e483e507ce338425595871bed22ae2b394c31156252c2a4847318a1205e28f8c7711aa243c1ff8567102e32b433684ff1a95205e1dd8ccc8a3f31dc1dc890f0a3e205c1dd83ff199a330a40dc5490889205e2b38463098e308228fcc77121e0ee41ff8cc3102e0edc40d8c770772243c461851f07920ffc3138c330a922ffca478c229187243c2b38c2111aa19b448784f7186122ae23184650e6222aa28fc51f0a421cc44614cd782fa4a9a63bc569121e159c63684f50ad2302a46ac3ff0772243c63b8c170ad215946328c8f11aa0f4440d9459199b12246a34c77921e159c643490fa53e13ec4874c098ad2159c6044c23883e371a60fc93f08e63222487c4f10ace243c99085451826308c3368c1e9847159c6114c1f8ace30925f9cc5318aa19b4621490f89e215942b38c1f07722fcc4878d4297e713c42b4856718c215a42b38c6f0cda2fcc6384c758ad2159463a481b88c61edc26383d903a21b8c2934817a8b2118a371c6e30dce1662385c6270f6d0ee638584f110360ee440b8c47096212ac696481b885e205c40d470b8772205c2b3870b18a210bc40dc4311bf51c2e2b384fb182613ec40b85670e16159c94f8c228e1719b40fb857d0eaa30921dcc5690ace0ee43858405102e206c6378c6d17e631c43368c609037159c2b4929f18d90ee638584050ad2206c63b84ef18d212ac40d85690e16101463b84ef09da31a466b840b102e0ffc2b18ccd093a37841dc875f0bcd31de66b881b0e161014205881707fe15a42b18c7b0d72319466e8ccd077212746f043b9877231da66ec5690e1610142558c6498ef14642448c7699af206c3858405102e0f2466b856909de3374634481b8e16101440b83c9103613c466bc56919ba319240dc4f50e1615a420284f10d3a))))) (q (q (q (ReplayFast.packedGroup 6 0x22926fbc47d289537ce91385a323fd37be3b0953096a30dcc5a84ded8e4a0ed25c9c363172537a60f581a71bcb073c0ac484390860efa6f1c5c7222d37863fb94d69bbf4b6ca90419183ce05a40c84dd781364b726e3c27d00e537160ea87409b771144656914d271136de0b883388abf335c2af4daf84a6183c8ba91489b4f1cbc39286c4843316ac10c4d97873a0a2a6c9c72f0e0d35fe3a580c508e2186c2e3923a9ad70df41864d578622464a6a9c371061935460e283b490af07bc1be91ce904f49f44138856984702746114d4d83ee53726a5c62708c51c3e06c870e9a8707ac0d54d3f8d1e0b9490681409a63197c2454d2f83de0de40d54d2d861e2c8268fc1eb2481346e0f594649a0314ec4e145198e8214646274cfdaaa611da3cacf210f2a3ee2197d421065e4662674d30d09e215fa672c2131f9133862588f8a99bf13c48ad4cdd8116106a5e2c1fb17893336a4c94629997143c2ad4cc3884e41c265bc7370e521b2265ac6ab21c11126252844899670e6c068808b03c132c63ab938a995f12c42528f9e995b10cc01683c0929b253478d894d08623c3a655c3e30b26106a654d5170c25329e2528ca589623e723edc7db05292f862378be0994711bc52d4b07819e032420b4907960e241a644c6570529320e01688ed8b4a4fb2475c8ed05ee23aa11ec31d26ee08f2640d155241531fe31394c498f3033c3854c778b6631d258ec2f9163931d609c912698e7479c0924c718a1e3032637c1f52a291ece374834086a30d4414787b3253a2d22636c03d18d92126424920a98db08a40304c5fa8a623ea62ac5f70a2a1062629c08d0bf6092a627d55b0921310628a94c08e470abc3914c3f8d1e54f261dc4e30d6120861288611104246a2611c16706ae064a186c75d061930866c9915496532ca459a8347152d307e0818490981712ac9e242158faa07fc32b81090f621d9c10a8292981300bc9b34bf3a59a0ab25f2c1210f1a1e840c74be381424b725e5c65502164c8a0dbc269044503ce0f681aa81db03b40db80f28e3b1d2c3fd87fd112e220438e86b0977f072c0ec815697271d240b4853525b92c6e372947a963314a49614b058442087c2c993d08fe70364aad87f28fcb091c04294a68f7b1ef43f24b018cae0c741484add8a22122a554c4b11ec129ae5808a4094bf515450d49e1aab2515c62f49cf981a4a424a7d0a11a9a42aa4a6c433087a4362494c6ab1e35234639b950905d11b3621886cc919b233456c834b155123361b08347176d10b678a8f01218610b478548b98c12182c64f48ab8b2616342f04849a27628f241dc68f05cd206e14c82e2902f4b440d347878e7e077439681cb07360e54141864f10d254a4140471590d254a2384c5a50b951b364398433085e3c622bcc13907321d0450e82eb060e0cd46a845778bde18422b1c3bd242e4d5a2a8c78707f6232c2a88cdf21ca0abc6fe8715005e0f04366880b0ac621ec33d93570df2365ca178da68aa31c242a887871196009c2bc83fb1bae08b43e080390b1a15dc4668dc48e131e1c38a9149101e1e0446580270af201822a8cdd719fa039c0e6805903be04040ea87870352232c01385790aa20fec2b785710e2a45243358805101e08b43c48d570e12482c1f888b911ba025c3b347878b361c544348cfd005a08243c38d2e8e2b375c219871519f91f1610080770ecd1e1e36682af0aa24da2390c787024d1c6e0ff8bca8e2b15b42b8841d083e447c6e2470981464ce403c8d6b1b563712366c4b11a5d177e3e291488af315bc2b8803d007e38022bbc41f08a20f048c591008aa3042c08485508ac7195c32a85519afe4f346f144dd82161284243c655090d1346258849d1e9d05de0bb811e89133fec06c956288cf212441d43ff8b620f6a1ecc4f5235d05ee0bd855087a700c4ac143d182760f260f5815687770f4461143b98a8a49da191c17d0dd60cf2186c317037f07d41da41b997fe24a42398c2e82870c341dc922f061a0ee4ab483b902860c340df87550ebe456c1e487210ad206e42a1854707762f7c6358c67139630ec30283228777050c1868543037e1d543af875b0ad230fc1e983bb0c0a182456e43bb8ad20c343ad8755037e1d7c1e983b922b60f241dd8be51906297c39081b90602496a1ddc569061a1d6c3aa81bf0286150c61f875f07a6151c1dc915b07920eea1e9cc810cda31fa1ddc7210ad206e4336860517c6273c191c363240906fe1dc81bf06460ede39487272a710c8e1ff83b9028606fc3939477076e0c343af875b0bbe0c8a1dbc59507b23082191c3ff061a1d7c0a18b330eaa0f241dc81bf0e521d6c1918dff183a4d945fe432389ba118c1e883d9163506fe1868143077215a42b381bf06461ca43ad875f0eaa31bc6598caf1666314c2398605129a07ec23385790a1e37a49f48df286470ee4917830c837f0c340a183b90ad2159c1db81bf0cda0c8c2bb912d0a8a072463884dd0f6d0c8e0df866d076e0c340a183b90ad2159c3af875518e22ccc62a832309ba119a0dfc5690ace31840a1830d16660edc1dc915b07921c6c0df81b90e2a159c5f38c43245e1d7c3aa8c89191a11cc3028c13127e033c0fd846708d215e428785290a8e37fc6f989d107d20d8c67289e11a3e4ec21dbc69d061a050c1dc85670e5215dc95f85430a8a) (ReplayFast.packedGroup 6 0x15bc15993c126be232c15d8da5094219541fd82cd0902358c1008cd50f6220144518dac99ab17bc6d644818ada15bc15993c126be232c15d8dab1b3e01e40158da5055e360424090e519a912069af83fb1b8220142b6856f11920acc9e0935f11960aec6d2810b055e1d9c0ff848105a6098c10642b3856635d415d8d0e91934cc44648d8b05763442464d35f266215b42b782b31ade4f046c8849d1b3623241fd82cd0caa0abc8d08cf31146201499a8d61064a083c00980152755232699882b31ade366c2c683fb059a15b42b793c11b22195446588c9083a44fc40293351ac20c948a98d19803a0932464c2cd0caa15ac2b685710826363c2f68427227e201446487b085670abc68c82b32262232a68cc2b726623464688955711954cc6998935f855e44c29a1c01104454cc615c88ca8b87094c2e1530fa79a35ba979c2b72675483e0848c08a33f15bc2b885b107c545fe25a917f26624c3a639c02f18e504a60178129233e0efa8bfc4b50ed137c607385de9bd715ac5b44ddd8cae44b26c4c56f0ada36249e08dea9a3b19ec2c2917e99db0adc9074cd1a89626ea604cc09227d331611692f2971f0c045c744e5889a11140418810884351ac63241dba6864522074c0e90a5237c2074c0e90842076c9e544218ad615b48a284210a5a279a210c56d0ad645144ef41db81d215ac4ea856b0ada4faa074c0e91bb905ae062861b0c0e4642074c1db0ad615bc0e6947b09ca232c0748501062a33b2074c4e5198a232ca3d84ab26be0dcc1bc837f084214a40ea81cd035202c41a1856b0ade15b42b883eb07ca33446928d1d12862fac5dd8c65191e321c64d80e301d21d240b5952088b70abc092416b88a211540b5845b0fed13962729135101600bc2558421083a0efa272c4ab055e1392a3dd47b058a4d7a2c3c56f0ada040c2468586a8f707340ed8158a6bf14a40e681d50355378e341874b1bc5108629487330e561c142104ddd8a5207340ea91a303511086210856b0ada315c62e852d188d370601e803f007110ae008935e884351ec210843508563702210cdcd08423772a3dc56d0ae2447c21c843b1a0551de17482eb060e0aaa3f9c6330ae20e6c3f952578a8a495aa25d4c713414bb6343944a9aa30c146a894a105ce1c94976412b88da04aa8d6c313235951be044814d2a2151ae2388c96a8cb0e543b0955aa853195c37c85ef0cf6222488687d504792f2e15c8bca890b042c24f8484a25b12ac21c86f71bf20f12441c44328191b7e36f94288eb71a3436244f98a6a220a277c75b0f6e118c0e4912d09f213bc1f04c2383ca14f461150f58aee43d46ac47f184721fc4957546396f6055a916c54b02e648b26bec0531af951862ed85d50b3106ce29a81b296e302745b8545989fe54d2a2ad2d10351514e392873122c2193a916c1ed245950c60f591df034d509606b802096430c1c5905407815a4fd2a02c1eb039e069c9f4c0a7015a2dea441c169246e50f444153d19ff63f1cab1412788e223d2000c0010016049a40cc81907994c9636f8706836b1d3499282f70d0a06d29e4cc212ac64632509c2c11426083a2dac02700c1119e2da946087a7119c6fb4017802e0f4a371c0170dc505ee00b817a902f005c40b52d1802e4b429e2c0172a5d4ede00b9424a717005caa052a9802e4aa29bec01728614dde00b956496fb005c5be4d47802e351a683c0171a0d4b9e00b92e6a5d3005c97452eb802e4baa94dc017253546e600b91b8a3eb005c8fa40bf802e02fa877c01721dd2dee00b8b7a827f005c09f4021802e00822ccc0170b311b3e0fb86ce876f0edc918465f8cbe14442494d4d8a5235329b6c3e50bc54a9e31392a6a4b332b401692588e3b171c38e53698212195c3ee53678a1a4afa991d323088d4d962ee868d09e64eda6e2c1d31b892c0615a8b0098df099c41a42a182ea0a8256ec65f15b9206e1858c6e827b04f440d469589de1a52691c1431a45336e0a18cda9bab050c6ea4cf9828633e26edc1431bb536fe0a18dbe9b9f050c6e74dd38286374a06ac01701a920d62fa8834a6af14e4a82506b83ce41aa992c74d28dd4c8e22693218a96106a6b3c1431acd35e60a18d789b47050c6d152f9903e4cca2b4c13905d512f6341885e88b715a441293050ee612f422d52ed838e0ed28b8c25d22e1473e0fa91cea5bf04ecaba52db86fe350a960c7492a954afe3a9864ea54f1d64aa440f1818a03c294ec1e929ad49f68ad828a914b150c20d482783ae09da233c46711490fe61fc8826a49b1d340784641847218749268640a4df005ca1291a49aa31cbc393836d1aa20cf2150c2a10681496e00b80fb279148ee31994b0a473131c90f5205867a0ce4900c5f911a547fe1318282a3f316046f35085a3f2298a256c4ad093e42128c5c02f231546a6017810b23174db41e1516d845a3c9a8b0c0170dca1ba4ab2471b8b561c6a8a2c52f0a7632e2882ceeb214e06247b750e183ce079448f50c383d2269a850c0d9019e0a02290c5270a421b7c2b04b5b876e45f24c1c98306ba0d6c4ed498396b60d8c4c15071a4a2069a7e4c31705153ee63ac93249f3b13f49764df78d0e37da7b0c49f17953d3e3a886c29e2b1d743ac82869e030e340b4937c9c031a3c1744dff86de338a6fec667280d2f8e0b4853306be2f8a6fdc68310ca)) (q (ReplayFast.packedGroup 6 0x54e634b86930b3154de1cd824106562dec0f05535849a165c156552f8bee172aa94c5970d35545e2c68d20aa23360408f550f86560e02a82c32b03c1540635b86bd0b95537646994d18b1a1f02a63c6610dd9530e1cd8b7b118552fe5f982c689ab014c26a54a7810a036a82fd05f0d561ab485954a583d6069aa4cc02d27d9523e726901f202e521e01491caa8fb16d4832547ba7161b0aa38c0a1013e2372a23d4471db9417e83186a920bd51be24e90de899f0fc426783f49c9339242178e46a8d74494839542ba7ba1cbc7a74fb380fe02d27d3ce331e3a3e9c7d980292855519625886571be5512e3a9937d0e0d51262c58224a857062c3b553eb8d563bca9f0c07f28e116d62da90baa7bb1d4438353db844a4b4487781e0a73310c49cc53d583a207240d553cd8e5e1c943615353a7964d4c4d053cb86c20d7c4dd53b58342066c0f0482b90560d841af89da90572fc41b589a4859b11dc4159113222a0b343d853aba7c20d7c1b08968a72311449c8882f905e11da9ccccfd22914e5649b89310cda24e29aacb7b1a3d4d4e1b58bd4a6a3133c1ee534f829a051c6b45331829a4c3e0a381e0a59b4ed465652c5807a16949a852ab8292053c0f052799ad202e2937d2d103c1492e07e80f503c1490e0f681710351490637191a0a3cf2dec8bd51dd811607828ebc01b092544ae342912a8f074ce43e28782a3ab33ac15451c1943a30fc2d785e4a34b192ca4751a18bee106a2bccc3f20d617942d78578904317bc41046fda0fa417437e90808a4b1b8c29251858bda19548c29146a2c30e5c8b085ca8e4300ac3909398a33f0c5c3ae86c4a2cf261c0f05153872a1d8467d513387021b2c1c5498782f205d401044d589aa261a895c21305f244ca880c07109f655a4873c1ed02ae50140d290caa1930724955506b873204e40f04f95a6a60cea778c30f0d1e13fc3a886c49beb4eec60648c383e603340f0446b881e1b9c461846a9be30c1c8e94d51852e0db46a84deba3c6111a6e8c1f7027653426e6c36d1aad372606a82769b87098c6294dc180a201340f04dbd82120adc60444858caa1212436c029086637c22dacf791cee08bc84f803f0b6a1de43c09113101e21b48808e7722924d3c23690aa8b6b00fc11785b49b6746342474dad88da2b6a6d5c2b727b91dae25891e70ed51a3634684f70d8936962558f949b3f03648c34d9b811207826c8c68f2891363e0f7817106de069a302cd8f15922af43028acc9b1f50ac600860b186d36365988371164928261778a09035a0bdc5054039807251926bec0391af9119e01c84669b1700e4a374d89807249ba6c0c0392ab932ce01c8cb2999b00e4666451980721462627c039189d347e01c8d1e9af700e48954d7580724e523f2c0390fc92fce01c8bf28af300e42bc4d6f8072439a6a7c0391a9d35a601c94989acb00e4aad4d6380725402251c0390945358601c924a9a4b00e4ab54d038072359267dc039258933ce01c91a48d9700e43654ceb80724b325c4c0392481232e01c90c88ef700e45c447718072470213ac03904e91d0601c87708e7b00e48ea47398072459a395c0390ef5172e01c874083c300e40f0457183ce0d6caa1906a8adb07ac7ff81588ad74e2c3624551aa62082221fcfc71de10fee01c8d7d07bd07360068005014500e60e6803907f64ecc21f447f8d5a486a1fdc3fb007221a446543fb807233aa166c5850b06100400483cc8073154401c42b38b0a19ea074c63d22dd00e61fd84b1007215c46d5802f0b960f04404916b0ada11fc16680e90566171c3548df51ad245bc67d447f805e0fec2e583c1101621ec355959b0caa0aca166c1cd01d2054c979930f1b210ace679802f07f6172c1e0880721fa0b3415985c9299a18f432b8d88807333cc01783fb0b960f0440390fd059a073401c8dcd0c7a172435486ab1b86054c6c7403999e600bc1fd85cb0782201488a9113059a15b415980390c7a171c23f8451079a0024a668585080111fe39581cd0ad61ce46de91d708fe162c3e086c1088e316a01cc73d0e56193c1fd85cb0ada340c01c822b0ad64f6c0e682b30f8203ec2c5828b1bd611fc1888d8c9a0733cc01783fb0b960f04407879b100a444c16682b30962114400083cc8b9733cc218841f1b9a33cc21984310ae2340a2b6c02f0ada12c41e1456d839a4ecc40390fd0b9615b467983fb059a17349aa86ab0d5237d40e681531b35172e67981cd23ae11fc025919f0b3a0fec2e585cd0c7a1aa46fa456d900e43f4679855107f60b346d985ca8aa34ecc0e640e9893a489c407880b0f3621ec258802f056603a42a8856b0ada44f49ea88869a2349e462d4d0f8b561ec267ac0e70866453a679cd25056651cc6e893cd25e635ea2b8c0e90aa215b42b88dc899ab00fc8a74cc789c62d72399c58f0bc1161e1619130839b07348ee456f802a43da0efc2c5248507362b788cb0e661cac0e688c90e0e0acc07485510ad615b42ad8557030210748d182c10b0e07562588128839b15bc39e81df0e560734327810127b20752464c2c5234515be4349131058a07560e681d5034e03a42a887330e5615ac2b68cc6890319546f942b391920acc240955707f512062df82b311920abc39e81df0e56073432793d9234650bc08042b3a6be232c15d82b319ea0abc8d142b38ada) (q (ReplayFast.packedGroup 6 0x4d0c0ef95f12bde00fc21b914e83bf0b149e38cf703be0e0c009858d24864c8420b534384a638fca8e8cd4a043095412982ed17060ba41739021086e419c1618cd52be1419e10482070b164d0a810ce472036404e014822f23953bee1f88ef7888e41cc5ff4bdd8c6e26ac13e827f0eb21c9c3928bdd1a52162c9468215842a314cafa8ecd1d7e09449078ee7285e3b62766c25304aa3eb48099005086200b42d2942f27da08ac7fc42159a52162c94690e5055e037487c82151db23bdc77d8eaf058a0b042f685a51d2e3b9c765802f0ed60d4c9b442159a52162c946858d21ca094c12a8ecd042a416480282c11fb74e346ae4215855e50bc1618fc320ce40847ad802d195a17b403c82149d9b34a42c5928d2c023f6c84c9571285e41a25eec9ab0c6e09f413f87530eb21d7c39387252c0e2f746298ecd21ca34a42c58ee9241e5834b0782c106765846b0882010bde094474a94651d91584675c8e8f1d7a00bcae8876aac1f3aec1288ed6ac1b50bc1618ebb1d8e3a4cb04c2012b1317bca32520fa51a43e61768a1d2c093ba6157894d2bca3bcc1618ea30962483a766c9ab04fa314c31b827f0e4e1d643af960704a609548728d290b164a3476680978b46439412a8253005a32b440390fd0b921aac77495df1f560b040ff80431e6a025c7f74ee9a85e0b0c7f692f31e653b36157900f1f6a32b4a1782c3100a40047f98f410faa5622758c2c3284e0e1a5eec72701ba111c839960921ca34a42c5928d2c1a43e475895711db60b141608e991dd23b34017876b0df20d7c5ee55718d5608acab850f9a1f220bcafe560d81ba582e23c8cacac1334a42c5928d2c123c1675a882f1e09582612a8dbb21ca428ca1782c30282288483a5607ac06314caf790e51a5250bc161858b028257b4b02c0711705580e223907300e22ffab00cf0f129a094c12a90e51a52406c854858b18a650bc16184470282288483f55ff8836145c22655fd9d62114467e55f7811605ec20d55f59df6094c80a4fe1849602249554bcb804e2f2a67ec43119fa460a40ece4508a2390a23bcfe11fcd02be2288477103a4cca054c0af015120be9bf8451105d57ce213914eaa3308e451540a981522dea9a6c41f0be24d32a22c4ab0dee54629a6c07b08a24d349bf4e4d81f63932915c431229d26ae43489aaa38f156c91549aba38e43dc0088023226209f44d5525996f605628e3d1c70c9a192c13e91312766423c26985d70ba21acc6bd91690bf209228e3c27d288a44c487b8011004626ae94291c6933f57bcaf882531e6a3eac7f781ff007a025e084876b012e49624c9d5d1133e264c1aa89aaabdf57d4af751c7a766432c06e915903e647f40ab95570582471caf995f72bf2093cafdcea525e63b52afccf4325e63fd2afbc25504a23ae49798e8eabeb09541288ec0abe7579caf795f12be601743c0880f230557ce01f803d1f9957c672082531c1957be7758253201157b67fe8edd04a64202aecce3f1cce094c705548589661402895c74d2255511613e9131276643dc6ae90cb24a200440099215049617e4aaf95d9052e5114a4282e303be0cf210ac21510094e662289398abd717e42e5538988a24e2440e8476abb3423c2ec85d30c9a192c13e81f32bb204048b492130b2e2e7427a92f6a6a335f49a881e0abd3095412895e51c0e08b475355e79ef24bcc81d55e584aa094476155e387b60f7499fc58b267d57867ec8e77045a42eaaefd5df04aa093c80155dfa0ca094c7fb55dd8ab24c942b055db8412081c2c68013082d35062098d4108292c76832843d1dad282650481ad06022c72aecc2490b2617e42e582490fca165c09d869aabaf23241618140abab0b0c16282e6aba700449424b9d8b5e1a6a4cfc34706c2267a466c8cd173a0d545ee55d186be0dac1a98ba4ab9f131c24955cbab962f541aa8b9aab9b1d4c38355cb86c20d1c5d955c986b20d941b389aaa217442c03155c785620ae47a655c5aa720b9aae1d539254957060eb81c921920fac0ac54a3870e528c1c5540f8112503aadfc44d0a863662ab5d1df2a2a55aaadec4b1181117f62fe8598ab6f0e2cadb8386a8c3022412646e98dd21b94a3055bb8e961ac2adcc0af01522df2ab5c5b3094545a61cb85cb0e5655aa890d12122d156ce39795b2aa0b54143f255b7857e0d02adad20d0d861a3c113432d8bf20cb2ad9c5fd2a7156c608a91d4a84f1baca1355af888e1134205855aab5b35a405e55ab9afa0f8a196c32d049156a66b291cc881310243db44d589aa117c0f04f138d563c4a6c8c75d1b21569e3e0858b028144d66be83e08003018c3be913500024d1a381cdc1043d1c063808702ab4b072488d55a3aa72172aad0c72f06520b9aacfc3090d8556761c3850d07010f4627a83d0ab370dec1b89597840e08240098498ab2b133c0f05593833202b4a6155918ea23492a24c20704120044a245587860e4a92ac1c73d044955d60f288f49b4b12c46d2556b8dca1662ab4c03527fd55964a4890b0cde251a74ec4b11d39558612695298b2654a2aaec6ab21b132d694a8cb4a41f483c769555b888e152c6cc55598a1e3662aa9c8cb23993a7624e8e9c8e071c0c2e54edf9dbe1aa4771554b88523e1aaa4cea5084e3a62aa1d21d1b3155061958199070d54f62b08ccb088d54ee25884ab1ec9) (ReplayFast.packedGroup 6 0x14340fd901288f31074839860b160e52c4080801303f6081c2868c328847085406e847908462f7470c886b008620bc70385ef04a238444d98e0d1c06077c01783c10dde379a708c4471dd23842703c51b1c0d21ae06e8e051d4e00a41e085ef04a257f4404886b1d59386670994871d652f76865873701ba0ba476692428847037470c8f0f2bca3bcc7618eb5084600fc2f78029135e0f041148809248621ae8b5860d0dde077a23cd0cb01ba094c12a847927122f742d18ebf1e0a38cc34e85c910d620346564e33840e005400982090b1e494486587310e6e03747198e45063207cc83582eb055636d4a5885e9089a15240ef4f0584aa0b1416095f1004a267a722c4471c8a3ba61168a409c6733547194ebf8e6e03741748ebf1d9b49ac5c14ebfabb23ea4686c02525892f7606e8e4b1f6a4064807803f135e08a480093c703be004c6868db50a9252c223cce470052406c7d8822d239508566299211088e41cc08081fb17fd01a603489ab04fa0b6432795090e621cdc13f8637042a430477e90bf1fba10cc01685a50782201c87e85c921ca1a742869368842b01a44d5827d05b2193ca8480ff0c4a188c398873704fe18dc872850d042a4b3417686c321f10856872850d2a121cc439b80dd18a6111c83990a51d7e0bb49354097995a10cc23c4069812e26ac13e82d90c9e542407f86250c461cc439b827f0c6e4394019850d042a49aca1782c11fb60cecafa80691d9a3b9a04bc0972926025c97e89ab04fa0b6432786250e6e09fc31b8bdd02a643947828ee9241e5834b074f0581ba3c1421b960a9e0b483caf64bdda5fa26ac07b864f0c461cfc13e8fe08b6b051c5c444239e0a3c3a04bcbdd084626ac13e82d90c9e542407f873104fe18dc2da90e5006649aca1782c1012d16d613e85b497bb26ac13e827f05b2193c39884232a1203fc31286230c6e43940198bdd285e0b047ed8097867657bc034933b012e094cb084097812e3af299dcee9229f094c8074bdd8e6e54242da920f21ca57b45ee825304a23b8cb068ed697bb3aec04b90008b6b314cb01442393560b64327850d21c90b668e189ab04fe09f431b87270e4a1d4c3ac875f17ba03ec16c8423229e468ca6e88c907e20b042da909ea29f108c73d90c120de08bc1f88a4a8847537421180dd07e242c48d188c9055e4336160833b2b9640ec99d8f78a1630fc401f91a30f82162c2c690b1219a569caeb938ca19b2e0c11094871f9542c686c914f083a107c84690cc884753741f88423234623241608e770b6b0cecae544239cce2e0c8d195a7052e0b0cae585b485b326ac5ee80fb0eb21d4c39687250e4e09fc13e863729ba0b648d183f1084641b446482c10676572c7b592f3205941b63e0858b07e2468c06e8fc32bae5284ae59059027240827e1cb83044241b47e1851b80524b12211ce4304a239a446495f31cb10b36722881d0bda108c16642d98c6e26ac13e827f23861c9c392872d0ea61d643af8bdd01f64c84a6e80fd0e8603741f8939923461f0401a88c90582163419d95cb2b12580416c8d6924964e44b04908d0836500c20e851b09be1644280900b216217bca225609a00e40bcb048f6c85b300fc176809101ba0b645bd8083179e0e843fc87c704ae581c4d98fceac0f108c0575601a01e3ddc81c8431005217bc3b580af288a0604851925d216d562680490a91ede4504ac4903085b3073c16c9600a7330fc48d188c905820cecae58e411c4a39d4b048e50a643537406e80fd27324c84b035487845a521ab03c7c10b16468c1f896071ffa41fc128948720ba2dfcaeb8220ac0f54545c15605a6a605c4ae553999cd60d0c1f893429cd74e6406e83f12c0a39b472087c10bde10c42c680af1cd65114a018e72ac0b468c3e082c30b16569c1108b831c6a38fc7278e2303fe5622af9cb830272492c1738199064e0e1a9ccce4b1cca09448d18e7507e20b0cad38b829fbf4e647ef50c5abe64312962c22d258958060f98702a723108c9c85343ab9648d49a94ef780ce4ba44c3838697bb26ac13e827f23861c9c39287530eb21d7c31b8bdd26d2432c1f8947d1dfa40848378ef718a6077c9a19016a8fb0fc492890cb28fa3bdc62981df29c64fd419f89951dea55c473b547d87e251f45c18e671dca4204ab8c03f19e951f617382e920ce57549c6c2972b9651f29b4c0ff1a52162c2c6928d214a314c87c92cd1dfa41bc80b942f2687093c84f52cd80664394966942f05820cecaf380699326572c0348816a59b3b948408fcb2006577c0168cad00860b0c40287c5205604247b450f9a51a00cc87282ed2c0a0504954829705860064a718817132642ec77a909f1fb2168c11592cca14b439406e844720e643e475f8efd20de00b4a1782c11efa427c81e81870ed53afe8728ebf285e0b047ed94e306762334852882f1fb13afe8409077105e3f2a5eec9ab04fa09fc8e187270e4a1d4c3ac875f0c6e2f748658efb18a6404c8108ff91d7e3b6412881df1dcd3fe612982551ff2077c802502185da47f2809d2511df6314c1f890cb01ba4084809924303be57bc9fa833f132a57c4990c03f2455490eaec8ee31d765474b0785a3290e08b48a48eab100a419c99a82c30cae3b1a809c2ed17060ba41739067052e0b0cae595f120263bca810cc5307e2432c06e82552042)))) (q (q (ReplayFast.packedGroup 6 0x423c0af95aa96830e2c1c38a09852e561a4d9cc57188e14bc4e146458e9a191240ec011103a35f24d5c3f108ce52a24cfc223002220746e0421587160e1cad08214919b14f44b2481da82e4942396d3e30779146ea70907d08663b82249c6292a1111e69c5916088ef156c22642ef872e078207ec2ef141102be81c93f31eed01a671293f31ca100064d5811f015e03f407d827d00d23fec13f91a30f8200d4a6e858b0b1a467439f95cd133e11e400095e113265744ae580a70162501494488cd16fa492c9c982c121da39f423b8425045a009c3b59056800311e405789ab01f6468c13e94dd0f82467403480fd0b161cfc4cf95cd0b1e1634157811f1ff609fc31b80dd0e5a264cae580b1280a4a241e888cd24964e4c0b9816d21da124c73e8477084a146ca37800088f302bc4d580fb234609f4a6e87c1233a01a407e858b0e7e267c01a95cd023e3fec13f863701ba207423c82511326572c05380b1280a4a244668b7d24964e4c1608e491f4e08b4218901a933f00d419d93fb058256e223cc8c708f208b41178fc10582256e79192f31f7511e67eb84792151231e73a8e370456395c1608e25105f4bcc728481da346037440e93ab0162549c466860b147e0d1c519481d903a018c3c0880f118e146c4178fd0918f42a4417c431229120767368e751c6e169421893ed005e389239fc035119205545be8053010631e2396ce7721763f6428dc5a522150b664b3895b05ee257208fc72d0e7e193a029c05302760f8a057c11f00d226ac13f81f3015e0b64865908f24a245640808d7d23fa055c40e84f5295231fc28d481d80d226ac13f8d9d295e146e327858b0ea608241058cf70582501c19c89932bcd047e16c9251211e432c05789ab04fa01a47fd827f22b207cc0808d7d23fa146c1f194c50b161654327820904161d4c00a91cd023d146e0f982d9219601a4928908f1afa04048fe815722b202bc4d5827d1ff609fc26384f507be36742c5864f0ea6082408fd2512196037416282c12bde4fd419c811f25d6008c4c995f1133e3ab423cc03d24550fee39393a4815f0b644d5827d18a631e405783fb2952108e008801922ca082a1fdc58b0b264e5c10540af84fa314c63c82d9211e02bc03442d9935634a42c5806900661634038804b01ee03fc888930d22fa31e4674813b0e5a1d4c0f08d0725a2022c8e342cd870e0e2c10ac297068102be0f9925102020fec2c9921280d326ac13f827d0c6e037416c864f0e62189403480fb290608540578e7b23460fc428684232686427a057c9ab00d203ec10a82d90c9e09f4a4180fd0c461cc48e1827f0c6e03748d183f1055e143416680af08f2232486644798e6e49ac85840af81ba3a1c23c8e7d015e3a0223cc50d010642346da80b11d624d4c73b42cda3461434a41873f01ba3934a47901f045a08bc7db900328be23246e09605202108564d582d90c9e09f4034948301fa03ec31286230e7e1cc439b91c304fe18dc06e91a307e2143410a82cd08f217bc128851b08464264218802922925114962880521363f3488a940329f6517c84b959f0032006c6e08d59033641b428182c1067605fa211c7370845146e39b8e691192575c7668e5888f3468ca41873f0e6e390c01492c51f5a53eca2f95d71b82581480242cd8c6e26ac13e827f23860b6432786230c4a01a407d80fd042a468c28683f10e621cdc06e82cd08f2207428d94fb2b3e0c1c990451b84a217bc41793910a36020ca01908d1b6a10745a088c7045a546488748c7a88a3f5228dc51b1f9d20bea438fd0903b468c28687310e6e2324935932088f318dc4d5827d04fe470c16c864f0c4601a407d862501fa0854166803f234614341f894830e7e037423c881d28be3704b02922b2011207606e89ab04fa09fc16c864f0c4a01a4a4191a301f60fc431b91c30c4603f410a82cd007e11e4286881d272220bca01908d25fe02c4525935310d708b47d5482f8a363eba40ed4871f6111e639b88c92bae49aca7d8b831ffa26cc7d442cd8b46468c1f89483059a08042f7825108f223241608e5128ca389223cd4830e6e49ac73542cd81ba391c23c82cd103a231a23cc50d010642346da80b11d624d4c720421587e2468ca41873701ba085473c901504a24274211c8c92bae49ac7e14215a3461434a41873f0e6e037410a842329f6517caeb8dc12c0a403c85485ef2c0e10c4a2290a3280642da211d1a30a1a037421185ef04a211e40419403211a36d420e80b11d62511485b4479807e4314b038fdf0862428c33588c9045241d2211c03f01ba3ed480d8431135e20bc11490192002423446480b126a6403a10ace4b1d0a17bcb038431288a39fca018e8880d326ac16c864f0c461cdc8e1827f04fa18dc06e80692196108c1f8821508f2430477e8e7b202e009412792c5213e3f74a7d95d520cd11e6928873f0e621cdc06e847929f6517c8338dc10a1a567c0fd947c88f311e44358eb7290e386a435c86b004a00fc9628cf51fcd21ae04b8e8688f3436474595711e35108e03489ab05b2193c31191c304fe09f431b925121961cfc39b80dd07e2085421195f508f253eca2f90672baa3704681850d03f640849a98efb1ff23b9a23cc4791d5e146c707447984a6390c6868fac88470fc423c92510e7e1cc439b842329f6517c833959f1b82) (ReplayFast.packedGroup 6 0x4bf497f84fb01460d0c00087e7118e09f44b8835b151d09f60da8a8701460d0c97f92fd0fce231ca4984fb04fe09f4453955f068a2652543c00101460d0c0da92ff25fa1f9c46384fb0e7d231e1cc8aa124b6066c92847e7836a000413e80a30ebe4bf427d949309c213c413f87150fce4bfc0f9834324b61e1c46347e78e7e495c3f3874d12e2079c1d387fb107a2b0454d8ac31bee2b123f3ca8715c22b9c5518aeb04261f9c6fb41b5800209fc0da8ab6954304e492593f4950b04e492d8df0836b00040da8ac6868b0a5c8df41b5868a028c1a1944b03690d160518001150a2a8454281b5014609f40008a93068a2ab4951919a950b4d9c0dac0a3000225ec0518001036a2f7217dc2fb060206b20dac1f301460d0c000827d280a2a1457881b506962ab40b88d0da4964a02677c34926dd25ae1b1896a97bb2a4c1ae8af096174edcae64aef8dc25732550ca9306b625da4bdcb0b15e1231e83880a7015a066c5bd924a914f1d7c453473f959a0d8c4b845b586ba0d6c4bd41b5873225b41098aa0819f1a0c3a683a126e630ea051c0a3000227cc05180010e7e27f2051c1f3014616d40da800104fe033ca8a8714819f033c0da80a304fa000431b906520ba395c0148431230620248b59361228e231a55cd06b023247ca051c0710b6a000413f952501f606d4067800104fa037482e8ed7086600b4656880f0f12028c99c8079118f3fdc629905a8b6b06d446385b52766231a4add0ab087a3baa463c1b50545214e4298e7504523f5a429c22f045638da0dac8c7036a0c1c89841b5918e16fc0f981b510a62ae413f827d000221a4865815709c22b1c2788acb15622a0454d912b1585231e0da8ab905da09fc13e8001118e08447fd91c315dd231e4298ab9019e09fc13e88c70632468c1038209254604e4928943907f600542c7833f28ed06d65ee895b0b7e214c55c800104fe09f489883ef09c24a2418381b4996f1d341d04bdd92b6214c1f2886919ed256e42983f104fa033c42983f51ff6231c8d182090b163862463c2c11c92231c116895a90a7054c4294aef95962ac45408abf0e9a48fc86383a095d3562484c48cb9196124255cc00129262b9418a8ab903e6468c7084ab9862a439254cc17525cd267e3ac8cb70c9d03fe835941d23e5033e07f80cf133e07cc8d190cb02a9267e07f90e4932f517c3274835a0d6022c973471595322ae417a8aa28ceb0e5c4cb40ff81fe033c2da93b301fd16d60f9815503e6075c38a40ff8b6a03fc33a473f89f64bf233ad36704fe0fec09c8df1168116d6000827f019e03fc39f89f3106a09f42da92ff03f61d7c2788ba323fa477c864813521964fa43818a8115362b043e08035265249741098f270b1e56746ce86748b6b16d439fc0ff019e0fc40f991fd21961f042c5873e81ff20d408f814900da019c07b80ff04fe07844cb8ef725d2567495f48a78a1a193a41ac85307ea20d2429c071106b4bf42da46878f0e35ea310c15527d2432a151c75924d6193a150c6990a01033e34380cf09e213d42da40cf95d21a1c0a581530c42033c13f82c506320a84aab800104fe0e041cb81f30ea609f4327917d07f6189441a850125c6495c4cf8ab305d60a8ca0e924b1cd50a86aab92890d0e033c0008ae904fe0b1418c86210702052c0a981f30ea60bb413e864f22fa188c31288350542229c4298a92914f4bbc247942685430e04370883505422a4c45386df10a5229e41a83970ab2267c0be88a70546105c6ce41b5956e2a144fe8aa115de084c0da4b078422088439ec96d0e792ba6343800129262b9627f8ac690a72adc4bb8ae90ae22b7a343c27f0002188434382c506324bf4563813903e601c40ab472b8f0e232a343c315070239e49d34621819e09fc1bf862106320e6409c8d0d160e527442981ed000249ec08085550a9a0324569841520e5188673f84ff019e52742dac001158d033e13f8001019e0e2c18a8bdd159a2b2c3368ac0819f000413f827d019e488c72c80b103e60c3c18a83830b6a39a4677810109ee2bc4060922d156e2a144fe8aa115ca2b6c574874904261a1c3698620819f07cc5ee8001019e4bf43af9269249e054c8ac81010192105473541df973a1bb467940cf8e5639fc0a5815317ba09fc00082c507060c641cb8171019e492c56981df20e52c1e0cc924a8e5739fc0a5815303e62f7413f80010eb21adc18a8383072e05c4395924b160d39fe3c38d0d03e6055c87393e91ffd34360f98c7981ee4ba4987495188ce44d22dac1f301ee16d240ecacd156225c45c98ac4819f07b41cc827d019e31e48e189511ff620740cc84d51a192c1e0808b071cd539ee327917d1b6939e63ac864b0d6a4582735d073157939a60588cf7a19633da72ccaf119d32bbc3368ade97bb09fc162838b070607b41cb817119d20c640388139249633dc27a8bdd2aae0fc25eecbdd1c9b162c1044ce98bba33a2725ca2b143e292452383d3148939267bb92f32071391611180192481265e4c392aa811f073c04790ee930357244c0836113110d1e1a3835f132d343605380ad1a19390e14b83389c6755fc1f14e1983e613d45ee4e11a196055a707c1190559381e2d2872c9b3b1baca2e4d0d873243bc01081e102320baa681d3e70b9133de0f9815699d301c427f83f498af0aa49cd4bdda4a2)) (q (ReplayFast.packedGroup 6 0x1b8c87352459bce460a921ce671f9608b484a5083894a420a5cecb9d19e52f866b2848a9297250c4a584e312a928d65f08bd8941b2f3c1808c3085fb444451a8a0d05fa293a91fd37507fd14862ac95a90a4148b62e985d926fa1b8c2ad4cc7835a331c5ab4ca3994623d2866c01b21991c5638a94ee953b2b5c4fa82f9153948ae1b69198926324c4050809f11c124c64df809b12614896477809b12bd35766ae836d25452c1613d8b05254506d639e81b483f707eca40520f96ca33ea87cd56321f1472e14091c78ebe4a1a8e1c0c5256946fe79a8e9504a63de25bacb75218146a63b0917ca2cb07d43b083b4a2c344ac23449ed84360a02179c9ff13da0bcc4f55159875a0cb42e55147949e287c1798a0ca27716645ce8fce91d723ac47b512b8b6244d2888c2fb17a60bfc5954245848a09da551c2ff05e22a8a124c8a704911c3e319870f01b2548a887d4c90dca25ec21e822d1f95442e23480d7250943e68c683db22a216e417448db8142027c46d50efa7be2e543da809f2801429e61d93df0f6a20343049148950f18cc5434b0584f60db46ae4a8781b209da372d0a729e208bc1148eb4847308e4372424784c62c141408d5104922a1c12350e78ab6111405d4b0584c62c12233c5cb08ce1a6a866c01902fe3702863d53905c9210e42184e89813002c60450c58ac221ca860c2810516033413b50bf82824712858d21d050940ae014805ca05300a40178e22a0033d9c97990289fdb3da479982531d253b1e8158fed04a63b1a7d4d0011c7e08b47d450a79dc6382c1168eaa9dcb577cb078ee4a14b045415650a3866205fa5eecbdd2415427e30387470365090e12182808f7b099ca5644d99b824a12168c2330f7a0b4226bd21f227628f426b84d90b76449a84dc75d0eb20a2a84cc76119c5425e08a82aa950b11cc4864983a9ae0e9c9e18cbc8b87402485585c31dd50a0e4c18a85165d0a061418280a12746ec7e34bbd889a111c28a91a086972ef41a5936b17e1405680a83e09d4f4c8c753508fab7e111a439c6cd10e5423623994d2977b2ef41a54be197c2247a83ec64f22fa52c283ac46d08e624ea836ccbf2043255c2388c7ca03f326464b85c714c540669ab89d4a02f31fc327497585024a1c145428380020a0a415c82b15c62ad41b18974a02b46642335013a73a3f1a5bacb75298914260b485089cff073c73f41a3834606740f050118e6e56ca4f8c02f2449045608a89f099bb11142348cdc9ff327cc56585c715913f86aa48fdf887a552a7eec5a30cae4cd2209cfcf08250bbe08c811505de0a9a7edcfcf083117de2f985f70e7222aa7e7c5f32a5d3f362f985f72a013f0e287848c9f6f2da4ab9890c9f5f3494ac14b3586d60d7c59a4fad9d62314a7d3c73f15613c161cc95a29e03429c78681871f193bf690e8aea9df70c8c9ce4ef7a39a3e4a774d4b118aa172a770c4b11b793b3616181769d87164c2c685971bd51a5e34b928c9d7f160c3964eb1a43a4492397c933187a11c462c46c18e5e1c943604eaf8646106a753d53d08992e6e223955908992296452844c8e671654399499986c62e6a1a5c99913b60d2c4d2412794ea049c52d4d479a8e11a2745ca411806171c6004c4b938a171c4e34c499896294c2e38c489aff07946bf4e81a7c60f0a73fc1c7034d39ae3ac91608aa31d842a84bcb89422f2a734c13928ed375e15a94289b5f127c8d44ced83ce375a461c43d1b5d212642495628a23572428841d983b256c23f6c0a72b251dae017876a8dcb14f43f6462b896233b22e1c02d0b850a7e372829e88d718ac235439b8736230a6f8c1391be139263aa9256876f13b41db4e1985860c942c7858d297a093239ec2110e793846000828090c7159c4314ddf83ca377a2efc0290bbd375e2b28f009b5f17bc6d7479d87221e726c5c1752a8d34363a5924499870d7c6eb47ed86ae1fb261dc22d221d2fe6a3c82cc97bb3f1c7fd4bdb8a6e279a5c7c96f13a92cb697a80da95d71074a354ae7a2ea45ba511ca230862330a511d077083e42024fcca2313f122964528446955b2e3c5bb82f917dd2a860428d8a951b0c1c50e4a8b89623dba51bc4b11ebd269eaff844686bb41cc510435b86b6269c1ae836313090b9e87782e6941f283c51b82fd05f6295a51bca3705fe2f6a507ca0f05f62cb2511c42f14452a1e2c98019044521261f38848934f2cc41b489a686b7279c5fc835b16d92a165f883691349288e840843920f927ee5338a23147127e6849843120f927c608c81e0853f0a7c19d49ef92be29441b18a3493531d64361498b93520be44c5497b887a399a4b7c5390a7a326a4b5c29d0671256664d8bbb06962faa463c70d264a1562453c5970bf22e742e5434986922eca2fed1f50bf91f9e3418c3a8b6b2a5c4b58a8c8aa72a9454545118b6a25bc55d441592f62ada1a2c221267e087a13fc62929f509f60458414836b370411140a38a22155a000c00104fe028c1a181b513e20d1413e8a010aa625641a48aef13dd154e1cc8343150a2a844f5817129210d16000827f036a27c405189ed04fa28043a989fd25fe4bf4a4992570aa6138427889ff13ee27ec4ac89f90e9a0bdc0f38df7292e0e9a13ec1f306860d741b1834b13d625644f7839702e2501468641b584fe00040da92fd04fa13ec558427d836a) (q (ReplayFast.packedGroup 6 0x320c62f86e49513459431b86e5160a42247d44a398ec2120401c8637083a28e4944917d26d128e60fa83952192477c8838761090200e451c9257190528e68b28481007218dc3728b0521123ea4a9e8a46914f17bc2f690068fd31d4c70a4481800202ec24084450f33020c6e5448180021fa4a0687e90902000401c9439114d1206240803902b6477c5d1800127a6110c864870b2872072c3cc81f50ec209ec883864f29064b2c9718543091a14847da91a31b9a4d5c5d494d91581120624080390fd2245ea1c8001114f25d43a98fca890300e40ad91df174600049e9844321921c2ca1c81cb0f320fec50e81f50ec209ec88389510c9e1854a4188a725c6150c24691a31b9a2aa45d48925136230746098b81160612041c786d502ce079437a80c310c5229e000803903ea056c8ef8ba327a6110c864870b2872072c3cc92ca8fd300e48b2800112ea0a04394949507451e6694484f5135652a43a9859528ba156a3bec1f72a29191601780291c4902fe05f870686bb111c1ae455faa722872290ca4f14a219b452241df82ba474a01cc0392512166c2f285af26ba557c8e0886903be193493b81f72562192c87b87870026005432285212b52105c839877d05020e8c5b2824d28621b2c2af477da51209ec53546fd97fa300c3388b368c8b477c86491608a432e8ca8a8b9c83bf00e432692770a864b8c94492b110d2166c87b9131088e0044009955f2382077c98892fa877f09ec07e41dfa5120a043c3955f26ba37340ef42f396f6474a042c0851b3500e601c82f325950e8e864827683970054a0540398c96072401c828104ee0bcc0e5864d00020e8c2cd90f70bca004c90743a383920a0413b81cb10d20e8c2cd90f72382179400985b119f611a477e8bbd14410e8e0e5955f03920a0413b886903d654742cd90f70bca004c2d88cfb049a11a437086eb177a4cb42ae86fd18b90bce17995152262056c1f282f30392176450e95390c9600e4140813d04ee17ec0f581c50d2647cc3c384f50ba619344348efd1bd6148499d8c468607299c517864514710bce89887870c9619342ec85d30002056c27a80390502432413b88a70b3221a41d18155026a56a427085bf25320d0c87b8013049a4a048b4867f06062aa44a182f321c2430a1d1d1310c9619343c385d90ba6056c27a80390502072413b88a70b3235940f184e10b7e4a641a190f7002609348b4867f05e60c0e5128a4715590bce5548c9907462faa01cc3bf007244c2168c2f304932a8c0d682f91511057605980ab16f500e60fa95150c9a192c1ca8d5b22ca0db4a3682af03ea057416880010072158405d8873153a15844398155026a56a45f9879914a900e60fa827b0c9a192c8b2836d072a05741248d5b28da0abc168839d083a3b1c01c8ceb10d2111c226855b081a00040aa8b7b00460c0c4fe8a4715bd0c0e3cc8a6315f63c9c01e80610efa1fa418182cb859613423ccca47122e1e6411490e71f7a36f479247998f32026c4ea47998f32380a873c22901ce439a48bc94705f2245a873ce8d1b7a3aa2168c2d1077f07d496542d183ea54548739131072a193432582d103ea05748b2827b000218dca36836d01761584124951d21ee0b0c011953b077e2b42168c2d121cf356c89842d183ea545416891309d8f17642e9864d2276111c92784449507509c6298cd685a30e5432685d90c9607d40ae85d304f64594a36836d0492439c2cc803919d60b44434844c85a31934a36841d03ea09ec1ca85bf0c6e48b4679867f10d243dc0118155155204b41df89fd153e2a0c16843bf9d8e0efc97988091d263da4799916b22dd439e32685972b5e44ec8734c5f98be46d25e5c6ab179538ce01a8e329f4f4d4c7d34c5fa8e2317a9b5c4ab0dee379a9b4cc83211e2b9c7e24a1f943e28aa868c43321a2127c7c853679ede10c47bc535989921462523d3571551287e50f8a4707a629229abcafb04523c9a9a1ce3d0dca094c7da533f8eb2385600089749c0b473455448f18646155a3ccce091c0a385432c82cb093e1e6246dc8db12c2026c478533b891e369299cc7591cd6353a994d0f7002a52fa990c43d2641379e6f383c49dc72bfcaf58d2092f725ec7054a3f947e3b8a990c02d26b13ea688792431f5200b4987c5ef26b14bfe04384189907000431b951d11de320c7e252fda2ea0f02975c6371f8a4b34573d2430dca3ea45738caca5cf000431b8fc5190623c2966c0010c6e4ad67e28c8311e9023e0eb808e9f6b53cc11782291f6938ce05c80191c65320e95a8a3f01ce320c71a4a3f9c1600a451f8eaaa56b39940738ee2947f169451f529999d60b1a51fd3ed1dc5282e5058a3f06b2286a93dc09f0142238a466c60b119a3c62267c41d07f621cc839917d08263ba428b84cea297452c6564fc596fe41fc7e28c831db942269218fa904a61b92596d23527765302267d257010e565208fc64f0c46111c08f808b134d047e1f8811f0002495c6be84cf165a078283bd55b089941be94c924304aa1b92801c5610a453f2e01a941b292a528a240d00320ee17c483790951f963da484481ff09013f068318e5718763f02505c36706c2282a92dd569006a372292bc64f07e235f463f51f9878247e49f64bc786a62f1a4cec36b06aa2672651cca314a9493e000940d08860694873c0010bfa) (ReplayFast.packedGroup 6 0x32d252fca5f13a931d663a8154884310844a1467d90f619f2413c29b2a720ba48dc882687ab0f5463f4e33955209241158f26974b026c4c243598f7a172a1a6c359069a0d9c5d2418d831a3c024b9cd5b05150d1e1a3897291ff027447f49f5813a27d2199c3330b9537d68098a86927b036414346338c66036449e4deb84e648426dec26d050d36760b981aa8d271aac87841418b2a1a4c0a04d9b821604248214d6d80de01ac0104d31a0f61ab4a674d198e6e3722489c30105f2244a152c11505492a16a598a849a030794239809d232133f673780e71dd931462718c5099a31edc232862f07c126667e38ffb133106360c69104999b07dc27d81569997061c7874cb983a211a4afb4c83a776106263fc0d308d131761cb82a4881300840698408982730642e38c1a97e74d6c00b4a8598ba14cc65c46e98dd20cf20c6c18b031a3a6a397c72f1ede0adc81849b3950a26ca4ccc46508c6035ca2f472f856a0aec7a6446d88da1cba3bbc77716d5254e0e881c9034d24f619a8dc503c10d26668834913320c6c1ab8cd087e7087c8e283f288db423449e846d12a5034e0699424971f013423445698ad20c62429cadd10a625442898d6e96e72bec1248b6b1e4d2cde48e894906c6238219ac1e1066a425a582c1871e2d2b9e4978c3708e2304252ccc1d136214d460a496992d214ec29c8a5892d325a429b896086930d245ea4aad893a43724d9d0191365190e2e38642950b26cc295853913bd297e4f3852d13bd291e5c78c468237046ca814a3f813a03b251cd1190431238e4f188e308e22732177c2ef0551278690e8a3d150d26466fa87d292532d1c5428b68919b04e48e94803842225b40d0819b1b821c8e0d0819b199917e697e860e849312c424e8f968073092415180388aa30db4186452793aa026c4a143338bf20ccc68c8bf288ef08ac1178e3a877f005400e8499041509261df803902b61acc3ac8c3f0c961e1c73590f72262004c1249328877f21a401c815b0d6613f427b85dd0bae174461f839504f633cc6c486e31a6215442ad847710e629aa1aec6e30a4d09263258cf305022d941d1411f8c9639aa04ac72314be06b201cc0390492025442b87e881fb00f49a04095812a09240f591df0352468c04a80fd023e09240f591db2a2a0de45c1411f849207ac8ef8ba32192441ca8a811f049207ac01c9257077e1d84140411f8492476c1bc81eb251200048e991df0352057409b8ba32192441ca8a803907e231fc71985952aa6369440140fd81fa025408f41df95822f345fe8925183a470c603411f8492474c0f591df035205741c289f917fd03f6944824923a607ac04a91df035205744fc953b188d025608f81df012a09240f5803900020fec4ba8281143a1ca41ae80fd07464a048dd40959322077c08f82490072000431b89752a3a28fc7e2875f119a490c5738cad0aae2014281911528622b4c4f0939506e624a404a91bb2aee396a4c8c1df023e09242a582810c6e00e420e88cd049207ac9118181259a4bac2238fc5248641dc13291bb005a113c5c48cfd026a04ec494848d1cbe35b471141df823e077c12491d3026a00e4000897505021ca492d41df83be092208fc395049207ac8b290c9033a441c40d81a50ec251b401c811f05a2291c92b9146823f09248b281a50ec251b413d8039132209240f580391906047c51f42d993160b624fdcaad13f5214e0e881dd12a1157e699870a899f157c5c14347868e537c4d14415a4f6182a124c039082a09243f4448182fa0c8c14e8d9c849300e424084151472459412488531ab607d41ca875307f628748a39289099e2952124cd5b2b364d0c40d824890a710540fa827b14721d4c240803929aa047c4298a4a95131d4c9434a39882a28e4140875300724a1a51cc415090200e46ad8991147228fea8e92e69473356c4c881f504f61d4c0008637083a2334551811fa2fa047a4c8c1f5072a081c10491df21920054544858f220e38124c5c98b06020bd44c8492981ce2e9a466c6e5147d182e480809d12ed105620a848100722334944885313e600e42408415119a4a2442980011472317c5278a511482182c4944a9d9266026c4e148cd919a28e420a8481007215841fd8873143a2882466d1651472105424080390ac2233454e89fd0dca10f471e4a9d90362a72466c001148e236c52a88cd14f1291e5829342947312042268a39148e4a242904a478072120451c8a4707f628745128414948f07d43b0827b22fa047c5254a39882a120401c8a392512214e71e86e5148e54945b9911104aa47cc1618852948f4594582934310362b2c17c8a9a947300e41fd8a1d0902105451c8aad2a7a4d5a51cc1f522ca1d8413d8b0522fa4d0c08f8ac68f2b340462e44159472120401c80010c6e0a0420a8a470f2a146c6094a47890200e40008637083a471c95a441594720a042408039000210543ca91c70dca443c569953b12611e5601c91c70ac11056240844d007228e414091c714720a0431490c904ee120422391bb063600e4943874316fe1b94016825d000218dc6658415064a291c800879512862fac11680e115be22b44ea44159f8241bc20a4aa3a44a27ca51cc4810072000431b8a390a362a8c59b8c1393ea236c51f4b37807254ec5444aa38902113451cc4810072000451c85612512)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x305a031c0c900a6020435e80c900a602043de8aff01ea35d41658063061609e41d888d324024272031c0c900a602043de80f515fe35d41658475029607cc03184fb07ca10fc8d1911b05022fdc12e8467066e1542233d5530b1e1f0219bc41d03e6446c157816105da2bfc11b8091000203743e0858d0b1e348419b84670e861d9438685290a4244644ea8adf06be2faa290d07b156e095c3e487fd074228ea21fcaff01020caca87940f2a8246ec88d85930b2e1edca5495530d36006c32e40638192014c04087bd01ea2bfc6ba82cb08ea07cc00081970a02018c7d395410502148401a95e3017a10fc93a925d1ade3f546d28a588d7b00d45be46b781021ef413c83b12402371232ec32b0e0246ec9d0817e85972bfc35b86bd2a020cdc7714063a5c23924a4f939d0595014e000805309f613f42f3806289b72f345c089b129ce306a165ccd107b9018e3c3805309fa13ec27880c901ea07cc00080dd0596446c26d81552b7200d43e080bd0b16163c04191272aa61434302865d04f2464c53582c3144639f4a7580628cbb0a045c1825d29d1136e0f987870192052c26d8551806a56b226dc05309e213ec06480f505960c44140908d03e613f400080dd083a4b847d382c505823354af38ae90c7a11de60c8c350cda30da165d1a30191014e064886900a5057e41c913680a7032407a81f302be13fc27a8477006a15441ca827923461f042c5858f07e2554c7fd8d5b03e600040aa95b916fa014c2b0808309b636944d98a63059627e462490908aa311dc0af84f503e60004a8a8155026e2dd41f8447782be13d427f80c901ea07cc0a584770f0e00d48d187c10582422415783070622163c1f8841d147a1544140955304ee0974398833b0cba09241a5907a8cbb000406e9111203d154618c8a3d0a1911de46480c882bf07cc32e951512da057c186828101921974a158ba282bf19740f9951512da13dc32e80c901ea07cc00089b517460a043ae8035234656e405e855124d61584abf84770c62057a5d1c00113c256e43028631149642045b9ce87045e43624dac9b5235a468a4dac75103e6055409b91df0f0e468c871850d279a3eba4b6d4890cbb032432e8315234519760a580c9012213843c3924b02c223248d182c1060e0c444b68001179e26d4618865d25ba079c6d684ab29962e024b6cfa723f62652064c0c929fd11de0aa8ba31b4a04d423b44a3842225b4a8a91df0945147628e84188ef3463461f85008c832ff45608609183118d66d28f028a1b00046ad850d218111deaa9948b2b51057e0af8ac0859711dc74482291fd107ee303864082bf2c0c5d48c1924e63072031ca451e4e2aa457d80630ef243cc1658b72819712c47d140c98296057c2788ccd03f607cc5fa830b0202032c10f83b106220324a7e8787000244741038209002a163431a95a9082e44ee8398a6aa23b07cc5fa810106220324a7e82090b1a22920afc1f302be0c445fa51198492444657d8f0127f23c9a5fbc089022a0cc4a9a4399896246fa0afd10f07520c5c0f9810102be032c10491310b1652a41ef8b3d000203744da8c3114962b1c1b28bf70731443e0f98bf4a20b022419893a9212d3c0e7818c4687a72a9c5608a9b15860f4c562465da78652da07fc30b23e62874393865d01fe0ed214fd11d053d16d63089175227d144628885b4a1cf26548e88fa6a1c71cc428694a2a05700a4978902aa1bb40ac4c0c029269116d64c085b49c1f34a4163858f1c1d346668c8a1ca187334404689e09b5b36b45255087a10e3d9c851c10b2b792a9680d90d920922a94854427d8a2e09f27ead0b71ce608b47ea509d8b2e119a846d21f04ee2a1ca5d486b90d6390283dcf77207242bc08995bc99ab427466a8e749e2f41ec78d84391e2d41ee21e843b21c50e6677990bb1cea427421e8cd4857f0e64835811520f50a9e1d4828082db347c15381ab03a605b484b830705590a9e15f819920d60a9a844c7872b5941ee04490a2853f0a7c2cc4bf597ea04026d6cc3117ef171c6174bf5819a0a025baca3d16e92a665698dad15d905e60bc8a9894772fd45fb85c7147541de0b790ed2a523f6a5e3d37d287127a613295368cb7196c679499d933a2f1c4f4476ba0621dac7b74ab7956e4b744bb5019abde538a5dbc43120310d4e1a9836b176d41be837824f04aa1dac7fa506f8ed63ae675c82511da93ea67d48ef2a03310cc77a5013805a380a7c1c439084e3e0a59ac0bb034249e24c0cb351301401e1b092b898bb31748ea50019e460adc7dd4fcb856a0aec78f4fc581363ea27e0c31305153ed6188828a9f5338341168eac8be339b40c38e12847f17c411f4f0195f645b412443d58022006c1ea4ec7a0da19b42104a858e7a089a298ca851386279c29889de9cbf07a493280ea9cb7250c2378c6484df09bca534aad89562ab26f5c1c92515375e1f88ffb00713276634894708e23272296cb5716da14b45b144798bae11e25f9d28f1cb505ae3a3816a8d2708ac3494b2da63e2fca21bd125165903a621b80e8954b09446eb434d869a2a92122c0d1048932c61b88cb08beb17d46f54de38ace378a3c7c1e50f1d11e63ac8478906b07cc41a4e5b974655aa71dc4a723d105ae238816a90c70e444314a2596f2289239fd3cb0e7d1cee21c944489ab1cec26a4cb585da) (ReplayFast.packedGroup 6 0xe24d9c2b92b79265618391d89323452c99749798d1e3d3a4bbc053050901ce029807292e3302481547c384ba08b46aa4785894e31ca1abc59b0b620f949d740a580ee1f0c3c2916b236e02941ab857692db022c955484f8062506c8a1884f1ac1256639387610ad1253e6e0955492470f048a4901291ff18f465448f1a31a3fec61048cb80720a22464c7271b2522e69e293dc90d757141128038907310c492240eb83d203aa41ac01500364d8ca2a44259f0610923f6cdc9050906f65f0951081c306f407081928fb3395437c8e508faf4ddc36047c991fe2b423b5c36d02fd1d96029871f8066536a37fc63d0bf11b7e0b492468d6f25dc35b8979251225c235bc6b70c6e1af6029828a8d6f25dc22b89708d2f1b4c8de435996ca0d6233ac281054e215a32ec7490dfd16263eb87d90faa45ac2c488890c1a19062e086768c432dec2ddc24d0496035468f4559925a026c4dc45519b662642290c2b727dd13b613182472545137e60b8f011495132e0298fb4844f4cac5c78226887f3004491847117f50f7e603847112490b5600a801b00e507ee02280da83e707940b541eda29e42ea0cbd5e11f52094c435900e82f3155438640b1816207b4838410187be13b41f140f793722f4c6158b93187103d65758bfe819b22e4a1640ad85aa44140f040a9951e19bc56640a78996554a038cd3d157501b68eb83e280cf382421e8e5480af1b7c8d0870480a71e1c029886900ad014e02b93b30002015c033805303e6432c0809293032e474a033c05300e2033202bc05701f6029c02b807100da019c02981f30002205c054837901ee0a0497494c3255641ac883801d087d02a68728056814f015c0f98c7900a5015e054800102f214840298df10622443c05680b1014e07cc02b946309be0a040a580f51a3e4ed49258173147a37d418a87c10582578c2c684f1098e51843188da51b5a2a9202bc5210622014c8878179016202b400084df280a03d49258d1f276a4b4402b8311062a284cab386052bce07ecae58ff889bf1484188805309be443a290d1a300a6033686580cd23a51476140830b044114365cc88f089bf1fb415341798152033407a805301620f440c081f30002468c3e088c9058244049f48df1062216342c793b52496347c14095531b4a559c876833702f22a64a5a8c9b06c2579c4a7860718b105e64ac876a819b014c0f981010a1a254a054c05303e61882029c78701524ecc02981f301520334434810080a702a49d9805302b602a426f9130819304d40ac40a98a3a032413c81f301520334036805302f2496400e807100020564590813b01f610fe36382af1706082ca8e858f1c0a554c21f90868a3b02a406481f300a62c840bc81590276075c038806d00024c1c10586c70b1e554c7c98a4518362e0417c8a45160610fc6728b8087370b8c34b92a482f302a407d800100a602a4033806d00e203240a3851d07360c1c0bc833706222654a17820b0582579c224858d0c8257dc223451d8192137e188828081934394054c05302b6014c29081f30a3a0c445fa84df0002055c054828102ae04dc8d5929325ee0c4418382ed006a0b04a3190c301911486162851da346014c67b450d87522fd226fc05307e9136e4ca8fa70dc21d5438340c98192439c22440c981922b02233c29d1b150b2e045851d1b890afe2f785b483f7415c9798fa480a7014c07b81fb09fa13dc029814900e201b403381f3000203ec3c392ab276643946948d07055e162c2c694671ade4c3465c871f088e41cc15f855913663e3485190ce857f57dc223863083f70b2c278800100a601c42f3814903e603dc3c381fb1ff2341c6b78249158107ee029878701ee4aac07d82cb09e20524038806d00ce07cc00081fb243e44e46838d6f0bce34a42c68cb920e6111c745824917f907ee02980f7059605240a981f3057e464c0fd80ff05860b8a0fdc2cb057e4b0c294805302a607cc3c3814901ee13c400080710bce01b403384e103f619d46838d6f15520924793822b143d07ee165805302a60afc8c9834303e61e1c0a480f704f203ec278800100e2179c03680670cea341c6b7843f21ca0abc6ad894d210e07ec5c082f9183507ee5338a65145e29845018a690e961b640fd443f9826291215fc0530f0e03dc0a4815300da07cc1408d07087e0b8c55c82bf1a3110fe0f980530f0e0b2c27880f70292341c6b7806d00ce01c433a92ab02a61384000843f21ca34a4707858b0b1e3694ace83870d361c0221fca45132a304c26d42cb80a601c40a981490a0210fc07b930900ce341c2338225147a16542dd82cb09bd119e984807103e645540958115106a4f4221fc05302a601c43bc814900da019c07d80f70f0e4aac33a8d0721ca34a4707858d0b1e503c165850d0ab611344398da5188d0cde84989e0859707cc68388ca8257273c8aa40c997fa19045e68c191362301c1af812a80c7515c57a8a9680a703240298aff01ea07cc03182cb0276441c8fe83370622468a19bc081066d0b2e064805301021af4064805301021ef457f80f51aea0b2c21f830b04f21adca9488d2887f0324029808101ea2bfc6ba814b00c60cde00091ff00ae00d40108175077d018e06480530002018c09d84f509e2133426391fd032e04ec8fe80f515fe07cc88386b708ea0374140825d2232)) (q (ReplayFast.packedGroup 6 0x10461169578872f4ecc0ad437780a64f621b0cd7b0e72056a1a6caa1049a01ac0a6814722cd0bbe5cd912485cb07448768cd08513487c5438891211909ce942803884db514490f82e4848b482c172424382d631ea113cd29007107762c58222815302a456541d9a0761bdc81b41d7a0224a920dec1ab19c6426439487ec83570a2c140862904ed068e0f5815902b6089c6f4415d9a4251840d34157989a31145da8b8506a2310a068c1eb00de01ac0a381a328a902ce1a68b290dde154c1aa83611645019602981eb09fe056409d80651a5a021414582850eba0cdc364868b2705019627f805300ca3f240ad406580ca17542ed81eb09fe34b491e80b300a613fc0f5806f24b24ef48cf8689048a0a12059c05300de01ac96881eb028e440c0f0406580a6570418b893d03d607440ee84ff25261dc4029806f010a34b4ae08315062e02cc01081d707d2019435d85d50bb6036c13687390dc606f2059c0d1051102160f58053072e05c404281ab0166055c68f81590ee20c5c35a86bd0bba39ac31386292286036a059c1ab010a05740ad8e79010a0574059815a82bb021413981ab03ae07ac696817100a6051c91e8da729da05741a082771e2a07620aec085028e369c0ae836f29da06ac029828b048611e20aec14700a637a40ae923484e706ac04293b309a506ae04281ab0d8d089e029815d806205749ff41df95a624042378ada83570c5c029828b010a4e9a059c3170d79028e0298286810b02cc27b84fd09fe05c41cb81eb00a6200c04280a30356077c5cc850d0aae0dbc3758cd71506104491d921d2a021354107c9a90515077e029808503be487478a80b309fa06ac0f5808503be083c2ab86eb00a613fc27b80a319ae11ac90e880302e20e5c1398227061e04e4a8a88d11a4909ce2c78ceb28f611846ba4227872e02cc27e81ab03d602140ef820f0aae1bac02984ff09ee028c66b8fad2a4e0bbc9fe84612a0243948e9420f82e20ddc2a6919b034e553407a41df835602cc27b84fd09fe05c41cb81eb03be155c3a886e112a1077e04284f702e207ac1cb84ff226a165490f8c3f00a613f405980a30dd6335c28f841117120bbc5bd8035250106ae02981eb09fe13f427b80b3010a028c0b8839703522d440d5883525de0dbc1bb81df041e487c89a8c3f106d083e029842b03d620d427b84ff243a083c73080170b263f342f99515044e137a107c42b19a2118c6a58dbc83bf4bbc0ef820f273a03d2107d39b0f661cc4730846283bf4bbc1cb921f226a37d42c988d32736514c14240a382e20e5c2478b99014620d424691cd0dd6509c93f8595226a3eb2051c48f072e028c2ab850f06823f1c07a91351afa164c9088cd081eb118c2fa8464810b02cc27b84fd09fe07ac02981df091e03d4042850c81eb123c0b881a9106a10ac24683dd0dd6509c7d6927e810b077c07a81d709ee123c5cc80b309fa014c0b8839703d6028c1a0808518de54048e9826503f503d627b848f016613f427f8171072e07ac9a88d6f2aa60c8ca1385950b1e3eb429281a501e9077e05984fd00a613fc0b881eb04e62e24835813503be0c340d5843719ae155c5b2828a83bf4cb41b7837306ee077c2ab86eb19ae449462b85970b1e105c009820e83bf0ddc1b781de84e702cc27e805309fe4cb4139836f06ee232c0efcda503bd232e139837706e6075c05984fd072e155c3758cd7010e52c420b95010b1a498c8e9427383ae02cc27e8171072e07ac02981ab034e10dc59a872319ae00c42ab90c90dc2466c13995009007014c35c8af51005137e02988ca816707ac02980b3171205746c784df1007047c14544df80a607ac0598b8902ba363c26f8a6b0515137e0f580b3171205746c782808167014c05980d91e2a014c26f80b301b2200a5bac17103d60dcc6a184432501200e57a828689bf02cc3ac8af501b23842059c171072e07ac05981a903560dbc26f933f09fe014c35f884f2191137e02981eb02e202cc0d5836f051502ce059836f0d7a1d6470a811f8d66047a059c80304d207ac0b881a70166200c06a81d709ee362c24784df09fe014c0f58171034e02cc1cb8b7489bf13f427f815309bd200e0f58171034e02ac27f81d709ee13f40298803240a07ec24790c909bf1afc26f4b7da28607ea5bacd6121912d961bb8aee95ff0c5c61f881b00922fccada4af5862e37fa1a7c1cf03a654120fcc1f9076907b61a791bf2bce2bfc402880922d62d940f680e9200a3eac7f781ff0cae2bd25b2cee71de63b247ee8ebc869f2d94402880b0faa21ec1a78b75049e3d0c0c3906e96eb3ae47628ea5063a14821a7c25104aa3a3c75c906f0962148432b834e96cb32b489f8ea504a23a3a57fd13f237d2bd689f84b11be6202c300915695d73b94574c2c321c92aee8408edd20ba3d7c9c7907885bb045416e91dd00412a5e1128595214927ae1c78a96848b16648dc824482830a6c0a0495b976e256a474c00111d2027c4f542d78e4e0b5c62e4ab9a2ca0a1255bc6551b292a963a6830128452a5e36c85651bf529ae3ac92868e4710ac39180ba844f487c90e822694c3344451a83011945296648785909477007400982411b91287e16091a28cfb44fc15c867d1015023e047901105d1284e2589226940710f433549f985820b4ca2449cf830e1ada4dac5e723ee) (q (ReplayFast.packedGroup 6 0x37e03682c505820abc06f8111027e3db40ca82ef1eed0e862fd8efb1a410bbe7a386570c8a44b47ba844305de17ac2f78e611e6a0c8c69042ef886e3dba0cac86901bd04fe08880df058a01b42f6803521ee3ddc32284270dfe3dba088c0df006a0b141608f470cae080c0368307027e04447b690f7240e3ddc79185a50f6221bc99b8f6e82230b1468a80df0222014c9a7803500d600841628d15032a05d49a78307006a072c87b820b240e163441141958bf63484a4a8b752ad104fe06f82c51a2a17ac2f783a11e69044606f8035058a0b040368073006e006400d804b00923dac79185ab1ed63d1c32b82031ede10c408887b110b61dbc40c880510261bdc22883bd079e3dd47b6849d09663f0c7b841118bd617b42f78f6d1e6a5374690921d1d5d037e1628e95005a10f41e088052226037c18382c11e8e195c1018f6f02223ddc91e81530d163c8c7b984491ed645fc6878db91b763dc42f7844f1eda0bbc79a4111858a3a54016843d0782201c87e80df00da1bfc31e85810b921aa40a98f72821b039c7b740df858a3a5406f8f351c4a01b403b810c81bf0b1474a8e2500da037c8dd8f6d00f204364368f6e81bf0c6c1628e951c4a00941608f470cae344c68b806d055e10f48968923100a203c3ea8789052a003408681cd02224b2406f80e5118101b6162806d027e13b479181951eee4ecc4348e251d2a3dbc01e8cf4832b0b1409f82c11e8e195c1018d1500da0abc0ca8e251a52163430183a187423482301c13f058a3a54016843d078204fc16282af00da0b047a382030cae065471284ed1e461694402880b0f6221ec300867b02a611220cac4ed1e461694014822d10fe180c74a809f032a181c4764603a9ba097461d84018c7a3dba09fc06d09da1e1c12a82c1027e195c7488f1f29ba21a43e0825d1eaa163469083a1214e388209fc06d09da1e1c37c825505820abc09f8e911e3e537443487c103fe09747aa858d1a420e847108641187504fe03684ed0df2095416282c1055e080c2008029225a180c320869f027e3a341168c3b23f209746298fe0827f13b43c394dd006a1f04040825d04ca16342c78c3b1a423cac1918f271e5250fc2458765027e492c897469f8cf6485c4504603855e1004014912d00da13b437c82c505821ef443487c11e5a3e842c6858f1a420c6c19186030b563dec34f867b1112223c3ea880d27ca51047cb93151f091a7e1249585194d180e690831b0102180c12493150d3e17b47c247bd855e1004014912d040601b4276878704aa3a8c7468ea121ee00f40088013002a1ef440184a51d3a1aec74f93190a1e3a5c74c8e9b0b5611442f68818900743dc009825500da13b474684010df20abc33d8603111e16ac4068e9727620d5c74f46bb9d3a313c248864d0d761cca200c25500da10043ee93b310d2380a3eec7871c5e3a8c9a787c107421262200c06d09da1e1c37c8255055e10047018e8d1a5216942c6858f1542484c3c3824d0c063a74a1f93308c07080c33d8889111e1ec46bb880d0c0600141e2440180da13b43c386f9058a0b0415787c1010216342c7824d06360c8c1d08e1d0b4a100434f85ed0c06389c98a8e2d095620a4384d21707791a7e60f87dc88032bec715867b022635dc44443a1a9ba099407d949502e24cc20cac0290c824fb2036c2c5106e024416082af05da21a43e088030b1616342c78709040209442f78d171a263d1c68a865710ba3894322912d1eea01b4450880510161ec42d285a31e463dac89481b7147a4ed4182887b0b3e195c33d93170dea1bc434f85c510be1e7c3fb819507422572036c5ef0402112424e8f71262a3db403d84272832201488a87b11ab210042d18503089e01b47b5485d9a2a4d3c3cb8995083a3c8c2d29335100a054c22483bc905312ac37b867a8e130b1441b87c10b1a162c4348803006a0b046848f351e621be410186570e12387c07d934f0f2e265405a841d1e3a36dc2d288231e7217b442e916b0c1a18f479d4823860e1e5c07d844327aa350c0d581730762106c73d833705091c261608f310cae080c1628f350df220dc3e0858b10d2200c01a82af00521c24896825d1e7e208c320c6090bfe4524402880b0f6221ec32048238052342461d8f1d225206dc9da925d1e723cec2f688388e1300a4162883710d2200c1608f310cae080c414822d0b4a21fc06e82850c6e23b43848603104521fe01e822d00524b14304866a906f46fc12882551d1d20a678e8281060a0d12401cf7704a23d023e2cd3b0c0e1d1c43f45dfa2623d3a0c2c61d04c1060e2ca92cf044900ee03b886d0bde06140c1802522ee17e48a485df0e8e201406f910d265e187432388850386041401d87c483bf2a6400081de8f670b246d547958a9a30323b2c1a1014e4ed239ac05301751b86029940c869f07441a746df805231b2364c52f0dbd03fe0fa80fe866b1cd419a43b98eaa0ee216bc73705ad06de02681b682eb05d44b5426f809a09ba345c3e90ec91a264528ea68beb074466e45dba6b256a22eac43d21a10e561ca9158866b198419a455388724daa292c5b1247d120641484808a3f0ae48f4450d894e25f486e44f7947236e226fd0f916b1134e46d86b713ea239a036c4c700d911ae0f5945488cb1d6480b44638f2a291a230c1ad05f22c7a21bc4310dfd) (ReplayFast.packedGroup 6 0x203c88690f300da1e04164807b1e5e08b401e88ed27be45cc02f40dfa7c2492c59a40bd9c6200a47d28f91006a3de47ab80bd01be0c6c1918e611f0e107c1e08e8b100a0fc41fa87d527ca32247cc81032b9d037e7c88d211e860c745168a2b085e107c1fa8fa314623e1c2b9925d24d2398205ecf91006a3de47ab8001287255a405c833b1e86020c18e8f87083e28b203dc4ed04423d0c12e831d00f608fa052c0031d4a001c7d280051c620b141608053014a091c79785a5045a02f44919499100a18dc87993f1050902f620e80f31fbd029600280031c620b147bc8f4300ee093c4368f9080db1f548798b6b16023cbc2768f4280871bec255869e800b054c0038003058a0b041578f9f1eae3de47d286570d5232bc98b921b1112001401687d5052a3a9487d831b1e86545c3e04007862a000c05e8f7d0b3602948fb8f2f0086179c2f2859d00da3e7c7c88007195a201488983cf0966296205ec0a500060b047ab865700da166c15785b10d161794718869d0179029600182c11eae195c1628f7900da3e7c15780a51efa1a2c7188f91195e4ec4402880b0faa21ec33d80df05920a441498355001a21a44368ea481bf3e443458e31147a3cbc01e886919ea3a92052c00305823d5c0368f9f055e02947cc8497096a45fcaa78f2f0592480a052c3c7058a0294a2580031a7234d41608f5700da3e7c2df8caf01be0164183923d25123cbc7c880f9077a107420f842f1f0e35247d140f98cae080c15782ed100a202c8898d0f10f636e43b493170cf6115425984b90d4a1b4442f90850f7208d206fc06d07dd029618a80a4817b32bca2640a580060b047ab806d1f3e166c16282af0e6647c445585e11e5e16742d88f7d1f2232bc8bf8f99014a0ef4656841f085e3a947c393151f4502967ab917f1f32010c32b8f79100a202c889887b26fe0f3c33d8f8709661bec99e8fa280db000c1ab800702a638c47be95711f21001e4348ea4800701b406f86f9000610f4016800725fa184a003c2af01be1be405e8003039a12940528f8b01f2029415780df0df202f400181cd093a00b4896843d000e01b416282c1055e3e347c48f4d098e06547e18f3b022e119c8dd40f9814a000c21e800701be01b416282c1055e3d340ca81111e750296001802d087a0f0431e8637055e037c37c80bd000600b421e806d100a203c4058809222621ec8b580a50cee184434e8581047a04fc07c8e2e827f0abc06f86f9017a000c0e6849d000e0b14160859b0e6617842d88111027e3cdc79e8e1f007e0f3c259933c847b18f415780df0df202f400181cd02a612949d98ca4839b19ec90b88a2800702f400180df0df20abc74d8431039a1c2433d41cd800601b406f8e9b08621be42528e9f039a184c43b880d2292054c70141cd8006129474f8007055e01b406f82c11d223a6c21881951d1e07342268e9d0a1e339c31b863d1d46166c35f947f0ade1aea0e6c2c1000e0b140794111a376314c191954281f3039c01287810f12017400480f881e74e7419191ba817b161403680df0df20b0400186571d2210f405e8610800f000c06f86f900da0b047f080070b0a195c3088e91017b21dc016880d0781001e0018fe101be1be403682af000e19ec447888b101a45ac30885ed11463a62003c0031fc2037c37c806d05820abc25280071d323d2c7bf8f81032a3ce46568805101e20243c4916b0c22184c2c0863d1f0a054c87b8e270026039c0e68d76800f037c37c80031fc201b49bc8877101a001c0a98922800f4de443b880d094a33846568e9e800721a405e8003084e10c47bf4003800e03cc29480bd01be1be403682c1055e08f42128003032a0442001cd0b1e62000c79c423d806a0b043e093e115b216349dc8d20800f02f401a80df00da0b14157841d047a05e40888195063e001c7a0431f855e01b406f841d017a03cc0888195058a08f40bc8d230a5200d40018f39000f014c89740038cae080c37c85ed26f216243b7886f10ea167c2d0911510f619ec33b849d0d4617142e091f900060014003840319120e4418f886528d1044606f86f900da0b047a58f551e9a04442f686ff094a00a47a881531c41065637c85ef0aee21bc88687d5032910967aa8f851e820c74410423d883a02f404880df0df201b416282c1055e08f4308886f10ee44343ea880d084a3d540ca8f4122921f72212c06d01be1be4308887121fa0b0415784250b06195c7a681110c7a19a42e444258c2221d443d88bd0ede19dc2e28a00847b17ac2f685ef1f0a3dfc79c863d0102234c6908af300024a1c8748dca832b195c11e413f89563cfa079c0f3017a1112079c2c5017a037c036870d0df2109456c40bd827e06540418035058a1f0405c80bd0b1a43b40794195832a0e86a68931485df00d492e419585820b1409f83a10106315419d8195006a037c37c806d05de0c743e080bd155e16342a68e6085df3cec79e8431093a2b420cac2c1027e0b1403680df0df20e847988083006a3d34218857710de444c0ca84d1095612947a98f51262a143c41685930be6447c7a48c7f089e487400d8db904463c7a0cacf4d08622b4209fc443027e06544348d5e832b110c09f84a5083a037c37c806d09563e347cd863d0c2621dc406914902a638b209fc2c508861c3406f86f900da2b8a088c8ff1e99)))) (q (q (ReplayFast.packedGroup 6 0x736259848482eb0b1416095e7083a001c0348003227e202c43d880f0f36201441887d50962011416282c1055e05d482b8e55032a062c0af9055198a110c7df83f507e22f7425984c7090a413a0cac4b118e5044625984c7263a40f2021c4b10252040c37d80430a82140c3288490815f0c1c51e4047898e1f043c3858f091647342a58513022e492c0e540078006001c20e913f101e1e6c258845a800f011c17682af05820b14001804500d2001c0c0841d096244fc405880910f645ac057903920ae02941af82511fe65254a6e827909b62f3a057c1092b79011e15782c1058a000c022841d008e02bc7368e531d0e1be4258913f0cae37e2057d13f100a203c40587d50f3621ec0578e7702ea3952057d13f101621ec31e802f0962074c97987d8808f0bb415782c1058a000c0228069000e00bc20e9149100a203c40591130faa1e6c43d84b1015e04440c58047198a080c160905508864104682903d27a23efa088c2c1058a579c20e806905da0abc16082c50006011400380af0c7a12c40888001183104460c082ed055e0b041628003008a01a400384b1083a02bc31e8035005e52546e58fb3010601f419c88a710721bfc60c870b180e2ea460b87f1238e2c0a057c00303020b141608195000612c48a4880b10f6203c3cd88050faa0b041578047209604447f8949509da537406e8fbd04ba2e52036c22d11d9001e20e80af039a44fc402880f101620243ea879b10f645ac0368007005e12c4023815f040718f437c81d3856620e2003c00701ce10740e941ed81ce074e258897080db20bc017818700da386c25880a4839b17c48a48189032b4bcc8184189901621ec407879b100a1f540c381751d9d02be8f780af199642a2057d149100a203c40587d50f361e2443d80af030e3b4c0bac4b1008d02be81c90bb1de602bc2588657021236ac29088590d0a19ec45892bd0dea1fba0afd03b030e3b5209fc255014902f60c4818b005e3bd46ee8ec8816302c40c581891de502c658290b680d302f42cd85b101621794184831300d200044348e79088e46ec51e828103562784a5740f9866e0a02058c59b0f820abc16082c50006011405e835701621124034944b089a00bc94491ab294a156ca9e850301f24bcc81940f98216057a058c311017a01a416285b106ae166c02282c10f82512c226844701620c8c14f91e316364ab40e2857f0ab502c6226944b016239fc1e440b186963e4c944953c80d302f42d883570b3610740228003058a0b0415785e10bc61a7418988b901f2037405887c124a201a4374813e80d31124034413f978a2e82034c97100d1044637c8251057d03e605e859b0b623f042f040bd8b361f0405e40f38a9254f205ec0bd01e6138416082c50b36132c18a85bf05da03e408894d5089a111c2a183f72512306c60e8c150e8a2864425889728120c1c5c041118302138400085bf089a111c60b944b0ba654f42ad840b0dc6166433283110cfe438464c8a63154a2faa07cc4b1000502f62658315017a488ca6a9289137226ec33689b0817b03cc27082c1058a000c05e84cb062a00042df82af06220c1ca5280f9134223744dc895f131a07a43428aa481f35294a25844d088e156c19191bb0d6e264c1cc8c7281e701142cd84cb062a0fbc9ae91f507de17942d7935d07de1f3c5df929319e61134223890f08d214548d0801d1dee305a06fd21d1779035670482551ca902f605e808b088d02f60e8859b008a02f42ca8597134e11a431386910bc21afc1f740bd889a111c28b81d303a2166c0228d47134e2ef46da85930bee1ce42f283ef060e13d45ce40a58df2347203dc1cd0b0a16d2023c1090cae4e02022c153008e0114019820b0b1a0c1c9038003058a0b040298311028e05343c386bd24f2029405e92131542093403d83231a3e2bbc62f881c817b1af414086290356372445a895302ea0d1c55584a90859029618886bd050218a40298147008a0534019878724f2082c2c68307240e0b14052806b2512205c03d8dc902ea264c3a988c680f71e1c909834c808f0b0416280030f0e11240228033041616341839207055e014c1888147029a1af414092790c5231cc8f481810206042406a8dc91d920d3462f40458066082c2c68307240e000c02380fb0622011407d806b0f0e4d3c5b780210302040c258918a808b01cc8a182d5008a4f4c31081aa808f0c4416082c500660c1c903820b0b1a107403d8047277a0b1401982c1060e481c105858d083a01ec023806b029a205c0a39289088e11348ce82811966573405e4047860e0164176807313e622ec54d80190036011c029831111f62ac418a81e915961d341d387fb0ffe1eec3fa8231046a16941098ff90b8e2a043148dc90b76093435b832315de2b145668fa709f228648c295e680f70b149d982c109960004019820b060e481c1578447089a467403d95cd29b6012c9448311028e05341408817196602f62ad953d02ee0082052c0010066082c2c68307240e0b140398311008a1e1c99881ab28c22bbcb02407b883a111c08881ed203101b60c3836b1c1212c432b805f9bf20f0a003d2f31d91000e18a800700060b1416082af000a3d5c7bc8d371f4a38c432b80a5006a3e443e0858b0b1a163c0218fa300be3e1c22180bd01be08b48948f2e80bf00a420f83c1100a) (ReplayFast.packedGroup 6 0x11c494180c30c3a318c3fd87f7076e1f8c3e68c85231e1a0c11b866f260a2d545dc8a0917160bdc09882cf0ee60a34a46409983ca043c918874309f607dc0b486d30132235c5898bed01860d8c5c99283256e330c67680e70ff61ffc09687bb0fea056438b850b05da461453282310b4a08d2087c38d07262bf204cc4710da6079491887270e864a7c0a18099162a2c2457e83b706c64a0c95b8b0d0fee18e425e40998da605a40f280c30c3a02641a5828306c628245ef8b77076e218c5f34099818605a40f2810f18d223645f783b724da2e4c95b8ddf19da322c3ff8099020a04bc3fa80750e2d043e30e80c30da605a40f284fb03ee043c3fb92830cde2f7c59783b716422f9c4318b76821f187406186d30f9a211c3b9885f231e226438b850b0d061a149998041021e207c099415fa5c607c40298c1d136230641ef8b33027f305484f8ac0822f4b8c029893b12922ccc4a086d3022e24fc1db8924822f014c4a289050c3a0e4c9718949253e251c3a281f111c2050c341885f0fee249422b8111a506247206acedd07523baa05ec9310f921ada057c53307f101e600191a280eb01e43b640698bde17e2033d32709b1017e2d990be8087000c872401d800644c2003c109087a56f2001c00725e6000a003c04500060b1416082af003a019c0038e5110d2010a003c003004e0b04033801d0b36011416282af05da12c41e1880b108a001c034805f06ae139c81a405f9ae235cc25880270786201488985bf205a00fc3b483cb26363eec30f85830b52533402f869d0dea1bc48fb8dd909c20fba034c003058212c4013806707862014003880922d6202c43d9113003a0abc37c805f0b0601a498d807510d23b2a03ac43d027d01a615780030582019c37c92190d3a12c401383c3101621ec00e859b06ae16c403a40078582000c258802700ce0f0c405887b003a166c157800706ae16c403486f924321a7403ac5e10c6e074c82287850582000c25883c3055e01d40c44069803a001c1ab82c100060b1415790350a1a01d40578ec8800f0b0400184b1004e0f0c407879b003a0b1415780070f0a22c4a39810300d202f44348ec8817b0b041628003004e001c15787850a1a51cc25883c3101e1e6c458810300d202be073903080d312cc16080030962019c15786f9030e017c3288075239a3b42003c5670582000c258802700ce007415782ed00d2001c37c818724321a0c05782c1003a21a476740af8df2017c32983c3101621ec2df81d30c7e18e46ec886919e1001e03485670582000c258802700ce0f0c405887b100a444c00e85bf058a0abc1768d71205a00fc0039033110e2adc25d86f50de237642d3903108aa0f32003c2c1000612c401380670786203c3c48007058a0abc03a80bd1d9240dc8188dbb10b240bc7f7850f273901d6434801c80d3000c25882af18e5019e00e85bf0582001c0228003058a0abc176903b1caa360c6c3802700ce41441ab86bf207a12c41e1803f100a203c889879b00ea0f3c2598069002a00d476a815f2746413c057870d20aa06bc37d843b139102be6c2865f239a196c39940758962160c2d485a7299a017c3a286f31bb101a687b801c80cf000c160801d058a0abc3c2886902bd010e25886f901aa3824033807a803b0b040228003058a0abc00e804300d2414c11f903880d312c401783c3101621ec03a903103b201a203ac4b1005e0f0c405887b0df208fc0349046808740ec72a904b20aa009c0c5849b209e10bc0214047a8764afa00ec2c1000e000c16282af003a01d405780472062412482286f92a25011e2588046815f284c40588450962415c82886a909d501d600182c1008a0074258802f000e0b141578075021619544f8805f015e06040af903b20960dac1779041083e2af2057c655021612c401789f100be06043ec86f9207240c4218863d03da30047648001017501d600e82c1000612c4003804500ea415c72a904b209e22845fe88050866107c8898ed5208204443e0858f267901d65fe843d0862109c8218ecf074240fa023c43117f9007600184b1005e001c1578a13100a203c40588310f3621ec023801c80d318f40e940478216221c24380752279007600182c114262014889804507e20fd42588007008e415c72a904b209e044400e904117ba107c7df822d14a500767e1801d1059011e00182c1008a0fd41f8802f000e0b1402390391ca240c4218863d00da02bc7dd4047942620248b5880b10f612c401782af0df2486433d869d0ca2011c21884272086562c81f4047855e1be433d86510b0a02946f382510c6e011c826863d2085011e2638c49239a3fcc08b8467077d001e022800305820abc20e8069000e44fc258880b10f605d497982030df2458c33d8651047e011c823823d2085011e15782c100061074034800702ea01149798203047e00bc37c84b1227e202c43d867b0b0a379c404916b014a09548b1863d07ea0fc47699053008e413211fc4b1031631ca101c2c500060114034800702ea4bcc01782c12072080c2c286510caa08fc2a9863d206108fe8199037047b0fd41f884c7008e4cf42234203858a0b041578003008a01a4003817525e6394420e9039227e202c43d8805106200bc8968d45206e40d41f890310c7a01b47dd8ffb09da09747f791b11d92110c0238bdd2066)) (q (ReplayFast.packedGroup 6 0x44d2187c78725550c263c3958285ef1e1c38142cf8f0e3702162c78727b50b063c38d7c857f1e1c6c442b38f0e360214fc7870a310a663c38d74852b1e1c3f242938f0e35ba148c7871a9d0a0e3c38d6884e71e1c6b242618f0e358a12fc7871ac109663c38a94847f1e1c883423d8f0e33ea11ac78719e508c63c38770841f1e1c2e541e18f0e0782101c26b2a1107b63af854324ed079e4928ac1013626c20edd1e5002209ca0ecc04b1991070e52f9297228a323a0c9c0532929062e18686bc8313062c186830f0d1e014c10781892261062e0c48c3f03161d740c98d250e7a09ac946881a832707d43ae8139187e482419a82690325062e0c58139187e0c3c34781d9010a56845a0959123da070a0ecc78703124824187805307060e043a88ef10aaa07aca9687311a9e0b54a8a419383ea2bfa0c5c189061e1a3c0e1818b233e1b143a8819283870624187868f12f236440c9cb41010a0e0a0c5c6b9031230fc0c591ed0f0e0624904868f00a6349419483830702353c38081eb1069062e61f85b30272482418781f517e606dc13583351a49062609c868f0312575418641898f0e1a3c9678f9d187e482418780530d7a1d64a2c956f1be2477c361920d0d1a175c9bb8869091e1d047e7835d0ab6112c31a407193261adc6778070830f2a34510417589fa155a0afc78706c1056631880012659050e3c3864b267104fe3c381eb24dd04ce09c917a825b07dc88d4117805a01a2089c787109d043e0f5881680f70aec21e86f900f5043600182c681eb000c9314099a43a0a02022d21d18a603d2004c627243a442a002cf79008a02647bb8f6f000a3a54656880922d603a42768f34800b0024712800500123894872878700123894022804900623d640868149029e35a401082c70532481a086c0091c4a02647bb8f791ede18f42188f730d5e1124872872d055e160c2b14005800a468a04ccf791ede00247128045251e097402492151e6a26444348e94808b002471293b31e463ddc2d29367001238947bc8f6f0c7a026474a87c121ca163402282c71eb21aac115825910ce127412e8f7111a6154204ccf790c7a3c8c2d2936700123894a4c822b1eb20014872400981323de40868e95087a452440787891ede039c436885900123cd44d784ed1e46043c01e8f79021a3a5421e8410821b00a47bc810d100e43f44348f771ef201e47ac86ab045e10042e740999ef202642768f35106e0804434807923463ddc7ac82af0d5608bc089880721fa173c2e686070b061902089cf79005204368c18f6e81333c8c04c81131eee007408682291eb1044e0148f79022601b2086cf23007a3de44348e95021a280a04cc03d1ef218dc3049149100a43cc08b8f5903b608a47bb866b10d2026208bc03d00a600747bb87c30509044e2188f6e821f08a47bb801d1eb102660868e9480eb014c62f40418f0e098c196828107560eb41a781b48057014c97181f7253e00ac95d85290a86010404c810f17e232844a48c950e9a01d2087c099008207dc01592bb0a8614a49448053124a2f3460a874902d2330c56040c78c4e14946a5409980564a240f889b0808300ac94481f1136200ac13d81f72576150c2949289253e4b8c0298c1d1606249460a8ac102d255443cf945b0fd637349578ba8805707c4015845713624b0c2a1809925c6307409f8c1880570264020929f25c607c401589d913ae26944ed874508e207a44d889cb0d9e54ac599852913a2274c34180c7074e0c044b140c793b61b4c4d2838d02861fdc42f863910564ae2015c09925c600ac5f88c9f0e9e11c460e8c6b0d9e2ccc2948c9500eb05a46618ae2805700ac03a928317d901d604c802b250601d484f8ab480eb00ac04c807508e2031c599928317d100ae04c81e500824a7c0fb8143083a1fec3ff87f7107a1f8c3d2802b00ea11c4063921d16660f1c60a8be919261b3c27d952b071a0d8c2948c8501c21a0c3378b5516422e2c17b8131059e1dcc262865926f6044c0b387da818f014c63183df0a861b3a03acc910a861b3c60c402b8ff222343ff87f50f4a1fdc94f8053028605a436985350e2e2f04aa883f71f8e32743a2802b11ae2fb4633838d06c6114c5af885f0d024612015c47b0a6a0794029847107be233c5ef84fb24620d8c0c8872717264adc070802b021646bc6768075025e318204cd29f25c607c402988e1128e25244a2810f1282044422b891d166e0264063411180a62492063c0531292031c470410f80a625142a18b330d9e0f7a063c0530221026629a86d302d2079c3ff87f90f4a1fd4446819103261c5c285865d0cde042c303872080834b8c0f88053083a02644708949128a241408b861d089e031c1ef84570d9e247459b85290a86079c94189410ffe1fdc6768b93256e1e943e686070322097c130802b020a01043c14099a53e4b8c0f88143083a057c22b86cf246214a42a18743021e02644ec89d7134a25fc4ed89d308e207a430e86d313960edc4e8868312c6217c1808de08133043c91887270e864a7c0a181e501322fc464f8b1719423254238812d24da0e9c1a5828305ee28245c8412d98d60edc646868302d2330c30e80c303ca1ffc3fb87f503861f3442f918f0db21dd42848a69096e171c552409983ca043c91887250e4e1d0c94f8143013232445f48b0f1926) (q (ReplayFast.packedGroup 6 0x117632b82b729990b3627682cc889f16f402a82c4884b083c28a919687c70b1c8d14245a2aa0f8c2dc824485df004400c89ed255103c657c82ee81bb117406e89c101e212bc078869d12c2312c4e2842501ba270434195bb113e20042278425253a12aa257c4e3137d1096212844f9346113c4e14425884a03c206ec9ad1386563406e44ab80a6237a251d21f0011035e3db80d709dd120e9db868688b3181c803444f8ec648c44d640dd81e203744d140f181e2271a06ec9c309e2243c06e84258602258206ec4252562016402988df01ba113c4de4425884a113e1db89ac884b014c46f89c505da4a743fe8881137a1094686896081e34a7c4e140dd83d2031406e80f122be4934389878b138e209422c92de81bb113c06e842508bb270c94489ac887707146f24429988e314462d432b9582026c49242899f8e0a24046835923760cac26a4427a40e104e0fa81390a0910461a68f9287fb1b0c9e6868f160d0fbe10786e306ad0f7628184dc879f0f2492e43c5944e156a1ccc511246a02ca1afc2e103c10d4638782848077014c4b94017802e00ea192c017222d0c4e00b879c85df005c3d54275802e1ea20dac27503690b961678224858304e409f4261894a12c42558f9a847b1c943a9939a846355fc3cb41f187520c320d0c60b15a5055e11e85e4802f005c2588d22802f09840f88cf91bb6005c0ab8dcf0582348a0abccdb0052068411883c5100a44540ab82ef1b7d08c601a8427062506860c081a51a46368c37c862b1af2198c08e87951b6231c462684271b7d005e0f88cf9006a09846ed85651a460b046e782e5030206840cd81a50462368c37c862b1af204740108017010236fc6b3842704a243d2172c03505ca44fc402911502ae0c4e92e8dbe85cb10742138dbf01f62cb2160c02f006a15942419581106220cc20e88891b7e458c041908b1b4509866ed8dd504c210e429f8855101644fc6914261895e348a0f8cddb03e2375437b826083e3376c69182c11b9e0b946e980910aca159c25881f10a1e349c64242e5805a10f425283c510162114252856709cd0b06016843d2b0107c667c8dbf096207c2130c565181610ec255950683e310a4abe914d19fd06661e1921b100e160c87f416d805a4e1a0abc42707f905560438412826f0c948f940a79c2a1af2018d253097613f427d803100a6516c262828a809707a455240318062012c8e540a3894600e2025c4bb09fa13ec8d3875f0062494caaf935d0096028c0a48d1f0dda08f496940a3897613f427d955f00a6028c0d5803902960a6468f9460814712ec27e84fb0b3647da025d3b3003a4322018c75f234e00c425d84fb09fa07c402586271a9645f4234955f25fd012e3af946d21ca12ec27d827b0ebe51b40f5925309fa13c48d383850146029c09b804b03e22acc029803902960a9c2088953052644ea09bc6250926147425140a784f6193caaf935d0dda083c8a9869b10364a3402540a3897607c40298dff1b1e052c208404b80a6206c5be80fe806312ec27d84f124a607ac01885470ae6029c025835f062618bca8584bb09f607c40f584f1006215cc9298547243e029c6fa8976809712ec01884f109f6487c2a381f103d6494c2b980a71bea13f402981d102e20e6402580a31a660fbc22e858d103615e49a540a3839e07ac25d84fb006215cc27892530a8e05c41cc804b02aa0bb40f8921f014e37d40cd81d1079e13f438590730146206ca3694331d1609240ab40a7896e0f6c1308171233100c609b84bb09f613c40f881eb00a6029c0a4804b261a4efc2c982e5035200c41d04137897613c40f881eb02da06a468d887303a20a4c6d2813682db12ec0a582ed03d615f439487270e860e1496184f109f6487c27e925303e2014c04883dd00360b04027817102e6066414984d90f6e37d4876859702da39a46d2810d06a255945818137018613442398c1889b312ec1ee804f09e207ac1608199029615f439392c309f6487c27e83db0b2a05b4086856887bb12ec27d84f103e20f741f0859305ca12ec27d84f107ba052c0f583852586014c49e81e0826f13ec5fe40a783d615f439284bb09f613c40f881552192477c09b941f1ffe45442c9859519a2029c2918e6089a307a4a8d44cba5121af2262c76328d912f6018819b04bd12ee029890f24f912e6ab0835886a30d4459744b785820f721a8cbf117ce2fa45cf835116ed12d6393922e893704ec8bd449792ee2c0c9448b10890f0f94004848587d600e200fc01f1a52056a233c23704ad055e0ab8b4488b70b3c184432182ce0c8222ac41d02a610dca8e841d086e2534115845388a610cc21e8fe688a73adc2188eb284fb074413e8d330b2e351a21bc797085f01f403f830e885b3ad421e8fea884b237c4de84711389107e3c38a9681a31e1c06842dd8f0e0b72209c78712d910463c3872288071e1c4a743598f0e0d62056c787015910063c38bf687f31e1c88240a78f0e029a152c78705490fbe3c3907687bf1e1c31943338f0e0cca1e7c78710a50f363c385da87971e1c5f043c98f0e4ed21d0c78724f106d63c381b487331e1c80a438d8f0e56a21b0c787212d0d7e3c3912a86bb1e1c86643578f0e3f6a08ac78702290d363c3955286971e1c7e743478f0e3ba219cc78708250cd63c389aa863f1e1c38043138f0e) (ReplayFast.packedGroup 6 0xadc00244b796a212f494044b388ba001415a8f5488bb0adc15d903888574a5465a801e87c747ac36542ef886223b2173ce8d1dc23aa2162c4e91ddd07763148dc883ab382470186ab08b9067e12a89ce80db000401a8021017201f49ff842b2346000c0368def0f8206ac2c582c1044902ae6f78974804321a48d18003054607540ee87c10b1e162c00091a3033e0434314806d0156488c0018def10d200d41fd9439004200e4123952703b2218415641d985de4a6a010c7c10b1a00d40f5802104be076425e812982e617d2010c035021a02ac20e818100060abc03584f500424a6c2478103144a025c554812883bb01b48d18003006a14da0eac06d2346000c6f78280833f468c03682c306e6067c01a8001283602ac20e80031bde060415788690f820a042c5858d0c5209340ee8dc902060754140922307f629ac1738a2483ab075404b41dd84d20b3c162406da346000c4348035000202ec0e593d3016a3ecc036807d07c609ec3e0858b03ba00e48a1830f03ea112611f938287c721a448b8869008e00d400080b500fa020c0e580bb27a601b420e8fb3225e468c00182af10d218dc1f187c1050206ac2c58629044a0b7c14b877b135201c400291c7096e371c0a784492706417c25985731d7e53322b9d0b3005e210a25bd4a92ac6292c25b8a0d20c512de506905d1cae416c7fb84b720b115be2cd801d136901b63138408805300a4036456783fe343a165c34b0595120600184808acb00741cb44018b3647c21a7c1c5069d07460e8840087f307441fc447f894a11fa2b1c39d130509b614b826c8aa712c433e40e183ca03821cdc139073510060e2840087f307141fc42e3852e0b8a148cc5d05be0a422a6c405133113ae2468aa8814739340fa827b21ca028a1a0c4eb00de27a41a045498a9223f456a8acf1afe2b5a2a4c09b0a8e245449b82f92129151e04d89350c0e24e2057c4e712060284472409f949e27fc53b85490ec6151c502827b14f609e447b80af14fe027c52b927112ce4b0c84f8552813f29dc04f803112cd027e05785490a8e281413d841d04f223dc53d847313fe027c53f86070302526a057ca770a9255b453b8549289e295c2a38a0504f629ec13c88f708e6494c05d89ff0c12259c0508a6703fa1d8c53980af14ba1fcc1db854d1e1102be239861b018a02bc3888d008a8f151c53b9173251229ea2abc36d2325154e2a18a728a93152435e454d88fa29b22a4ca772512293a0c8cbc1094206422a3c05311ed15063ab8cb125421c1a0c3c187141d14fe0d780dc831b06bc0c644a7803e129c04b45378156479a29ac96f17b6291a299c58b0b2608748634513806653e2069c0d30042144c3db452580a63eda290c4311cb9147694289968a334bd4289c08b03c106360c680dc8627396c623420d89fe3ee2072c0e50625065e951820d234600740cb406380c62a42234cffb29f611a2286c0532605142e9a2884289d33b5c9f582af000a12a4017921b07863d8471d865110163bb40818845268a13a2281c50327611416029956e898f1204029815b0876097a240c03302b5103e0ad805303ea10ec1edc03304bd0886110827b063106c626381b1278251d43e983db0586103c2404503901e1e0436f44d58b6213520ccc6ab033113e63bb88a089df06bc70b80dc89d701ac037898689cf027404f86b689bb2a1ca5744db9a66078226ac3e5283d0fbe35c86b307dd0a46107832905211346029846c879f29e429b8a62834b23ac48981a485eb0cfca7b42c7839644bc6e4425786ba08920dbc09b04ae46043e541a591ee248417a89188227111c83980dc81f745bc8b8932e812f3d7c7b480fb1c46025c31e8f670c6e21a42cd83971d260cbcab88f5a81f7025c31e84da812f025c74980fb1e6613544348f6681f7025c74984dd034a388c7b485ef01f6183c437910d1ed217bc26e87c110d2162c7b382c70dfe4a3412e910881f706947118f690bde025c749803504a24ecc7ac8f6701f61f0487282c3058e506c089858b240e06dc39d813922aa0c3c7b283cf17ba0fb20d2c0971d26137401a802909a221a47b3806d1e42468c7b485ef04a21cec7ac8f650586069492e8f5d133212dc7ad8c811479134626884dd88623da2268d149101245ac9b08f68812f025c26884dba7663d9a268ccad101245ac04b8f6901d213441638f331eb2012412a93371eba02349cf40979c46039c04b44d1995a20248b5843301d23ccc26d84d109da3c8226dccad101245ac0748f3300820b1e218863d1e42169401982c71d2632b4403880921fa45ac2e480e904163ccc2c686a924263d8c8ae8f59281e0c3a26cc2811aba2ae2163cf210b4a10c431e84d521ca3ccc2f7873b1eca13647ac82c70df2094447f8551155113666948f330bde163c07d80331e4207fc574941b034a220c7a28b6f1eba195c03e87ad03560c3c40681f522f208fc20844d59ed200d4218863d010213b479084d101f61f045b7858d24264d5469044d19c4640a403644c580a6426a25bcd0508a24be440a44af878a1582255d0e501760e2c7d38c5f1de63bbc31b815b095e12ac77385a3040e129401186a91d0112be1c58fa70502097405d8c5f1c1a3bcc61d8eac89570e2c7d38c5f017628f489182c91d92081c0028023116d0cbe2d8936c85ef088417b832f160d))))) (q (q (q (ReplayFast.packedGroup 6 0x30c07241f98086000c74382091c5209541298e6d1c8e38647298007856e001a0e4c46f25b1067e8988061a766007418684010b3621a487b810d11561ccca7285e1002a16bc030819f050a07e492890cb0e4a0bd20cfc82704ee0ab40e48ded0bd101862cd830d0bc216bc2ce93b3003a056c87b802300260cbca7288ab10d2464c20092130496093402282791b1e32c477e819f08da01842b0818c80c32ebc12e830d11561a242de85bb042e1ed43bf806088db3b1c910419f833e11b43448afb0841067e7368e291d0e067c709401795160014855895b1b4239b48048eeb002e170a2e2c3e5008916f60ad859b065e487487b80132262043443482771d8609346a883330eae1a2455d85bb04523a1c7368e291c264e3c74145bb9fa23acc7f38f25271e3f8a2dccb3d1f6e0f9490e45b59446020ca8e434b8696111a10cc21919763362256c4ad012d16a630d85a88a5714ac5f54061975e01822d4c74b0c8d165601c8c7723a5137634791c48543153c150432ba50a13a400c8bbc863f16c4000828109ba06aa150c2a1063d0bc606a828a854b186c3e2428f8c3a551206ad29f01aa02145dd8189171a298c06a80852a7e062414285a916ae0c5c042953f031207d4178828f21ca4324152902281ab2754142929f0b2a326c2da84ff03124a7c6a985a91ab60c341a18a63171a16e419591a301a916e61788b568b6b356c18b90e502b5165694f85948b530cdc21045958b12250c56f81e5013605ac60b859518c916861b283d28b13325c2c485a08b4f07941cf87ff0f221e9404e8a3f01c2397a2d1c0590ef916865f6859f80a6365a2cac1f5062e13fc1868189050a056c4f080d9066e01bca9b458988ae30621cbc7110e32191a07ece6d01fa3f4215fc2bf1ad60a2a15fc589057e1acc35a83968b1356643148675008d046608c810c8aff025411c457d97fa15e6623857908ae2f5a2bcc053073a311c944828a8a6f54ac140446980d601bc087431d83ee13c497b424f948623bc2388a4c828347dc8e28759028247d4692421f9f8e0a020cbc26920d60b9204ac311012a081a026c21f009a11a204ac04304f60c2c008821f002a15cc1d4876106220c5c31b806d0ade08242c782a90af215f400a82090b1e0aa49518011043e008c04a81972bd21244afc824f063a504475244919fea093c76a4095812a4c9424885368afb15bc2be809f0ce229122bec4bd2546065caf482bb1ead15e600a82090b1e15bc008821f151e018c99284910af2027c7808ae08af319c45604577818e55ea2b9c0430ec20c441048207003a467400891a90669152627a85048a871e6c25881248a6f00ec50882491d3a2bec79388e9005100ee2a1809f14ca00ec3388a16807700ec53e85430a6e027a2a1d29f14e914de3368a648a5732641808a6286c72f4c1b189b8896b4a7c25a8b190a5512d694f8053096a24bc5ea8c3913761d340b4852f0a6b330c56644b5896a4a7c29b8053199e4924336885117a624b4400874906c6548225ac4f1096a5052295ccdf0a5614d45d58dcd0ce62cea29ac53502d214da29ac5350a6f19b44dc453588fa48dc42887a700a619cc29a8dcd0cda2ec229ac9092aa22a3a295cbb31b9a516a274cffb0011133e26784ff072d133e27f86c6893709346e444978456027a246c0711c861442231c4f5091d10fe32686b923e10f4e57680531592115c145434d8a7a2dc2143c4f1184d095e1d5828683cf14d423141cba2b613ec27e803100a6464c11c81fd2586072c05d81e700b2439457480330a0a4ecc694825f29b60dec14291f30b1a48746999073022610fc7458a410a923c3a0f3d19300a600c40e580bb22b613ec27e84f1047207f440d90c90bce079c10494490b1e0d3462f8e9d0dca29120f3c0bb06f60b0c62f86052bf5072e961852922b613ec278803100a613848c9823903fa513c2a181e7006a372c7d992f5085e41ac0e5848d10d2468c3e0836d0b160f4c72582571e0226c44928c19183a427c60a41e7a586150c8ad84fb0062014c8c981fd03ce4394019914305aa1dac12f41e7a2b613c424b84fb232608e427e85e700a60a149618543289e14a401884e103fa1d8c8ef881b21920a4c223908f03ce512422d922b05c9079e13b8db50026081c1b68e4b1e02079c3724497a2b613ec278805304720a141c9d19303fa1d8c144c289243908e68ad919304f607f41c2836d06f2000411c84fb09e20e4c01985051a52450c16a825f0b1e47340bf93b308aa38cc0f68bfc879f0f3c01c4239a32609ec0fe838505860db41bd8379068608e21e7cdd70737574c87b423989f613c427e809f04720e4e01c812d068908e600080330736450c16a825f12be0f3c0bf81ed072623cc24b8a69145e08e4529439389a625a433688f9140e28a45378a3303ca0e4c061813102ce03c21e7c9f70cda28021c2d0e520ce00e20b9c49b070a494c531849b070a494c294852b14e205cc96d91a31a350e16267849b079e014c29483850515133e58c83ce8937107424d896912c614f4534449b893614e4531849b0a72291429491e089374b944b243e3a50650f450c438187020f8c1c541bdaabe47dc26741a3890207ac5908181055e000c0ad8deb0936082c2b292070b1e1b1c20884e903d603246f5805306f2068c0de44e993f631cc04b44bd856a) (ReplayFast.packedGroup 6 0x10c0128e868047003421e802d0006005c31b92a3054e40640348022802f18dc006825d04f618a40079439250e4afc01680bf002e000c0218077087a00a44fc84ed047a3e5480c802301662a2c9874029801a003c12e80bf002e010c0018077087a09ec5358319027218a495f83fb0c6e0bac046802903f2018a046c43d1c72230c8a48fb1101212748b5915d1fa101de31b8e87004a30ec2768fe6802f003c0068017087a5474aae800f002e5474006843d017e29ac000809f015e08ac5b984530066481c02482690581005e05f800f001a00b453583fb04ba18dc1e08805101244348b5801709da01dc9978ffd0d56457404f900904962ba48729587240d01de0078017001a00b41e0880721fa201488690812aba003400784ed203a01dc05f8a6b07f6097431b809f0b922dcc2c090e5240e08ec09c95d52031005e006802d017e0f0440390fd002e42043498fe6802f003c01c90e5001a00b405f83c1101245ac40390fd100a44348e38a6b07f609ec12e80010c6e4cbc07e8187088e005c3498fb0802f43940198265237602340ec8715034a026c9aa898b002d03f68ae905d0586408c0038096817f003c535827b04ba18dc00690d9129a02fc07e80eb20fd03f6001820906323e3c164913f100a202488687d522d64cbc6d5915d2036412470c90a8817f43640169287238e29ac13d825d0c6e05b4402910d21e64cbc80d84ed04ca02fc07e812d000625641fc8298825b0fec01c907f02920ba45bc40fd82da20248b5880b10f60fd4869804321ca34c415784a522ba4c5c85482c3209102fe2768fe514d6097404f92b3217a02fc1fa80431a6102fe2768629257e471c9438a6b04f60f9c01c800313fa282c07e93cf12b1003e2df800e802f23d404d8964801f166c9d9800f002e00740ed80bf007226d427485b302822c2c6d38e4506561b8c8398175031902fe9d9801d03b6166c1618039136a47143ac8d3e80473cec03d9008802f007400793b3079d003e9d9859b04ba09ec00e85652262089c27692030b6610fc0079019021a02fc00b82971be201c2007c565003a062424383e50b36089c2d9920309da082c01180150026004489893b3000218dc0068587001e45540eb818323be04b46f895c324824734a5184150bd61bbc1e0880922d618347c884b11b36147a0c4c01d0b36089c2d99203031217920ccc4470af900360068199005e3a6a006c1c9001a06f4a2382ad21ca3c4474d92f324323b3c37c82c31dd506660e4800d037a3b74787819909623a6a0e4c1bd1dba0ae474d41bd8006003478780430412081c74d8e130b1e00540de92f305920aa4767400d803a00320d8c4b1286900360d8839b036213b476082191e123a6c25885b3005e3b742cd825d04d61594104843f04e616642f583c30a3e4bcc402800d1d9e44341619019047506c67598e9b1dba166c0d882c90452093470981c91df216c426a83e51c021792126c59b07d64702114c1b1231a3b7474d8eb3048e3b3c15c802f1e16140c3568e131ec24954784813d053647320d8cedd1d363acc1238ecf0572166c0d88e130066495434582c31dd608a432a8f090fa6093478586ad24321be4788424d80a63b7475982471d9e0fac0a7825f06621542114cef900a60ae4258802f08fe3c2c1f5814f1e22097c37c912d0cf63c34444888f0ace20342f6913f1dfe107413e41b19dba3a6c1238ecf0b3608a428182191e163c241268ef90b620f940d8424d8962260466c4247857250da10ccedd1d360ae4a3941c9845208620dec4b1142613e44028eb30faa27e46d58ece832302740e440f781b22a1c1fc906a81d70bb40de80f701d60a048e38bce81ef2e0c09c82fd05da03dc0c8806d203257541fd81bd8b3606f20c8c1390002091c50e82e307f6557c1269143007103dea9289f281d703ac61880eb0602292a075c03100a6136c5c182ed05fa164407b830114a2257c4f792830ffe1e943c88191148214f404e80e10b4603aa0c8c66d005503de0f4803118720d8c4dc8749074a1ffc3d287f501ee300c015853b059a064461542cd80a607b4599923281ef30e43a481e900620d8c1d287ff0f4a26e409c853d013a308c98080f717620584375829705c60b3419e44db97060bb43aa925300a604e42bd81f724ee4b8c2a285910b5e300c239846f186a303c8be85772abe4bfc26d45af8e9a0c04520895f14922f8c4f9459191de0c0449644c995f6039c74e42ad855a3c3a24ec2c3279d114676c84511db511b646e891b125e0f8c49342f180a60bc2026d21d00990ebe2c88501003d0e36258849d1f110cce199862904f6193ca1c92bf02a6098c1f89123000608f47ca80b306b312c40024333a38e18a40a99599257e0fec3168151147a446ca2d432f8e4e13241c6432589620662182c25509210bd62888171016509061208358842f27f43038a7883f307e4709410989fe027a01fc21720b9003e8a080971cba42048348ffd1dba408c013803f0212003a156cedd045e384a125c24b1ff909e61d883af0666099418280ac8497406c1178e46842f39b411790a884032e9c5bf8e3904563a12072c6a10d4e1aac192400f80ee003c997407b896201ea012c2ed203a43647c8820100ee00947f389f925e6412a012ca13100e43f440290f309620094116803d27be13e487893470ece)) (q (ReplayFast.packedGroup 6 0x115405f850d1b5a521403440bf80a61c7c8584069a17a3e3c7f2913f0b56504a030c051029e014c019825f05aa4ecc0a98505187e01dc105926b0b1a01a43f64051a1ca014c001840f0516000c26381f72766103c02980610e3e0fec075805080c34ecc001805305460a2a014c029158d017673b8e6d086201747288ee10009017e26e805e80bb39b4030800b1cee037c05f8645230620248b591a31c1a03a472084ed07f238dc951805d04ca08ac14c8e56817f018473880df001639b473b863d000a1aa425480bf07ea19142188d03004e0ae4055859d1c6e395c9d382d30441037e0308e77055e000c72b800b0d5602fe0058e6d0c7a00143228431017e5332030c869000a12c408581071c1a39dc7368431227e2014418859b041600742b280110026047406f806104ba26447208eb11cee39b4218913f100a20c42b2859b0416004408e8e0d00c209744c88e4102462e6c6cc83dd1cdd018600e859b04120a041e780608247159400e8487243a067c14040df936a469418686870502037c62a411d8b620f9498c83e1039a39ba085ce771cda10c44348198820f39dc7368e73086a21a422684ee820b09744bb40a3812a356c05140f194c632645f5804b1285038e04a8318819f04e402081370529027604e89b0817704e400091d2816f24bc05b929f186502de05b80bb03da30ca05dcc2d186602dc91189bb017614bc60e40bb816e488c4dd81690a6902de05b8031186502de60289bb016e14e460e40b783d230141ce80eb074e1ffc3c889bb0322304461c873f0b4e0164619957b063a16fc61280cf183902c665b839f03d224b2055c0ab253e30ba055c0b1185e02dc61b8c35015616248c9837b017502de61a866d0b1102ae6178031016e0c544db80ab07522f441768589167e0e2c2b883b9185102de61a8589016e02ee3388b3e816f02ac2c4831117a252e423b837f06ea0ee44db8c29175a2b242978cc300a624aa055c0ab062202c62cf8bd0815702ac4db8031185d02ae59f85a1167e162409080048127186c6f1405d8c7a0bba01ed51f2101009e31e8e06801742a485d8431000a024c01390af0962002c22e80ab00b9002e73a913f101e1e6c25890a900a636a401e90631366002c0838105024a25c467a818103ca038c77980bb0f32334c078403d9cea12c48548053007a000c073890a8127024c00280b1216e009c85782b905da44fc404916b005e42ec37b80b720be154a05bd0a9216e014c89686f70e1a161430686371a520a2c142858b23264c4c90e902081630014770903905da12c40298027016242bc77980b7181a15f4247854b0a9252542a840b7800a3b8481c811d0cc60bb4258802f2166417c28540b1804e42bc85d843d1dc240e4258809100bb017422680b10a7d01762be8c71088d009e0138e75215242ec218805d0127010c831405d821626ca013c4a10216009c01e851f20c5009e0138433215100f677992f3143e40e2013c10b1366418c89f8805101e1e043cd8027094256f4091845d13f23f5c0ff803d0ece01740498ef301570ae422e8a1f20c5023627f808c80030004872408d8bba267a000c001015637bc00b808d03460fac70a87531cb1023600b8ac7000302ac0468def055e06040968001083a0fec50e8017144a04cc04b4001805201bc000806b25a207ac0558def055e060400b81a302920f9c18783a10502003c6cf826514c23fb405b81338a86203c89f412d80520fac0d140b7800216d49fb951c81571d6400093b3015502366f78049050209a40468149006604fa046c133240d01de0148017158d01a60e8940f021900a601493b30a0a01b40348077016e023436340b780ee01a40368505276600a405b808d829e00040198d2915d2097c2c6940f01fa0234769905704a63fca07ecf411d46094c7d2408d848e10b47704077811a01dc05bc029081e03aa046c0290a0a01b40348077011a4ecc35580b715d2027c22a822b05ce3c741298f2e816f00a403b82b90d5614149d98637005e12c405b913f101621ec33c80bf8b06340a05bc455013d02360a7800107b601a4a07858d1a5101de9d982a280d345949d98029054603aa031c26113f501463e783ae805301b40008063005201447728aeb0066141487282d503ba025c22382af050251cc97981f506da409408d825e80a300cc9d980510052005c0398423008a29ac1fd8b9b10f20eba031c02903d6000403190e51a52450c25b849880c707ac0008ee5006611340ce825e8053005c000802900590146000871e807f12542be402d82b2003a012c00f22fa056200bc02d25120094007800105aa025c00b84b10af900b69448239253e03aa012d2890002243c01280298c4e144a012c41d000200942178031016d009620e800f0ebe41cc3668155082e0d1c620907d0b1a1acc0ab4023895a15f200bc1ed00563744275400f80da005c0008637001a003c0118025005200b421e816d101245ac8b784d9007e40645748ff11dc23cea01fc5f90b0217bc80d8ffd0d56340a014c023002e0e14011800f002e003401483fb00020f3c14080390ec237bc1a2851d00a22a8caea803e80530d0c0119165002e0a02012c023001e005c006908121b20e1414082a30ec237bc32780250406557424b8fe6804b42040008b731bae2a8a011c00f002e003400180232546) (q (ReplayFast.packedGroup 6 0x9b410482070b1a004c20c93bb02fa2334a5142d585a6031a13ed1251f5a46ec629939d007e117c0be827b00a209f4131803884fb00fc3138003003a4afc012829904f90b4e2d990f70b36004c1f742cf9932298c5f5810b00961a0c6434251947a00e2052c0a507e108f6618823d1495091617980b4847b0c045e7420f810e036a0ffc02523a5041611e82cf06be2a1205fc38b017d02b61228a3c814b13d4905407b85a602b40d5400580ba002c8308005179642b2013c3d3157e11c409940079cce001c01385210149009e2768104800f025c013805d00f6382c08280071c9e0b0c70c820880f7029420e84390dc2398a013c09700f6009c70540a5814a009e4348026814b00d404b84b1227e201440588090faa21ec8b580a500ba0634036820b0d7a468c2c583ab05860b943d98e4e814b0aec052825109da38fa013c02703a712c404b40279c6a39942d2803903fe3974218863d004e0ef440591a310f6025c81483d3055e074c3008dfc820b025c7058e3f0bde094c4bd84b1227e4c844028637221a041499741b580a2206a0a2d155028a1a640da83290cc24f241ef88f0836b45540a28699041e06d42db832718410b16338857c80eb01d400642b78afe03aa14ecaad1e2e15f212cc25917910a5622d95a520d50a460a9801684b3132c5ec424baa5a4f1436042378d7a2cc49448b2a8463510c01c40238a36008a0d0c4e70432068210ac215045f13fc59e4215845e062c1bd82810c520852117c18b06f61af20c5d43b045e08540c5422f861a4f7436e86db0fae1af210ac483257d078e0f58031259507561c2897681a3034423440df856e037a0d8c2b70361031e028856e80c300fc063405580aa01820e3c737065d06be00786bc83530254a19419d812a45920b7c37d0eae409a050c0a1052903e611c897680f7095403d402582de00941b983070062015c016809501f100960188057035200940b7819d03d6038c0d7906a80af000c0128555035200c402b41af805a036415341a982de02540428315052e0e0a0b7c16f062a0a5c0188b3d186619cc60b416f8006008202bcb3d186219bc619402180ae008402b94a5004a155404a82f500620d6460b4057812a498402b8953294a00c401680250abe5294018802d0c4e0094aaf92bf2725015e018802d004a025485083c8804b06bc00e803103aa071c3a9802503d600740ea81c700da06a40b7875322fa015c22541d586fe000c0e3c09503d606bc1c1817100f206a20d7c06d035d00be0178f90838708bc0ea41b784d60a420d2cee11da505364f0850c82473b7c3568f12815f02bc06e8ad70136048a09dc24b1595013651e804c826b0ea402e4065811a019207bc3e72439034e0598383000901c618380ba80c713d42b2403f80c600fc09d84f50a6e19245ad80952b81018e31380a3257e0a046cf83e50ac900fe94492a70c4e0f54007803f00c601c41fd94392352034c864870b172e00e46e18c75038e07ac257815b23be0a04112825d042a4a9419f848d08c6001429181c320c242e4856900d00e6264424f83031b5d034e00180d300e246a414080d90532367c0a894390c4e193c01f806325124a9c007831905ea03dc23a82d32736001403682070412256c00a858f239a0ccc2bc91c90302042c6d78cfc81ef03dc4ac40d380e200fc03183f480e300fc031801d05c5018e021806307d257048c340638c4e010c00082d500de4a9c00783fb287246a4140825d1b3e3f1c1f3801f0876081c031810d01a601c48dd82c5216a264480540d3a70a0a746b64063850201641a194a315d20e1c5a0823706820b640d2871500c6078c29481b6807f189c1ea82e700de00fc204813501a615cc0a690a1027d053631382e705aa00fc94491c881a7189c944800105aa472201fc2e725124a9c3138231007e10a400090c4807f0b9c313823100de4a241ea8573029a051c06990a104b204fc395855d10e600fa173c4e10aca0fd2171c48702b50b56abf881080a7014c33f8234859b41cc99e8872858f111c28c89a685830c440e540f1a4a61cd2029c05301e102de02980b68163014c05842bf80a611b2156c05309b10aa602985b88537014c3cc424f80a6093a06ac05301a90a5e02982be84af014c12b40af80a602ba14ac0530a8d03ee02980fa8517014c163428580a60d4213ec053095509be02985268343014c0d040bd80a602f212fc05309a509360298a608357014c0d541fb80a607ea125c0530ab1091e0298312847b014c13741b980a606e211dc05315cd08a602989288443014c551421980a62a720d2c0530349080e02991b283f3014c48341dd80a634420edc0531945076602993d283af014c83a41d180a641b20e6c05311c507260298420837b014c51a41a380a655d20ccc0531b95049e02981268323014c7d9418d80a6506a0c3c05327ad060e02992208173014c05c40b580a602d206dc05301b505d6029890a82db014c488415980a624320abc05312a90556029892e826f014c477413380a623ea096c0531295049602989328247014c49b411d80a623d2085c0531285041e029891e81d3014c4ab40df8cae44846d540bf8a220172039c00b045e0172034c59b0bc10186905956307ae0402028c033040e01440a9807700c200cc039803700a2014c38f93b302a6141435e81cb1496) (ReplayFast.packedGroup 6 0x14036844d000254f45318f9300020014036844d2a7a005c00d8a63013e003c12486ab1551008600b8009007e08c2007c005001e298c000806d089a54f40a984c90239006e004801707f6083200bc01d00124a242ee85bf000a01b4223844d0036159427083eb09ea005c012850f0041009600d856509c200241f5800509ea005c325864d00da113494485dd0b7e00042ad83cb178e2aa402940178c961934002806d0012111c94485dd0ba61764007852b002e009401483cb099100a600485dd251204740ab8301020d0096371840b1e09008655482ce803700140368009089a111c9448001014609ec0fa855b081a145c0338485007203246b6401780124a242ee8a248003005c00e8000802f0014004800100da111c01f844d0a96366400b801b07ea0fc404a81eb07a2052c28c8cab009e06aa00dc06d00120004037806b278e043a00bc005001200040368447007e005c02481eb01a2051c28c826901b5005e004803f014a0fd2000c0090002005c1f880bb04a1005e0008594801306240288021003600e413f8009002e4afc012401b8052006c00b804700e200843bc802d009a43e47fd8489151212ba026c021002e002400d8071075e1a64002806d25aa03cc0954047805a00840048017000a0ebc8aa918d0d32137c8d7854d181900b60048017005a028c11e402d804202ec0048017005a011c2808412808f0024075402d805200848c68017000a00b487c8489078900b600b806d2a7a4a42014c00500da1132012cc33186219b460b40218006006e002801b00ae025400480e3004a0b6c01080290c5244ca014c01b054e008200dc0250042002400b802900361d8405181f504f60bdc0a2850080370a040108051005a00a400480050c520e2c1c082a1003500b600481e28053005c014815a804b014401c801d0042009404a87e90715008600480c7033a013410380150412163c2c68047005a50e41fd80510036002400b806d0c6e15a414080211cd2097405f835b0bd2002c03d8c3b02a23ab47e986a902750136023802d2872003c028801b059201b44fc84ed20ce0cec12e827b0166034c02e95e70362010676491b11fdd00b6a1c8051001201b401c84ed03aa011c13d839901d63b94045401b8012038c02894490071002600481f100ee00e40048077005a09ec0ad86b300be4a1400d8143005a002413d9285061a47142eb85d12a7e35440a086e307560d72016c00904f601dc3ac83fd0071002699f864b0aca4ecc35f80390ba2175c34386e30d6639ac35f848300da4ecc0048005005a531c5de801918ee21aa016c6b30eb20014036834a801302643138759000a45f40368447080e4ddc13980091cf246ec35f84d7063d00260368759000a45f49d985d70ba2189c01684830d0e047c37184470072101c004804d298e135441d402d8eb200148be85d70eb615ac2038060802f00143af80170c4e45f401685d101ae101c9bb847904e646ec34a84a3150e0a040f88238805b1d7c002801722fa4d74599800f24464b8c036857f0056243c278829100c2122c1fb8afb1d3a039c15f40178ebe001493b852903da4a7c00b890f09e20ffc971800f005615fc91182b700c600b43368bd3008230aa031cc3917aa1d3405b4041896a0c6ca34834910a22004058402d9a5611f4ac740178ebe15fc70a4005800a01b4839801700821d6404a802c809719b42be40418082005c62d8003058a2d1a020c017012a1d7c016ce15003a005e036800f000a3c1c016803f001e005c11c81db04f61d8400280410096077417c8b8703ea067406783cf027201b4037806b11a2147432785d9011d012e046802c8083012c020815a809700b401f800f002e08e4002806d0002012c9d681250342114461e404b80da0014000804b001e005c11c802d007e09ec3b0864f0c4a124c0ef938307ce086476d8eab1db20ab49a68eba8097003c00b8239005a00fc13d81f903b61d84036936500c607746eb864f0926077c8c68b8705f2084c1569228802f021c00b800100da0014025811304b200b401f800f011a09340ee874d00b2049461e80c5115a077a043c02d02b600fc0079289011a0934020c02d251200e401f800f000a13d4905824707e217642e98c7723a62aa4a9d864d0c962b7413995dd008217f2025c00f000a01b4783402d800a012c4cc802d04721d7c028877d23be07dc20180a68097014401c4005800a012c0078087157a04cc2378abe810f012c043408b80da18dc7fb8ed720ca2c7408b4087801e4a240ef404b801e09f40028d412bb6000c02580130032021c045820b21ee162c1fd80ad00a2005c1879383235e091c2878260815b000c151800f00da00e4111827b0159012e00295db0006350413e94b1082e164c2c685970dce082c6948227002200542408223044a138413d817d05a6012c08682df0469012e2df8003055e0b0c8aa82350cfe012c8d383b917f1012e007806d03b606f40ee824d0096001ca8e80971c0a25c20bec5930b1a082c0088003044e088c13d8d29001e01b415180ada38e09340168ee507e20b0c0564005807e189c0028003003a566495f945a800b00fc028862704fa056c01c804d036a0b541fd94392af64afc140921d043a48e4a0f817d04da07fc29883870aba2e84002426da43a48e446691df200505f690e804d036a)))) (q (q (ReplayFast.packedGroup 6 0x10145b183f700d62cf401581ad00de08542798b6d16ba02cc296869680df00ac0d6804b00d6018403b840516c60fdc1ce8b3d00e214b4025806100ee10145b183f7005606b459e806b073a01c45b686d30a0e01bc5ab40718316092c6c68529232901ae03887ff00ea1fd4035407580e21fdc3e6804b00ae018401581ad1f8e2bdc30e8899042230fc58f8213142901ae025806b130a00ac0d680ad046e018459e807707ee10145b183e30a5e2db4284821500dd01c6025806b130a08dc01581ad250649b45b68343031501ae025806100d6087a037c47b08fa0eec5ae406b8096015c0308077080a2d8c11b81e9167a2a4c06b8b6d0a5a1b4c22c405782b2012e015929f035900ae015804b008605b434e945702e9012e0ac802b8056012c03b806124ea005a025c02b00962d5c0308b3d2a562bdc27a950d142a0fcc46a8b1e809700ac5b18061167a11c434e8b5d00960e740f48cc716ae11f402b8a93050248747e383c707ee12fc4598841130a200406b92c116d9015e23e86830d3a212c4268851107a1f4440084c11bee12fc03881c1078e0bec90e84f7030a2bda025c23700562d745b18b3d00ee1d2c34e8cc716ae11f4a2b8b6d0eae012c6588985164a14bc4f586150c3a18e431d83cb15ee436c05b90de8097155406b844480571a74021945b009601bc018806b1666015c02184710d3a00ac03a945716cd01d602181e90e961a7403a88c513122d84341847d09c602749b887fb0ffe19a441e88970fea130425f86b10d9204bc2e086d71031027602182fb143501d634e945680d7010c238806a80df115c11b4057808611c434e805700d72d4c3368b4c80af0edc021945a80974a7c0d684730086012c5a5405389fa456a028c03300a1012620e873521d5010e97184bb0eaa494c0218053050e49dc2a287350091014e05880430eaa014c23992310221014e07880430eaa494c0069231013a0442024c87320e615d402482cd0526165c97f40498baa3a72021c75500ea4a7c91886fc8067010c01780492766003c8ad80330416163c872842b1bd607d46ad843b047e10440588adf0c0e326a024c049005e010c9d986c7013e003c9d98043005e109c2538ca704563ca2024c02f00864ecc363800f22b6326201fc0b100ae075c015857c805f00bc00b83e7243a34a42c6806f007e111c02490e50066113427d858f029213fc0a983eb09ea01ac0a7933d2bee32cc719830f1ada106c02b8265027a3b3480c8abb15c20be454f40498066012413495f7061d00fe019814921ca003c00b803f0092481c134814f1aa20c3c09f828302f605fc0c68118807f4394157802f0066052403783e7002e48740a9841d07d6053c27d82831ada02d4081803f021a118c71980572b7a3e3c04b822b1e4900be050805300de02bc0d78d2921ca1634017844509ca1134041803f03de367420d402f855e014c0a9806f07d6036c27d80e321b23e44017832481c706bc01d8d5b042d036e01d9081146e181c534854f14c502be27d89fc80a7028427d805280df01bc27d8063014303dc00b406f82a606bc03780a106f64392050c75710ae464c463406f886e0fac27f806f00d6053c27d80a10ac24e4c01f81a6814300342358873015e079c12f80dd21aa435c2e380a10145035e007837d0eae05bc0bc88c928760ce41ab83d50026020c08740d580065122069c0cd0c0e02aa068cba502b1033600780099866002460e8b43253e30e2004ca51186600c44dd81551aae373418880f906862b345d9809b02ce033c0048c11019a031461c8d4d0f1d033e66f8392819b05546198031137607940558009182203143c98d0c810b021419b40c98d1e467a03dcfc7002d01d66ad800e804f01ec03a40018002009a05fc001029901a600080688157000405540bb8002067a05bc001055102ce00080d4816300042c440ad80020bc2053c001049d00ee000803a814b000412b40a380020f4a050c001014102660008284812b00046d6408f80021002046c00129e9022e00080cc810f00047fc407b800206e203bc001045101c6000856280db0004745406780020742031c00109a10186000852480bf00040e6405780020722029c001024d013e0008270809b00042d640478002539201fc001030d00e60008376805b000428640298002060a012c00113c500860008b68803f000465e401b800232fa00bc00112ed003e00086bc8013000411d400589fe056a000c01700021d4c0518e148003000404a8009000209ec1e780050012005c00087610c9e188c01f806d001e07140e782c6801f0004002800900da111c00b87610c9e189413d803f03ea01ac107830f0891000600b91cb000a01b4004844d088e00042ad8517081a54f4007801707f600fc1ec801f09fe0094176801b00420c3c13481fa804b002400f84ff00020014036844d2a7a005c1fd83d9088e156c28b840d007e009401081491ada0c3c0bb81fb04ca2bac72c40258012007c27f84e100020014036844d2a7a005c1fd83d9088e156c28b840d001e50e401f815305320fc402780db04d20994adb8f0113aa0b3c0858adf10563f1200fc001000a01b4004844d2a7a005c1fd83d9001e00fc1fa83ed270601ac424858b08ca006c07a801700da0004841801f13aa3264096812301362b7a00dc01707f60bb450e8b78801f) (q (ReplayFast.packedGroup 6 0x1360138043019a034c0078053013e0126028801c807306a400740279862009c14b800f2a7e03340028367002e0974069801900a2468c89880450072002c02e8fd921de3bd2013cc310032003c00b802703160dec1d4805102b6566c2ef8207150e005401681c7071a02ca013c05114960334069800f00320074022913121ee21a4026808d0176057c00985b106da02645de8026803b006401c801d000600141b395e0808b014406980410063292c09b80ab019a1d1c06980310046257c0d98a4900962ccc5204041803238f492140238442015a00cc041001e13b40118019232627e40018005006f12f401b83052076094c7f74037897a3b2415d8e9080330064020802320e6003c029808f0ec6005c0fe803709da011407e81a5227e20248b58805221a3b8482b80fb1fe5011601c80210082003c029808f00a2008c00c9073088e2664036805507e101060118019088e010423a804900320112024c0230032012423a804189da010401180190093012480c404180320104022c045009326640314045804600640068039007a003c00b9073075a0eac01b95c7000a0de410c404184c60114196834f0502029402783ad020a0e52011c00f03ea1f042c58017001e468c01a80190046065c0cd81908047111405c873500fe34ba00cc019001e005c13582690046020c22180350f820a6c032858d03de113c094403784d20b0c08a81b6804700dc00b800f00a2370c0208049075a131480c808f0046014403e4041802e097400780511b860ea44fc80032032001425e80410576124412a8e9080830174020903a8093003c028806f001e06fc007837b075654c40288019089a00dc2ad85170a2a0a5201bc00f006e0b041044037801e00dc1608206806f162c00780510022206c1124023947a0fc405f4019802e09ac00c856505a6023a00cc071002e09a4135800f00a201ac03b82070416000c2c5858d00320eac1d6837b06da0b0c01b80231a66078417282e1084900de395811b053e078417082e48047369405e808b053a15f401180751e31006603b82070006003c0df800f00ee081c00180711b863b94105858d0b1601ac00b82690e4e0ecc00c821b05ba4a9200cc00f0eae13141d9807100a2370c11282e5006e006469984192776012406e835300e655e402e404980923c5c355899c80ef005c134800f00a2370c008801300ee01ec1d9807d2892089408685931906107a03ec81b001d01ee03b800f00a2206c0fa80d5076901de00a8013002201c4035801704d6003c02883a9075a056c1e6881b03965124184837b18aa079c6d280bd01163c6203ac1c302e501c60418035017101ae028800f00d60de4037c81b289101ae0289431001e07bc00b826b00f20ea41d880d505b60b2c0d340658536003c69791a280c31f0401a91a30b160db46a8806103b2064c0cc8191044a0cfc03e873104ee005a030d1a300f235443e0858b006a01440f781712a620b94394801714760bca02cc3110009015e4af803b148629440f98136809711cc3a3853d06d60d3444288a924cd00ae1b4800a800b012c002802b046e014ca2b8005008600ac11b915b09f60332025c005005608dc8ad84fb167100ae1ce800e804301440ad4005801e015c0028af7061a0162002c05700962db4549800505da008401581590c3a030c4579273164e21f459289850f9a338c0b8918f0e4a110202cc1ad00ae2a4c010804b16da181c00282ed0056056450a84610c8621f40fa81390fd60ed43938a1d254a09a4131828d03c2058402c8b251a3e4eec4c2909f16c501661aa92d680af2a4c010804b16da181c00282ed005622fc1d68057035a01640c08dff164a0e3c36a8a1508c2171c40d8413005e039433380c70c32185c3d785431f49016602b8a93075600840258b6d0c0e1d1c002802b02b2261406881e5213e4b1c0b58b6315ee2d3ca1080d9142a078409c846080af0d0c549802100962db4015815900c22c941b780d100b2015a030c06115260084015804b16da49cc57b831b07121b541a18159004200ac0028a9300962db402c805701220bb4064856d010a14a41528b4e80c301840178b3c80c32a4c010802b00962db402c86071d0d015e02b80ec80b300141768059045e056a02bc60723121e32025c39d1526001417680210056056442b8757130a03440f2804b068636340b38057042a056c6d3870500b214a43d1405780960e746c68a9307560d0c50a8159000a0bb442b898503ca0344010802b035a118417c805701de03b4060805923be41aa02bc5c702ce1e2c3c687910fd61e84442925f031e190c1cb80df0641012e00282ed239d0016002802102b228548d18a93001e007410380390026015c0d685c700160184303804b2bc9018600e8f1b1f4a026c0ca4057800a0c5c007404b8a822db2002c0570096056c27080970042285459e881b000a13d458f81ad16ba2d5c3a585c70fce227441f849f25d9015e025815b09c200840158159046e4a7450a871d167a00140d6404b80662cf2003c033000d00ae025806100f600ac0d6806b0096018403b8057080a01bc428822f00ca00ac0d6805700960184037884d0fa208bc59e952b2a1a2bdc50a828f163d019618b8b5d01661e9c5b18b3d061a03240328343163e26141c8813103ca05a429780e104e901be025806100ee) (ReplayFast.packedGroup 5 0xb0c009853309720e8a005c4fb001602c400d8d5b0069002e01b85c7004a13ec00b84f5002200bc270803d000a356c074809b03ca002c0338c7d002a00fa005c311003200bc54380270b8a0db4032800a807f019c2d48c7c807b171c00c836505fe001c338826f190e042c34181e500b656ec01e8057112900f617f83650b8e1a0cadd889d112a227c44d87a5107e1f1c3ef87bf1102096c11985ff007a048401f85a918c900f60c782bd0376058c0b286570e36130a01bc4fb14f2356c53180358ce20012018c607002e047404d804b213e05ac52a8a7124ea296a012c4fb002e13d4008802f12ca277427f89e513aa009417c881b131d009600880250b8e1d2c27087e7113a224c44d883f0fc22204018866d13ce473c1b8802700be16a44e6403187520c441858005131e52ac5a48df713360a3419189de802b03143c94007826a001a008c02d0062004400a802f062250c200ac011006200140f782090b1a163c027895302ba0d8401b401186de0de4acb8379000a0dbc1d48031002e0034013802f22620824103858b0b1a163c0088013002a0aac01a95ed07e24c8c0808062806b0ae41588e911e62094c7ab40318046005a016c00d002d009e00c9532804700d400c802705161cc439481d9001a008c7e3886900a20cd2013c07900a2006400791a300ba54c439483a2804701e401a805101060912006c00f009201540069193239e009c34e80c701a6025486c400d809200b40078019075a00c4543800d06f654c4011400d801e012402a8031001a00b4013869d036a451a006d081007a034c006837b234500c60078055009200b4013869d018e00641328031008a018404a907e808b0dec022406181fe451a018c02d008600c202ac049005a003c00c80a714962a1c7e3921d22b61d8c0fe919323760a242668240809300b4013869d001e031c00c83a90092029c5258a8700c2456a024c00f0752000c03c8207000a4064397801504ce0b5c13c402d804e1a7400780c70156171c02a83a9001600b486c825500f20032016c00f00aa01240218019005a2a1c7e38cb12375012606980490199015605580270b8e1a74063801900da2a1c02a802d0086034c035909480db009c34e800f018e01b4030840e80db0144013869d018e0104acd80d280d7014471e4045804e1a74063804480cb006402082550dca00d4040824480c3003c132806105320c4404483f9000a003c2a080d3019a0d9caf34061801e473c022405d84ce1f040408061077e00642c682050935015e54387c708cd01560288200809f01846c7404d8aae0012013c051004e003c029804d0086034c0638041013d))) (q (ReplayFast.packedGroup 4 0x16010800f000a2bc400bcae519d1003600680168027033c00b4007855e0b42002cd5b0009000e00783a9000e000c03c80130036062c01682af0616363c98580870965006e003802d001e000c157801a8027003c1d4801d0316001c01683b100060abc1858087002500760078317001e001c00483a9000600b435b80870055006e18b80a8800f0144176800307ea004400784fb13fa0ea400d800708c63c0456f40078966001c15a82bb1f9608b47104007800e08b4800401b801e000c157830b2891000e0018004803300b44f9401583e2133a009c005096650ec65882b2801b0034008c00f001713ec005801109fe007a008c02509f6002c00d8017002200bc00980150c0e0074011804107ca487400c81570406090a00cc02f003a1bbc0088019016614ec0e993572a7a032a00dc1e509fe055a00ac00b004a13ec00b8011002a0d0c00d837b06e20014013803109fe055c5e1802918f6059c0628c9917ca03ba018c4ff0405006e27f8cc0802b002c01284fb002e00bc00a809b00620014011801a8063005c01783650032008c05d8fa88037006400180bb0dc900560ab818b01d1004e084800b804a13ec00580130076068c0184013801613d4017866f000a004c33680b080271a7400b80190c0e000c02080bb21ee011c03483ad06da) (q (ReplayFast.packedGroup 2 0x4017881b000e025c0078af115be215c09086b68027003c00a8ac6802300cc0ad400d8072000a004c001002e0084002d35f000500060078059001e0014000800d22b500060078005009a115c007804300320024553838f0daa456c00780531596028c2788013158600040498abe800b001401680110041) (ReplayFast.packedGroup 1 0x2800326be0002002c00f000a001c0058020800f00b4002c00f000a001c22b800c800f00140e5800e800b00040028ac70022003c0098ac70012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34956 : (runProg 6 (evenMask 217) (s34956,get4 s34956 0) p34956).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 24] [30] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h34 h36 h48 h58 h74 h76 h82 h84 h86 h88 h104 h106 h118 h122
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u98 := (R u34 Z1712 34)
  have u49 := Z2507
  have u113 := Z2508
  have u50 := (R u58 (R u49 (R u34 Z2549 34) 49) 58)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s34956 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,Z7431,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5207 u84 84) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1894 u33 33),(R Z5758 u36 36),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2762,(R Z6704 u118 118),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z226 65),Z3829,(R (R Z7671 u104 104) u118 118),(R u65 Z226 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5317 u36 36) u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2096,Z5836,Z2096,Z2096⟩,⟨(R u63 Z3023 63),(R Z6861 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4795 u48 48) u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1412,(R Z5464 u36 36),Z1412,Z1412⟩,⟨(R Z2289 u106 106),(R Z6095 u118 118),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3213,Z7011,Z3213,Z3213⟩⟩,⟨⟨Z671,Z5104,Z671,Z671⟩,⟨(R Z1547 u86 86),(R (R Z5610 u36 36) u106 106),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u49 Z2514 49),Z6440,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3359,(R Z7147 u74 74),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3668,Z7569,(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z5238 u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1926,(R (R Z5775 u36 36) u48 48),Z1926,Z1926⟩,⟨(R u63 Z2826 63),(R Z6735 u74 74),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z267,Z3866,Z7708,Z267⟩,⟨Z1273,(R (R Z5348 u48 48) u86 86),Z1273,Z1273⟩,⟨(R u58 Z2146 58),(R Z5852 u106 106),(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨(R u58 Z3075 58),(R Z6897 u74 74),(R u58 Z3075 58),(R u58 Z3075 58)⟩⟩,⟨⟨Z478,Z4857,Z478,Z478⟩,⟨Z1470,Z5519,Z1470,Z1470⟩,⟨Z2343,(R Z6140 u74 74),Z2343,Z2343⟩,⟨(R u63 Z3244 63),(R Z7056 u74 74),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z712,(R Z5138 u36 36),Z712,Z712⟩,⟨(R Z1628 u24 24),(R Z5659 u48 48),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2596 49),(R Z6505 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3452,(R Z7167 u74 74),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3724,(R Z7610 u118 118),(R u1 Z102 1)⟩,⟨Z1063,(R (R Z5268 u36 36) u84 84),Z1063,Z1063⟩,⟨Z1948,Z5795,Z1948,Z1948⟩,⟨(R Z2881 u24 24),Z6782,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z300,Z4413,(R Z7794 u118 118),Z300⟩,⟨(R u82 Z1316 82),(R (R (R Z5375 u36 36) u86 86) u106 106),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2212,(R Z5871 u48 48),Z2212,Z2212⟩,⟨(R Z3118 u122 122),(R Z6939 u104 104),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4884 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,(R Z5549 u36 36),Z1499,Z1499⟩,⟨Z2373,Z6242,Z2373,Z2373⟩,⟨(R u127 Z3263 127),(R Z7079 u74 74),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z735 15),Z5159,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u50 50),Z5700,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u50 50),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u50 50)⟩,⟨Z2652,(R Z6604 u104 104),Z2652,Z2652⟩,⟨Z3517,Z7332,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3771,Z7639,(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1154 u24 24),(R (R Z5293 u84 84) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2019,(R Z5817 u106 106),Z2019,Z2019⟩,⟨(R u113 Z2956 113),Z6824,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z357,(R Z4761 u106 106),(R Z7846 u118 118),Z357⟩,⟨Z1387,(R (R Z5401 u86 86) u106 106),Z1387,Z1387⟩,⟨Z2242,Z6019,Z2242,Z2242⟩,⟨(R u127 Z3154 127),Z6978,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z618,(R Z5064 u84 84),Z618,Z618⟩,⟨Z1515,Z5576,Z1515,Z1515⟩,⟨(R Z2400 u106 106),Z6304,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3299 127),(R Z7112 u74 74),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z757 79),Z5185,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1815,(R Z5728 u48 48),Z1815,Z1815⟩,⟨(R Z2695 u84 84),Z6659,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3572,(R Z7375 u118 118),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3635,(R Z7437 u104 104),(R u1 Z8 1)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R Z5222 u84 84),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨Z1901,(R Z5762 u36 36),Z1901,Z1901⟩,⟨Z2769,Z6718,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z237 65),Z3842,(R Z7676 u118 118),(R u65 Z237 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5327 u86 86),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2121,(R Z5840 u106 106),Z2121,Z2121⟩,⟨(R u127 Z3045 127),Z6878,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4816 u36 36),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1424,(R Z5481 u106 106),Z1424,Z1424⟩,⟨Z2317,(R Z6110 u74 74),Z2317,Z2317⟩,⟨(R Z3226 u122 122),(R Z7016 u104 104),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z689,Z5114,Z689,Z689⟩,⟨(R Z1551 u86 86),Z5623,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R (R u49 (R Z2524 u33 33) 49) u50 50),(R Z6444 u118 118),(R (R u49 (R Z2524 u33 33) 49) u50 50),(R (R u49 (R Z2524 u33 33) 49) u50 50)⟩,⟨Z3380,(R (R Z7152 u74 74) u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3688,Z7575,(R u34 (R u1 Z39 1) 34)⟩,⟨Z978,(R Z5246 u84 84),Z978,Z978⟩,⟨(R u34 Z1931 34),(R Z5780 u36 36),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u127 Z2841 127),(R (R Z6741 u74 74) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z277,Z3878,(R Z7715 u104 104),Z277⟩,⟨(R Z1285 u81 81),(R Z5354 u86 86),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u58 Z2152 58),(R Z5857 u48 48),(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨(R u58 Z3085 58),Z6919,(R u58 Z3085 58),(R u58 Z3085 58)⟩⟩,⟨⟨Z484,(R (R Z4864 u36 36) u48 48),Z484,Z484⟩,⟨Z1480,Z5531,Z1480,Z1480⟩,⟨Z2348,(R Z6148 u74 74),Z2348,Z2348⟩,⟨(R u127 Z3250 127),(R Z7063 u74 74),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z719 u74 74),Z5146,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u88 Z1643 88),(R (R Z5665 u36 36) u106 106),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2608 49),Z6521,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3460,Z7295,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R Z7615 u104 104),(R u65 Z117 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5272 u36 36) u84 84),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5799 u106 106),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R Z2885 u24 24),Z6789,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4605 u48 48),(R Z7810 u118 118),(R u79 Z328 79)⟩,⟨Z1341,(R (R Z5379 u36 36) u86 86),Z1341,Z1341⟩,⟨Z2218,Z5918,Z2218,Z2218⟩,⟨Z3122,Z6960,Z3122,Z3122⟩⟩,⟨⟨(R u76 Z600 76),(R Z4888 u106 106),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1503,Z5557,Z1503,Z1503⟩,⟨Z2382,Z6250,Z2382,Z2382⟩,⟨(R u63 Z3268 63),(R Z7098 u74 74),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z744 79),Z5164,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z5708 u36 36),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R (R Z2668 u36 36) u50 50),Z6620,(R (R Z2668 u36 36) u50 50),(R (R Z2668 u36 36) u50 50)⟩,⟨Z3531,Z7340,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z174,Z3794,(R Z7653 u104 104),Z174⟩,⟨(R u88 Z1161 88),(R (R Z5297 u84 84) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2028 u104 104),(R Z5821 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u58 Z2968 58),Z6830,(R u58 Z2968 58),(R u58 Z2968 58)⟩⟩,⟨⟨Z371,(R Z4770 u84 84),Z371,Z371⟩,⟨Z1392,(R (R Z5408 u48 48) u86 86),Z1392,Z1392⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6031 u74 74),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u127 Z3165 127),Z6984,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z5072 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1519,(R Z5581 u48 48),Z1519,Z1519⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6332,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,(R (R Z7116 u74 74) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z766 15),Z5192,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1854,(R Z5733 u106 106),Z1854,Z1854⟩,⟨(R Z2699 u84 84),(R Z6667 u118 118),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3585,Z7392,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R Z7442 u118 118),(R u65 Z19 65)⟩,⟨Z917,(R (R Z5228 u84 84) u106 106),Z917,Z917⟩,⟨Z1912,(R Z5767 u36 36),Z1912,Z1912⟩,⟨(R Z2778 u50 50),Z6723,(R Z2778 u50 50),(R Z2778 u50 50)⟩⟩,⟨⟨Z247,Z3854,Z7682,Z247⟩,⟨Z1257,(R (R Z5333 u86 86) u106 106),Z1257,Z1257⟩,⟨(R Z2134 u106 106),(R Z5844 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3056 127),(R Z6888 u74 74),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4825,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u76 Z1432 76),(R (R Z5490 u48 48) u106 106),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2327,(R Z6124 u74 74),Z2327,Z2327⟩,⟨(R u63 Z3232 63),(R (R Z7020 u104 104) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z694,Z5125,Z694,Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5637 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),Z6472,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,(R (R (R Z7156 u74 74) u104 104) u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3697,(R Z7581 u104 104),(R u65 Z62 65)⟩,⟨(R (R Z991 u18 18) u24 24),(R (R Z5254 u48 48) u84 84),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u34 Z1936 34),(R (R Z5784 u36 36) u48 48),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u127 Z2850 127),(R (R Z6746 u74 74) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z288,Z3882,Z7723,Z288⟩,⟨(R u58 Z1292 58),(R (R Z5363 u36 36) u86 86),(R u58 Z1292 58),(R u58 Z1292 58)⟩,⟨(R u58 (R u34 Z2156 34) 58),Z5861,(R u58 (R u34 Z2156 34) 58),(R u58 (R u34 Z2156 34) 58)⟩,⟨Z3096,Z6924,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z531 15),(R Z4869 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1490,(R Z5538 u48 48),Z1490,Z1490⟩,⟨Z2356,(R Z6159 u74 74),Z2356,Z2356⟩,⟨(R u127 Z3254 127),(R Z7069 u74 74),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z5150 u36 36) u106 106),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u88 Z1650 88),(R Z5670 u36 36),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2623 113),Z6580,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3467,(R Z7300 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,(R Z7625 u118 118),(R u65 Z128 65)⟩,⟨Z1085,(R (R Z5276 u36 36) u84 84),Z1085,Z1085⟩,⟨Z1978,(R Z5803 u48 48),Z1978,Z1978⟩,⟨Z2912,Z6807,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z340 79),(R Z4636 u48 48),(R (R Z7821 u104 104) u118 118),(R u79 Z340 79)⟩,⟨Z1366,(R (R Z5383 u86 86) u106 106),Z1366,Z1366⟩,⟨Z2229,(R Z5960 u74 74),Z2229,Z2229⟩,⟨(R u63 Z3126 63),Z6965,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u76 Z610 76),(R Z4894 u48 48),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1507,Z5564,Z1507,Z1507⟩,⟨Z2389,Z6272,Z2389,Z2389⟩,⟨(R u127 Z3291 127),(R Z7102 u74 74),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z5172 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1796,(R Z5714 u36 36),Z1796,Z1796⟩,⟨Z2678,(R Z6632 u104 104),Z2678,Z2678⟩,⟨Z3540,(R Z7346 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3811,(R Z7660 u104 104),(R u76 Z185 76)⟩,⟨Z1168,(R (R Z5303 u48 48) u84 84),Z1168,Z1168⟩,⟨Z2040,Z5827,Z2040,Z2040⟩,⟨(R u58 Z2981 58),Z6834,(R u58 Z2981 58),(R u58 Z2981 58)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4775 u84 84),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1396,(R (R Z5414 u48 48) u86 86),Z1396,Z1396⟩,⟨(R u76 Z2275 76),Z6049,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u58 Z3182 58),Z6988,(R u58 Z3182 58),(R u58 Z3182 58)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5078 u36 36) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1530,Z5586,Z1530,Z1530⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6405,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,(R Z7122 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5197 u84 84) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5737 u106 106),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u49 Z2719 49),Z6680,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3594,(R Z7416 u104 104),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,Z7465,(R u65 Z24 65)⟩,⟨Z941,(R Z5233 u84 84),Z941,Z941⟩,⟨Z1922,(R (R Z5771 u36 36) u106 106),Z1922,Z1922⟩,⟨(R u63 Z2811 63),Z6728,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z258,Z3861,(R Z7698 u104 104),Z258⟩,⟨Z1264,(R Z5341 u86 86),Z1264,Z1264⟩,⟨(R u34 Z2141 34),(R (R Z5848 u48 48) u106 106),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u127 Z3063 127),(R Z6893 u74 74),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4836,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1442 u84 84),(R Z5495 u48 48),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2338,(R Z6128 u74 74),Z2338,Z2338⟩,⟨(R u63 Z3238 63),(R Z7032 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z705,(R Z5131 u106 106),Z705,Z705⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5648 u48 48),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6484,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3418,(R (R Z7161 u74 74) u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3706,Z7585,(R u1 Z89 1)⟩,⟨Z1025,(R (R Z5261 u84 84) u106 106),Z1025,Z1025⟩,⟨(R u34 Z1941 34),(R Z5788 u36 36),(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨Z2862,(R Z6772 u104 104),Z2862,Z2862⟩⟩,⟨⟨(R Z296 u86 86),(R Z4009 u36 36),(R Z7728 u118 118),(R Z296 u86 86)⟩,⟨(R u58 Z1304 58),(R Z5371 u86 86),(R u58 Z1304 58),(R u58 Z1304 58)⟩,⟨Z2197,(R Z5865 u48 48),Z2197,Z2197⟩,⟨Z3114,Z6933,Z3114,Z3114⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4875,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1494,(R (R Z5544 u36 36) u106 106),Z1494,Z1494⟩,⟨Z2366,(R (R Z6163 u74 74) u118 118),Z2366,Z2366⟩,⟨(R u127 Z3258 127),(R Z7074 u74 74),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z5155 u36 36),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5688 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),Z6592,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3508,Z7320,Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z7634,Z141⟩,⟨(R Z1100 u24 24),(R Z5284 u84 84),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2002,(R Z5811 u48 48),Z2002,Z2002⟩,⟨(R u49 Z2932 49),Z6820,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4665 u106 106),(R (R Z7830 u104 104) u118 118),(R u79 Z346 79)⟩,⟨Z1375,(R Z5389 u86 86),Z1375,Z1375⟩,⟨Z2237,Z5996,Z2237,Z2237⟩,⟨(R u63 Z3140 63),Z6973,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),(R (R Z5057 u84 84) u86 86),(R u76 (R Z614 u74 74) 76),(R u76 (R Z614 u74 74) 76)⟩,⟨Z1511,(R Z5570 u106 106),Z1511,Z1511⟩,⟨(R Z2396 u106 106),Z6282,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3295 127),(R Z7107 u74 74),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z5176 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1808,(R Z5721 u48 48),Z1808,Z1808⟩,⟨Z2685,(R Z6644 u104 104),Z2685,Z2685⟩,⟨Z3559,(R Z7351 u118 118),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3817,(R Z7667 u104 104),(R u1 Z201 1)⟩,⟨(R u88 Z1216 88),(R (R Z5309 u48 48) u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R Z2056 u36 36) u48 48),(R Z5832 u48 48),(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R u58 (R Z2989 u50 50) 58),Z6853,(R u58 (R Z2989 u50 50) 58),(R u58 (R Z2989 u50 50) 58)⟩⟩,⟨⟨Z390,(R Z4783 u84 84),Z390,Z390⟩,⟨Z1403,Z5429,Z1403,Z1403⟩,⟨Z2285,(R Z6075 u104 104),Z2285,Z2285⟩,⟨(R u58 Z3195 58),(R Z7002 u104 104),(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5085 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1538,(R Z5604 u48 48),Z1538,Z1538⟩,⟨(R Z2502 u104 104),(R Z6423 u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3351,(R (R Z7126 u74 74) u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5202 u84 84) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1873,(R Z5749 u48 48),Z1873,Z1873⟩,⟨(R u113 Z2744 113),Z6692,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3615,Z7425,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R Z7432 u118 118),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5215 u84 84) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1896 u33 33),(R Z5759 u36 36),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2763,(R Z6713 u74 74),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z227 65),Z3830,Z7673,(R u65 Z227 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z5320 u86 86) u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R Z2104 u33 33),Z5837,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u63 Z3024 63),(R Z6863 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z406,(R Z4797 u86 86),Z406,Z406⟩,⟨(R Z1415 u12 12),(R (R Z5466 u36 36) u106 106),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2295,(R Z6096 u118 118),Z2295,Z2295⟩,⟨Z3219,Z7012,Z3219,Z3219⟩⟩,⟨⟨Z676,(R Z5108 u106 106),Z676,Z676⟩,⟨(R Z1548 u86 86),(R Z5615 u36 36),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u49 Z2515 49),(R Z6441 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3372,(R Z7148 u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3677,(R Z7571 u104 104),Z35⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z5240 u84 84) u106 106),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1927,(R Z5777 u36 36),Z1927,Z1927⟩,⟨(R u127 Z2834 127),(R Z6736 u74 74),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z270,Z3868,Z7709,Z270⟩,⟨Z1274,(R Z5350 u86 86),Z1274,Z1274⟩,⟨(R u34 Z2147 34),(R Z5853 u48 48),(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨(R u58 Z3082 58),(R Z6898 u74 74),(R u58 Z3082 58),(R u58 Z3082 58)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4859 u36 36),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1471,Z5521,Z1471,Z1471⟩,⟨Z2344,(R (R Z6143 u74 74) u104 104),Z2344,Z2344⟩,⟨(R u63 Z3247 63),(R Z7057 u74 74),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z713,Z5139,Z713,Z713⟩,⟨Z1629,Z5661,Z1629,Z1629⟩,⟨(R u49 Z2597 49),(R Z6507 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3455,(R (R Z7168 u74 74) u118 118),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3726,(R Z7612 u104 104),(R u1 Z104 1)⟩,⟨Z1064,(R (R Z5269 u36 36) u84 84),Z1064,Z1064⟩,⟨Z1959,(R Z5796 u106 106),Z1959,Z1959⟩,⟨(R Z2882 u24 24),Z6784,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u15 Z308 15),Z4416,(R Z7798 u104 104),(R u15 Z308 15)⟩,⟨(R u82 Z1319 82),(R (R Z5376 u36 36) u86 86),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z2214,Z5875,Z2214,Z2214⟩,⟨(R Z3119 u122 122),Z6943,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4885 u48 48) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1500,(R Z5550 u36 36),Z1500,Z1500⟩,⟨Z2376,Z6244,Z2376,Z2376⟩,⟨Z3264,(R (R Z7080 u74 74) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z741 15),(R Z5161 u48 48),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u50 50),(R Z5703 u48 48),(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u50 50),(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u50 50)⟩,⟨Z2654,Z6612,Z2654,Z2654⟩,⟨Z3521,Z7334,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3773,Z7640,(R (R Z166 u12 12) u36 36)⟩,⟨(R u88 Z1156 88),(R (R (R Z5294 u48 48) u84 84) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2024 u104 104),(R Z5818 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2958 113),Z6825,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z360,(R Z4764 u48 48),(R Z7849 u118 118),Z360⟩,⟨Z1388,(R (R Z5402 u86 86) u106 106),Z1388,Z1388⟩,⟨Z2245,Z6020,Z2245,Z2245⟩,⟨(R u127 Z3162 127),Z6979,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z5066 u84 84) u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1516,(R Z5577 u48 48),Z1516,Z1516⟩,⟨Z2401,Z6308,Z2401,Z2401⟩,⟨(R u127 Z3300 127),(R Z7113 u74 74),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z758,(R Z5187 u48 48),Z758,Z758⟩,⟨Z1817,Z5730,Z1817,Z1817⟩,⟨(R Z2696 u84 84),Z6660,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3575,(R Z7377 u104 104),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3637,Z7439,(R u1 Z9 1)⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R Z5224 u84 84),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨Z1905,(R (R Z5764 u36 36) u48 48),Z1905,Z1905⟩,⟨Z2773,Z6719,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z238 65),Z3845,Z7678,(R u65 Z238 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5328 u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z2130 u106 106),(R Z5841 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3049 127),(R Z6881 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4819 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u76 Z1426 76),(R Z5484 u48 48),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2318,(R Z6111 u74 74),Z2318,Z2318⟩,⟨(R Z3227 u118 118),(R Z7017 u104 104),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z690,Z5116,Z690,Z690⟩,⟨(R Z1552 u86 86),(R Z5633 u106 106),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u113 Z2525 113),Z6452,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3392,(R (R Z7153 u74 74) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,(R Z7576 u118 118),(R u1 Z40 1)⟩,⟨Z979,(R (R Z5248 u36 36) u84 84),Z979,Z979⟩,⟨Z1932,(R Z5781 u36 36),Z1932,Z1932⟩,⟨(R u127 Z2846 127),(R Z6742 u74 74),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z282,Z3879,(R (R Z7716 u104 104) u118 118),Z282⟩,⟨(R Z1286 u81 81),(R (R Z5356 u86 86) u106 106),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u58 (R u34 Z2153 34) 58),(R Z5858 u48 48),(R u58 (R u34 Z2153 34) 58),(R u58 (R u34 Z2153 34) 58)⟩,⟨(R u58 Z3086 58),Z6920,(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4865 u36 36),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1481,(R Z5532 u36 36),Z1481,Z1481⟩,⟨Z2353,(R Z6151 u74 74),Z2353,Z2353⟩,⟨(R u127 Z3251 127),(R Z7064 u74 74),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z720 u74 74),Z5147,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u88 Z1646 88),(R Z5666 u36 36),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2610 49),Z6524,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3462,Z7296,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3737,(R (R Z7616 u104 104) u118 118),(R u65 Z118 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R (R Z5273 u36 36) u48 48) u84 84),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R (R Z1975 u98 98) u118 118),(R Z5800 u106 106),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u88 Z2892 88),Z6790,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z331 79),Z4609,(R Z7813 u118 118),(R u79 Z331 79)⟩,⟨Z1343,(R (R Z5380 u36 36) u86 86),Z1343,Z1343⟩,⟨Z2219,Z5931,Z2219,Z2219⟩,⟨(R Z3123 u122 122),Z6962,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4890 u48 48),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1504,Z5558,Z1504,Z1504⟩,⟨Z2383,Z6252,Z2383,Z2383⟩,⟨(R u63 Z3269 63),(R Z7099 u74 74),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z5165 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z5709 u36 36),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R (R Z2670 u36 36) u50 50),(R Z6623 u118 118),(R (R Z2670 u36 36) u50 50),(R (R Z2670 u36 36) u50 50)⟩,⟨Z3533,(R Z7341 u118 118),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3799,Z7655,(R u76 Z176 76)⟩,⟨(R u88 Z1162 88),(R (R Z5299 u48 48) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2029,(R Z5822 u106 106),Z2029,Z2029⟩,⟨(R u58 Z2972 58),Z6831,(R u58 Z2972 58),(R u58 Z2972 58)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4771 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1393,(R Z5410 u86 86),Z1393,Z1393⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),(R Z6032 u74 74),(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,⟨(R u127 Z3166 127),(R Z6985 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z5074 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1520,(R Z5582 u48 48),Z1520,Z1520⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6336,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3320,(R Z7119 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5194 u84 84) u86 86),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1864,(R (R Z5734 u48 48) u106 106),Z1864,Z1864⟩,⟨Z2700,(R Z6668 u118 118),Z2700,Z2700⟩,⟨Z3589,(R Z7395 u118 118),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R Z7454 u104 104),(R u65 Z20 65)⟩,⟨Z922,(R Z5230 u84 84),Z922,Z922⟩,⟨Z1918,(R (R Z5768 u36 36) u106 106),Z1918,Z1918⟩,⟨(R Z2779 u50 50),(R Z6724 u104 104),(R Z2779 u50 50),(R Z2779 u50 50)⟩⟩,⟨⟨Z249,Z3858,(R Z7683 u118 118),Z249⟩,⟨Z1259,(R (R Z5336 u48 48) u86 86),Z1259,Z1259⟩,⟨Z2135,(R Z5845 u106 106),Z2135,Z2135⟩,⟨(R u127 Z3057 127),(R Z6889 u74 74),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4827,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1433,(R Z5491 u106 106),Z1433,Z1433⟩,⟨Z2328,(R Z6125 u74 74),Z2328,Z2328⟩,⟨(R u63 Z3234 63),Z7028,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z695,Z5127,Z695,Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5639 u48 48),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2530 113),Z6474,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3399,(R Z7158 u74 74),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3701,Z7582,(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z5257 u84 84),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u34 Z1937 34),(R (R Z5785 u36 36) u48 48),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u127 Z2852 127),Z6764,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z291,Z3883,Z7724,Z291⟩,⟨Z1294,(R Z5364 u86 86),Z1294,Z1294⟩,⟨Z2189,Z5862,Z2189,Z2189⟩,⟨Z3105,(R Z6925 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R Z536 u12 12),(R Z4872 u48 48),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1491,Z5540,Z1491,Z1491⟩,⟨Z2357,(R Z6160 u74 74),Z2357,Z2357⟩,⟨(R u127 Z3255 127),(R Z7070 u74 74),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z5152 u36 36),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u88 Z1652 88),(R Z5671 u36 36),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2624 113),Z6584,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3498,Z7303,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3745,Z7627,(R u65 Z129 65)⟩,⟨Z1086,(R (R Z5278 u84 84) u106 106),Z1086,Z1086⟩,⟨Z1980,Z5805,Z1980,Z1980⟩,⟨(R u58 (R u49 Z2917 49) 58),(R Z6811 u104 104),(R u58 (R u49 Z2917 49) 58),(R u58 (R u49 Z2917 49) 58)⟩⟩,⟨⟨(R u79 Z341 79),Z4637,(R Z7824 u104 104),(R u79 Z341 79)⟩,⟨Z1369,(R (R Z5386 u48 48) u86 86),Z1369,Z1369⟩,⟨Z2230,Z5968,Z2230,Z2230⟩,⟨(R u63 Z3127 63),Z6968,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4898 u48 48),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1508,Z5565,Z1508,Z1508⟩,⟨Z2390,Z6275,Z2390,Z2390⟩,⟨(R u127 Z3292 127),(R Z7103 u74 74),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z5173 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1797,(R Z5715 u36 36),Z1797,Z1797⟩,⟨Z2679,(R Z6635 u104 104),Z2679,Z2679⟩,⟨Z3543,Z7348,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3813,Z7662,(R Z190 u84 84)⟩,⟨Z1171,(R Z5305 u84 84),Z1171,Z1171⟩,⟨Z2046,(R Z5828 u48 48),Z2046,Z2046⟩,⟨(R u58 Z2984 58),Z6835,(R u58 Z2984 58),(R u58 Z2984 58)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4777 u84 84) u106 106),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1398,(R Z5416 u86 86),Z1398,Z1398⟩,⟨Z2276,Z6056,Z2276,Z2276⟩,⟨(R u58 Z3184 58),Z6989,(R u58 Z3184 58),(R u58 Z3184 58)⟩⟩,⟨⟨(R u79 Z648 79),(R Z5079 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1532,(R Z5598 u36 36),Z1532,Z1532⟩,⟨Z2492,Z6407,Z2492,Z2492⟩,⟨Z3325,(R Z7123 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R (R Z5198 u36 36) u84 84) u86 86),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1868 u98 98),(R Z5743 u48 48),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2738 113),(R Z6683 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3595,Z7420,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R Z7471 u104 104),(R u65 Z25 65)⟩,⟨Z960,(R Z5234 u84 84),Z960,Z960⟩,⟨Z1923,(R (R Z5772 u36 36) u106 106),Z1923,Z1923⟩,⟨(R u63 Z2814 63),(R Z6729 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z261,Z3862,Z7701,Z261⟩,⟨Z1265,(R (R Z5342 u36 36) u86 86),Z1265,Z1265⟩,⟨Z2143,(R (R Z5849 u48 48) u106 106),Z2143,Z2143⟩,⟨Z3068,(R (R Z6894 u74 74) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z450 65),(R Z4849 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,(R Z5499 u48 48),Z1447,Z1447⟩,⟨Z2339,(R Z6135 u74 74),Z2339,Z2339⟩,⟨(R u63 Z3239 63),(R Z7034 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z706,(R Z5134 u48 48),Z706,Z706⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5653 u36 36),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6488 u118 118),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3420,(R Z7163 u74 74),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3718,(R Z7586 u118 118),(R u1 Z90 1)⟩,⟨Z1046,(R (R Z5264 u48 48) u84 84),Z1046,Z1046⟩,⟨(R u34 Z1942 34),(R Z5789 u106 106),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2865,Z6775,Z2865,Z2865⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4273 u36 36) u86 86),(R Z7730 u118 118),(R Z297 u86 86)⟩,⟨(R u58 Z1307 58),(R Z5372 u86 86),(R u58 Z1307 58),(R u58 Z1307 58)⟩,⟨Z2203,Z5868,Z2203,Z2203⟩,⟨Z3115,Z6934,Z3115,Z3115⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4876 u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1495,(R Z5545 u36 36),Z1495,Z1495⟩,⟨Z2367,(R (R Z6164 u74 74) u118 118),Z2367,Z2367⟩,⟨(R u127 Z3259 127),(R (R Z7075 u74 74) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z5156 u36 36),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5689 u48 48) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6595 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3510,Z7321,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z153,Z3765,Z7635,Z153⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z5288 u48 48) u84 84),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2003,(R Z5812 u48 48),Z2003,Z2003⟩,⟨(R u113 Z2952 113),Z6821,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z349,(R Z4751 u84 84),(R Z7835 u118 118),Z349⟩,⟨Z1376,(R (R Z5393 u48 48) u86 86),Z1376,Z1376⟩,⟨Z2238,(R Z6003 u104 104),Z2238,Z2238⟩,⟨(R u127 Z3151 127),Z6974,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),(R Z5060 u84 84),(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,⟨Z1512,(R Z5571 u106 106),Z1512,Z1512⟩,⟨(R Z2397 u106 106),Z6284,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3296 127),(R Z7109 u74 74),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z5177 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1812,Z5723,Z1812,Z1812⟩,⟨Z2687,(R (R Z6647 u104 104) u118 118),Z2687,Z2687⟩,⟨Z3560,(R Z7363 u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3823,(R Z7668 u104 104),(R u1 Z213 1)⟩,⟨(R u88 Z1217 88),(R Z5310 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2083,(R Z5833 u48 48),Z2083,Z2083⟩,⟨(R u58 (R Z2990 u50 50) 58),(R Z6854 u118 118),(R u58 (R Z2990 u50 50) 58),(R u58 (R Z2990 u50 50) 58)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4789 u36 36) u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1405,(R Z5454 u36 36),Z1405,Z1405⟩,⟨(R u76 Z2286 76),Z6084,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u58 Z3196 58),Z7006,(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨(R u79 Z659 79),(R Z5087 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1539,Z5606,Z1539,Z1539⟩,⟨Z2503,(R Z6424 u104 104),Z2503,Z2503⟩,⟨Z3352,(R Z7142 u74 74),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5203 u84 84) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1886,(R Z5753 u36 36),Z1886,Z1886⟩,⟨(R u113 Z2745 113),(R Z6695 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3616,Z7426,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,Z7435,(R u1 Z5 1)⟩,⟨(R u82 Z910 82),(R Z5220 u84 84),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1899,(R Z5760 u36 36),Z1899,Z1899⟩,⟨Z2767,Z6715,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z232 65),Z3831,Z7674,(R u65 Z232 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5323 u48 48) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2107 u33 33),(R Z5838 u106 106),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u63 Z3025 63),(R Z6866 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4806 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1421,(R (R Z5469 u36 36) u48 48),Z1421,Z1421⟩,⟨Z2300,(R Z6106 u74 74),Z2300,Z2300⟩,⟨(R (R Z3224 u118 118) u122 122),Z7013,(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨Z682,(R Z5111 u48 48),Z682,Z682⟩,⟨Z1549,(R Z5618 u106 106),Z1549,Z1549⟩,⟨(R u49 Z2518 49),(R Z6442 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3375,(R Z7149 u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3680,Z7572,(R u1 Z36 1)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z5243 u48 48) u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u34 Z1929 34),(R Z5778 u36 36),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u127 Z2837 127),(R Z6737 u74 74),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z272,Z3874,(R Z7710 u118 118),Z272⟩,⟨(R Z1282 u81 81),(R Z5352 u86 86),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u58 (R u34 Z2150 34) 58),Z5855,(R u58 (R u34 Z2150 34) 58),(R u58 (R u34 Z2150 34) 58)⟩,⟨(R u58 Z3083 58),(R (R Z6899 u74 74) u118 118),(R u58 Z3083 58),(R u58 Z3083 58)⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4861 u36 36) u106 106),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1478,(R Z5528 u48 48),Z1478,Z1478⟩,⟨Z2345,(R (R Z6144 u74 74) u104 104),Z2345,Z2345⟩,⟨(R u127 Z3248 127),(R (R Z7061 u74 74) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z717,(R Z5141 u106 106),Z717,Z717⟩,⟨(R Z1630 u24 24),Z5662,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2598 49),Z6512,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3456,(R (R Z7170 u74 74) u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3729,(R Z7613 u104 104),(R u65 Z115 65)⟩,⟨Z1065,(R (R (R Z5270 u36 36) u84 84) u106 106),Z1065,Z1065⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),(R Z5797 u106 106),(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R Z2883 u24 24),Z6785,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u15 Z309 15),Z4417,(R Z7800 u104 104),(R u15 Z309 15)⟩,⟨(R u82 Z1325 82),(R (R Z5377 u36 36) u86 86),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z2215,(R Z5882 u74 74),Z2215,Z2215⟩,⟨(R Z3120 u122 122),(R Z6944 u118 118),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4886 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1501,(R Z5552 u106 106),Z1501,Z1501⟩,⟨Z2377,Z6246,Z2377,Z2377⟩,⟨(R u63 Z3265 63),(R Z7095 u74 74),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z742 79),Z5162,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u50 50),(R Z5704 u48 48),(R (R u34 (R Z1737 u33 33) 34) u50 50),(R (R u34 (R Z1737 u33 33) 34) u50 50)⟩,⟨Z2656,Z6616,Z2656,Z2656⟩,⟨Z3524,(R Z7336 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3774,(R Z7641 u118 118),(R (R Z167 u12 12) u36 36)⟩,⟨(R u88 Z1158 88),(R (R Z5295 u84 84) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2025 u104 104),(R (R Z5819 u48 48) u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2961 u122 122),Z6826,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z364,Z4766,Z364,Z364⟩,⟨Z1389,(R (R Z5404 u48 48) u86 86),Z1389,Z1389⟩,⟨(R (R Z2263 u36 36) u48 48),(R Z6023 u118 118),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨(R u127 Z3163 127),(R Z6980 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z5069 u48 48) u84 84),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1517,Z5579,Z1517,Z1517⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6316,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3316,(R Z7114 u74 74),Z3316,Z3316⟩⟩,⟨⟨(R u15 Z760 15),(R Z5188 u48 48),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1852,Z5731,Z1852,Z1852⟩,⟨(R Z2697 u84 84),Z6663,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3577,(R Z7380 u104 104),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3639,Z7440,(R u1 Z12 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R Z5225 u36 36) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1906,(R Z5765 u36 36),Z1906,Z1906⟩,⟨(R Z2774 u50 50),Z6720,(R Z2774 u50 50),(R Z2774 u50 50)⟩⟩,⟨⟨(R u65 Z239 65),Z3847,Z7679,(R u65 Z239 65)⟩,⟨Z1235,(R Z5329 u86 86),Z1235,Z1235⟩,⟨(R Z2131 u106 106),(R Z5842 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3050 127),(R Z6885 u74 74),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4822 u48 48),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1427,(R Z5488 u106 106),Z1427,Z1427⟩,⟨Z2319,(R Z6112 u74 74),Z2319,Z2319⟩,⟨(R (R Z3228 u118 118) u122 122),(R Z7018 u104 104),(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨Z691,(R Z5117 u36 36),Z691,Z691⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5634 u48 48) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2526 113),Z6460,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3393,(R (R Z7154 u74 74) u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3690,Z7579,(R u34 (R u1 Z42 1) 34)⟩,⟨Z980,(R Z5249 u84 84),Z980,Z980⟩,⟨Z1934,(R Z5782 u36 36),Z1934,Z1934⟩,⟨(R u127 Z2847 127),(R Z6744 u74 74),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z284,Z3880,Z7719,Z284⟩,⟨(R Z1287 u81 81),(R (R Z5359 u48 48) u86 86),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u34 Z2154 34),(R Z5859 u48 48),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u58 Z3087 58),Z6921,(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨Z512,(R Z4866 u36 36),Z512,Z512⟩,⟨Z1482,Z5533,Z1482,Z1482⟩,⟨Z2354,(R Z6155 u74 74),Z2354,Z2354⟩,⟨(R u127 Z3252 127),(R Z7065 u74 74),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z721,(R Z5148 u36 36),Z721,Z721⟩,⟨(R u88 Z1647 88),(R Z5667 u36 36),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2621 113),(R Z6528 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3463,Z7298,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3738,Z7620,(R u65 Z126 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5274 u36 36) u84 84),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R (R Z1976 u98 98) u104 104) u118 118),(R Z5801 u106 106),(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R (R Z1976 u98 98) u104 104) u118 118)⟩,⟨(R u88 Z2903 88),(R Z6791 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z334 79),Z4617,(R Z7815 u118 118),(R u79 Z334 79)⟩,⟨Z1363,(R (R Z5381 u36 36) u86 86),Z1363,Z1363⟩,⟨Z2223,Z5939,Z2223,Z2223⟩,⟨Z3124,Z6963,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z608 76),Z4892,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1505,(R Z5559 u106 106),Z1505,Z1505⟩,⟨Z2384,Z6260,Z2384,Z2384⟩,⟨(R u63 Z3271 63),(R (R Z7100 u74 74) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z5168 u48 48),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z5710 u36 36) u106 106),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R (R Z2671 u36 36) u50 50),(R Z6624 u118 118),(R (R Z2671 u36 36) u50 50),(R (R Z2671 u36 36) u50 50)⟩,⟨Z3536,Z7344,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3800,Z7657,(R u76 Z178 76)⟩,⟨(R u88 Z1165 88),(R Z5301 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2033,(R Z5824 u48 48),Z2033,Z2033⟩,⟨(R u58 Z2977 58),(R Z6832 u104 104),(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4773 u84 84),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1394,(R (R Z5412 u48 48) u86 86),Z1394,Z1394⟩,⟨Z2273,Z6038,Z2273,Z2273⟩,⟨Z3175,Z6986,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z645 79),(R Z5075 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1527,(R Z5583 u48 48),Z1527,Z1527⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6340,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3321,(R Z7120 u74 74),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5195 u84 84) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1865 u98 98) u104 104),(R Z5735 u106 106),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u49 Z2706 49),Z6675,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3591,Z7411,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,Z7458,(R u65 Z21 65)⟩,⟨Z937,(R (R Z5231 u48 48) u84 84),Z937,Z937⟩,⟨Z1919,(R (R Z5769 u36 36) u106 106),Z1919,Z1919⟩,⟨Z2806,Z6725,Z2806,Z2806⟩⟩,⟨⟨Z250,Z3859,(R Z7685 u118 118),Z250⟩,⟨Z1260,(R Z5338 u86 86),Z1260,Z1260⟩,⟨(R u34 Z2138 34),(R Z5846 u106 106),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R u127 Z3061 127),(R Z6890 u74 74),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4829,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1436 76),(R Z5492 u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2329,(R Z6126 u74 74),Z2329,Z2329⟩,⟨(R u63 Z3235 63),(R Z7029 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z696,(R Z5128 u36 36),Z696,Z696⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5640,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2531 113),Z6476,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3412,(R Z7159 u74 74),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3703,Z7583,(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z996 u18 18) u24 24),(R (R Z5258 u36 36) u84 84),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z1938,(R Z5786 u36 36),Z1938,Z1938⟩,⟨Z2855,Z6767,Z2855,Z2855⟩⟩,⟨⟨(R Z294 u86 86),Z3885,(R Z7725 u118 118),(R Z294 u86 86)⟩,⟨(R u58 Z1295 58),(R (R Z5366 u86 86) u106 106),(R u58 Z1295 58),(R u58 Z1295 58)⟩,⟨Z2191,(R Z5863 u48 48),Z2191,Z2191⟩,⟨Z3106,Z6929,Z3106,Z3106⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4873,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1492,Z5541,Z1492,Z1492⟩,⟨Z2358,(R (R Z6161 u74 74) u118 118),Z2358,Z2358⟩,⟨(R u127 Z3256 127),(R Z7071 u74 74),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5153 u36 36) u48 48),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1655,(R Z5673 u106 106),Z1655,Z1655⟩,⟨(R u113 Z2632 113),Z6588,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3505,Z7304,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3746,(R Z7628 u118 118),(R u65 Z130 65)⟩,⟨Z1096,(R (R Z5281 u48 48) u84 84),Z1096,Z1096⟩,⟨Z1983,Z5806,Z1983,Z1983⟩,⟨(R u58 (R u49 Z2920 49) 58),(R Z6816 u118 118),(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4660 u48 48) u106 106),(R Z7827 u104 104),(R u79 Z343 79)⟩,⟨Z1370,(R Z5387 u86 86),Z1370,Z1370⟩,⟨Z2235,Z5988,Z2235,Z2235⟩,⟨(R u63 Z3128 63),(R Z6969 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R Z4899 u48 48),(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1509,(R Z5567 u106 106),Z1509,Z1509⟩,⟨Z2394,Z6276,Z2394,Z2394⟩,⟨(R u127 Z3293 127),(R Z7104 u74 74),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5174 u48 48) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1798,(R Z5716 u36 36),Z1798,Z1798⟩,⟨Z2681,(R Z6639 u104 104),Z2681,Z2681⟩,⟨Z3553,Z7349,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z194,Z3814,Z7664,Z194⟩,⟨Z1174,(R (R Z5307 u48 48) u84 84),Z1174,Z1174⟩,⟨(R (R Z2051 u36 36) u48 48),Z5830,(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R u58 (R Z2986 u50 50) 58),Z6836,(R u58 (R Z2986 u50 50) 58),(R u58 (R Z2986 u50 50) 58)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4780 u48 48) u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1399,(R Z5417 u86 86),Z1399,Z1399⟩,⟨(R u76 Z2277 76),Z6060,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u58 Z3188 58),(R Z6990 u118 118),(R u58 Z3188 58),(R u58 Z3188 58)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5081 u86 86) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1533,Z5599,Z1533,Z1533⟩,⟨Z2493,Z6408,Z2493,Z2493⟩,⟨Z3326,(R Z7124 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5199 u84 84) u86 86),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z5747 u48 48),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u113 Z2739 113),(R Z6684 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3613,(R Z7421 u118 118),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3663,(R (R Z7472 u104 104) u118 118),(R u65 Z28 65)⟩,⟨Z961,(R Z5236 u84 84),Z961,Z961⟩,⟨Z1924,(R (R Z5773 u36 36) u106 106),Z1924,Z1924⟩,⟨(R u63 Z2815 63),(R Z6732 u74 74),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z262,Z3863,Z7702,Z262⟩,⟨Z1267,(R Z5343 u86 86),Z1267,Z1267⟩,⟨(R u58 (R u34 Z2144 34) 58),(R Z5850 u106 106),(R u58 (R u34 Z2144 34) 58),(R u58 (R u34 Z2144 34) 58)⟩,⟨Z3071,(R Z6895 u74 74),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z452 65),(R Z4852 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1452,Z5510,Z1452,Z1452⟩,⟨Z2341,(R Z6136 u74 74),Z2341,Z2341⟩,⟨(R u63 Z3241 63),(R Z7053 u74 74),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z707,Z5136,Z707,Z707⟩,⟨Z1606,Z5654,Z1606,Z1606⟩,⟨Z2594,Z6500,Z2594,Z2594⟩,⟨Z3425,(R Z7164 u74 74),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,(R Z7603 u118 118),(R u1 Z91 1)⟩,⟨Z1048,(R Z5266 u84 84),Z1048,Z1048⟩,⟨(R u34 Z1943 34),(R Z5792 u48 48),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2871,(R Z6777 u118 118),Z2871,Z2871⟩⟩,⟨⟨(R Z298 u86 86),(R Z4309 u86 86),(R Z7779 u104 104),(R Z298 u86 86)⟩,⟨(R Z1309 u18 18),(R (R Z5373 u36 36) u86 86),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2209,(R Z5869 u48 48),Z2209,Z2209⟩,⟨Z3116,Z6935,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z550 79),(R Z4879 u48 48),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1496,(R (R Z5547 u36 36) u48 48),Z1496,Z1496⟩,⟨Z2368,Z6234,Z2368,Z2368⟩,⟨(R u127 Z3260 127),(R Z7076 u74 74),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z732 15),Z5157,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u50 50),(R Z5692 u106 106),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u50 50),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u50 50)⟩,⟨(R u113 Z2636 113),(R Z6596 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3512,(R Z7325 u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3767,(R Z7636 u104 104),(R (R Z163 u12 12) u36 36)⟩,⟨Z1129,(R Z5290 u84 84),Z1129,Z1129⟩,⟨Z2015,(R Z5813 u48 48),Z2015,Z2015⟩,⟨(R u113 Z2953 113),(R Z6822 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z353,(R Z4758 u36 36),Z7837,Z353⟩,⟨Z1381,(R Z5396 u86 86),Z1381,Z1381⟩,⟨Z2240,Z6007,Z2240,Z2240⟩,⟨(R u127 Z3152 127),(R Z6975 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z616 76),(R Z5062 u84 84),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1513,(R Z5573 u48 48),Z1513,Z1513⟩,⟨Z2398,(R Z6286 u118 118),Z2398,Z2398⟩,⟨(R u127 Z3297 127),(R Z7110 u74 74),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z5179 u48 48),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1813,Z5724,Z1813,Z1813⟩,⟨Z2690,(R (R Z6648 u104 104) u118 118),Z2690,Z2690⟩,⟨Z3561,(R Z7368 u118 118),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3826,(R Z7669 u104 104),(R u65 Z221 65)⟩,⟨(R u88 Z1218 88),(R Z5311 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2084,(R Z5834 u48 48),Z2084,Z2084⟩,⟨(R u58 (R Z2991 u50 50) 58),(R Z6856 u104 104),(R u58 (R Z2991 u50 50) 58),(R u58 (R Z2991 u50 50) 58)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4790 u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1407,(R Z5457 u106 106),Z1407,Z1407⟩,⟨(R u76 Z2287 76),Z6088,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3197,(R Z7007 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z660 79),(R Z5092 u36 36),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1542,(R Z5608 u36 36),Z1542,Z1542⟩,⟨(R Z2504 u104 104),Z6428,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3355,(R (R Z7143 u74 74) u118 118),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z794 79),(R (R (R Z5204 u48 48) u84 84) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1892 u33 33),(R (R Z5754 u36 36) u106 106),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R Z2750 u118 118),(R Z6696 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3617,(R Z7427 u104 104),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,Z7436,(R u1 Z6 1)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R Z5221 u84 84),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨Z1900,(R (R Z5761 u36 36) u106 106),Z1900,Z1900⟩,⟨Z2768,Z6716,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z233 65),Z3832,Z7675,(R u65 Z233 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5325 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2108 u33 33),(R (R Z5839 u48 48) u106 106),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u63 Z3037 63),(R (R Z6867 u104 104) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4809 u48 48),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u76 Z1423 76),(R Z5477 u48 48),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2316,(R Z6108 u74 74),Z2316,Z2316⟩,⟨(R (R Z3225 u118 118) u122 122),(R Z7014 u118 118),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨Z688,Z5113,Z688,Z688⟩,⟨(R Z1550 u86 86),(R Z5621 u48 48),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2522 49),(R Z6443 u118 118),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3376,(R (R Z7150 u74 74) u118 118),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3682,Z7573,(R u1 Z37 1)⟩,⟨(R Z969 u81 81),(R Z5245 u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u34 Z1930 34),(R (R Z5779 u36 36) u48 48),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u127 Z2840 127),(R Z6740 u74 74),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z275,Z3875,(R Z7714 u104 104),Z275⟩,⟨(R Z1283 u81 81),(R (R Z5353 u36 36) u86 86),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u34 Z2151 34),Z5856,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R u58 Z3084 58),Z6917,(R u58 Z3084 58),(R u58 Z3084 58)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4863 u36 36),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1479,Z5530,Z1479,Z1479⟩,⟨Z2347,(R Z6147 u74 74),Z2347,Z2347⟩,⟨(R u127 Z3249 127),(R Z7062 u74 74),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z718 u74 74),(R Z5144 u48 48),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R Z1631 u24 24),(R Z5664 u36 36),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2606 49),Z6520,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3458,Z7294,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R Z7614 u104 104),(R u65 Z116 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5271 u36 36) u84 84),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R Z5798 u48 48) u106 106),(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨(R Z2884 u24 24),(R Z6786 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4557 u36 36),(R (R Z7801 u104 104) u118 118),(R u15 Z320 15)⟩,⟨(R (R Z1337 u74 74) u122 122),(R (R (R Z5378 u36 36) u48 48) u86 86),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨Z2217,Z5890,Z2217,Z2217⟩,⟨(R Z3121 u122 122),Z6959,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4887 u106 106),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1502,(R Z5555 u48 48),Z1502,Z1502⟩,⟨Z2378,Z6248,Z2378,Z2378⟩,⟨(R u63 Z3266 63),(R Z7096 u74 74),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z743 79),Z5163,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,Z5707,Z1765,Z1765⟩,⟨Z2665,Z6619,Z2665,Z2665⟩,⟨Z3528,Z7338,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3793,Z7652,(R u76 Z172 76)⟩,⟨(R u88 Z1159 88),(R (R Z5296 u84 84) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2027 u104 104),(R Z5820 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u58 Z2966 58),(R Z6827 u118 118),(R u58 Z2966 58),(R u58 Z2966 58)⟩⟩,⟨⟨Z366,(R (R Z4768 u84 84) u86 86),Z366,Z366⟩,⟨Z1390,(R Z5406 u86 86),Z1390,Z1390⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),(R Z6030 u74 74),(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨(R u127 Z3164 127),Z6983,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z5071 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1518,Z5580,Z1518,Z1518⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6323 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,(R Z7115 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z761 15),(R Z5189 u48 48),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1853,(R Z5732 u106 106),Z1853,Z1853⟩,⟨(R Z2698 u84 84),Z6664,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3578,(R (R Z7381 u104 104) u118 118),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3641,Z7441,(R (R u1 Z18 1) u33 33)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R Z5226 u84 84),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z1911,(R Z5766 u36 36),Z1911,Z1911⟩,⟨(R Z2776 u50 50),Z6722,(R Z2776 u50 50),(R Z2776 u50 50)⟩⟩,⟨⟨Z244,Z3848,(R Z7680 u118 118),Z244⟩,⟨Z1236,(R (R Z5330 u36 36) u86 86),Z1236,Z1236⟩,⟨(R Z2133 u106 106),(R (R Z5843 u48 48) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3051 127),(R Z6886 u74 74),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4824,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u76 Z1430 76),(R Z5489 u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2326,(R Z6120 u74 74),Z2326,Z2326⟩,⟨(R (R Z3229 u118 118) u122 122),(R Z7019 u104 104),(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨Z692,(R Z5123 u48 48),Z692,Z692⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5636 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),Z6464,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,(R (R Z7155 u74 74) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3691,Z7580,(R u34 (R u1 Z44 1) 34)⟩,⟨Z990,(R (R Z5251 u84 84) u106 106),Z990,Z990⟩,⟨(R u34 Z1935 34),(R (R Z5783 u36 36) u48 48),(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨(R u127 Z2849 127),(R Z6745 u74 74),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z286,Z3881,Z7720,Z286⟩,⟨Z1288,(R Z5362 u86 86),Z1288,Z1288⟩,⟨(R u58 Z2155 58),Z5860,(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨Z3091,Z6923,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z530 15),(R Z4867 u36 36),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1483,(R Z5535 u106 106),Z1483,Z1483⟩,⟨Z2355,(R Z6156 u74 74),Z2355,Z2355⟩,⟨(R u127 Z3253 127),(R (R Z7066 u74 74) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z722 u74 74),(R Z5149 u36 36),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u88 Z1649 88),(R Z5669 u36 36),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2622 113),Z6579,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3465,Z7299,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,(R Z7621 u118 118),(R u65 Z127 65)⟩,⟨Z1084,(R (R Z5275 u36 36) u84 84),Z1084,Z1084⟩,⟨Z1977,Z5802,Z1977,Z1977⟩,⟨(R (R Z2906 u104 104) u118 118),Z6806,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4621 u106 106),(R Z7819 u104 104),(R u79 Z335 79)⟩,⟨Z1364,(R Z5382 u86 86),Z1364,Z1364⟩,⟨Z2224,Z5943,Z2224,Z2224⟩,⟨(R u63 Z3125 63),(R Z6964 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u76 Z609 76),Z4893,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1506,(R Z5562 u48 48),Z1506,Z1506⟩,⟨Z2388,Z6264,Z2388,Z2388⟩,⟨(R u63 Z3273 63),(R Z7101 u74 74),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z747 79),Z5170,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z5713 u36 36) u48 48),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R (R Z2673 u36 36) u50 50),(R Z6631 u104 104),(R (R Z2673 u36 36) u50 50),(R (R Z2673 u36 36) u50 50)⟩,⟨Z3538,Z7345,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3810,(R Z7658 u118 118),(R u76 Z182 76)⟩,⟨Z1167,(R Z5302 u84 84),Z1167,Z1167⟩,⟨Z2034,Z5826,Z2034,Z2034⟩,⟨(R u58 Z2978 58),Z6833,(R u58 Z2978 58),(R u58 Z2978 58)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4774 u36 36) u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1395,(R (R Z5413 u48 48) u86 86),Z1395,Z1395⟩,⟨Z2274,Z6040,Z2274,Z2274⟩,⟨Z3177,Z6987,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z646 79),(R Z5077 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1529,Z5584,Z1529,Z1529⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6404,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3322,(R (R Z7121 u74 74) u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5196 u84 84) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z5736 u106 106),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u49 Z2707 49),Z6679,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3593,Z7412,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,(R Z7459 u118 118),(R u65 Z23 65)⟩,⟨Z940,(R Z5232 u84 84),Z940,Z940⟩,⟨Z1920,(R (R (R Z5770 u36 36) u48 48) u106 106),Z1920,Z1920⟩,⟨(R u63 Z2808 63),Z6727,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z255,Z3860,Z7697,Z255⟩,⟨Z1262,(R Z5339 u86 86),Z1262,Z1262⟩,⟨(R u58 Z2139 58),(R (R Z5847 u48 48) u106 106),(R u58 Z2139 58),(R u58 Z2139 58)⟩,⟨(R u127 Z3062 127),(R Z6892 u74 74),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4831 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u76 Z1439 76),(R Z5493 u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2330,(R Z6127 u74 74),Z2330,Z2330⟩,⟨(R u63 Z3237 63),Z7031,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z697,Z5129,Z697,Z697⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5643 u48 48),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),Z6480,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3417,(R Z7160 u74 74),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z88,Z3704,Z7584,Z88⟩,⟨Z1023,(R Z5259 u84 84),Z1023,Z1023⟩,⟨Z1940,(R Z5787 u36 36),Z1940,Z1940⟩,⟨Z2859,Z6768,Z2859,Z2859⟩⟩,⟨⟨Z295,Z3886,Z7727,Z295⟩,⟨(R u58 Z1298 58),(R (R Z5369 u48 48) u86 86),(R u58 Z1298 58),(R u58 Z1298 58)⟩,⟨Z2193,(R Z5864 u48 48),Z2193,Z2193⟩,⟨Z3107,(R Z6930 u118 118),Z3107,Z3107⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4874,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1493,(R Z5542 u36 36),Z1493,Z1493⟩,⟨Z2365,(R (R Z6162 u74 74) u118 118),Z2365,Z2365⟩,⟨(R u127 Z3257 127),(R Z7073 u74 74),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z5154 u36 36),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5679,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),Z6591,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3506,(R Z7305 u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z139,Z3756,(R Z7630 u118 118),Z139⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z5283 u84 84),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2001,(R Z5807 u48 48),Z2001,Z2001⟩,⟨(R u58 (R u49 Z2921 49) 58),Z6818,(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4661 u106 106),(R (R Z7828 u104 104) u118 118),(R u79 Z344 79)⟩,⟨Z1371,(R Z5388 u86 86),Z1371,Z1371⟩,⟨Z2236,Z5995,Z2236,Z2236⟩,⟨(R u63 Z3138 63),Z6971,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),(R Z4900 u48 48),(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨Z1510,(R (R Z5568 u48 48) u106 106),Z1510,Z1510⟩,⟨(R Z2395 u106 106),Z6280,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3294 127),(R (R Z7105 u74 74) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z5175 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1799,(R Z5718 u106 106),Z1799,Z1799⟩,⟨Z2684,(R Z6640 u104 104),Z2684,Z2684⟩,⟨Z3557,Z7350,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3816,(R Z7665 u118 118),(R u1 Z200 1)⟩,⟨Z1181,(R (R Z5308 u48 48) u84 84),Z1181,Z1181⟩,⟨(R Z2053 u36 36),Z5831,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u58 (R Z2987 u50 50) 58),(R Z6837 u118 118),(R u58 (R Z2987 u50 50) 58),(R u58 (R Z2987 u50 50) 58)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4782 u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1401,(R Z5427 u48 48),Z1401,Z1401⟩,⟨(R u76 Z2278 76),Z6068,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u58 Z3194 58),Z7001,(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5084 u48 48) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1536,(R Z5601 u106 106),Z1536,Z1536⟩,⟨(R Z2501 u104 104),Z6416,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3328,(R Z7125 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R (R Z5201 u84 84) u86 86) u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1871,(R Z5748 u48 48),Z1871,Z1871⟩,⟨(R u113 Z2743 113),Z6691,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3614,Z7423,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3665,(R Z7486 u118 118),(R u65 Z30 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z5237 u36 36) u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u34 Z1925 34),(R Z5774 u36 36),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u63 Z2823 63),(R Z6733 u74 74),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z263,Z3864,(R Z7703 u118 118),Z263⟩,⟨Z1268,(R (R Z5345 u86 86) u106 106),Z1268,Z1268⟩,⟨(R u34 Z2145 34),(R Z5851 u106 106),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u58 Z3073 58),(R Z6896 u74 74),(R u58 Z3073 58),(R u58 Z3073 58)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4855 u48 48),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1454,(R Z5517 u48 48),Z1454,Z1454⟩,⟨Z2342,(R Z6139 u74 74),Z2342,Z2342⟩,⟨(R u63 Z3242 63),(R Z7055 u74 74),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z711,Z5137,Z711,Z711⟩,⟨(R Z1627 u24 24),(R Z5656 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2595 49),Z6504,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3451,(R (R Z7165 u74 74) u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3722,(R Z7605 u104 104),(R u1 Z92 1)⟩,⟨Z1049,(R Z5267 u84 84),Z1049,Z1049⟩,⟨Z1944,Z5794,Z1944,Z1944⟩,⟨Z2873,Z6781,Z2873,Z2873⟩⟩,⟨⟨(R Z299 u86 86),(R Z4405 u48 48),(R (R Z7780 u104 104) u118 118),(R Z299 u86 86)⟩,⟨Z1315,(R (R Z5374 u36 36) u86 86),Z1315,Z1315⟩,⟨Z2210,(R Z5870 u48 48),Z2210,Z2210⟩,⟨Z3117,Z6937,Z3117,Z3117⟩⟩,⟨⟨(R u79 Z551 79),(R Z4883 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1497,(R Z5548 u36 36),Z1497,Z1497⟩,⟨(R Z2369 u48 48),Z6236,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3261 127),(R Z7078 u74 74),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z5158 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u36 36),(R Z5694 u48 48),(R (R u34 (R Z1734 u33 33) 34) u36 36),(R (R u34 (R Z1734 u33 33) 34) u36 36)⟩,⟨Z2647,(R Z6603 u104 104),Z2647,Z2647⟩,⟨Z3515,(R Z7330 u118 118),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3769,Z7638,(R Z164 u36 36)⟩,⟨(R Z1153 u24 24),(R Z5291 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2016,Z5816,Z2016,Z2016⟩,⟨(R u113 Z2955 113),Z6823,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z354,Z4759,(R Z7840 u118 118),Z354⟩,⟨Z1382,(R (R (R Z5399 u48 48) u86 86) u106 106),Z1382,Z1382⟩,⟨Z2241,Z6016,Z2241,Z2241⟩,⟨(R u127 Z3153 127),Z6977,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),(R (R Z5063 u36 36) u84 84),(R u76 (R Z617 u74 74) 76),(R u76 (R Z617 u74 74) 76)⟩,⟨Z1514,Z5575,Z1514,Z1514⟩,⟨(R Z2399 u106 106),(R Z6288 u118 118),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3298 127),(R (R Z7111 u74 74) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z5183 u48 48),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1814,(R Z5725 u106 106),Z1814,Z1814⟩,⟨Z2694,Z6655,Z2694,Z2694⟩,⟨Z3564,Z7374,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3827,(R Z7670 u104 104),(R u65 Z225 65)⟩,⟨(R u88 Z1228 88),(R Z5312 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2095,Z5835,Z2095,Z2095⟩,⟨Z3018,Z6860,Z3018,Z3018⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4792 u86 86) u106 106),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1409,Z5462,Z1409,Z1409⟩,⟨(R u76 Z2288 76),Z6092,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3201,(R Z7009 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z669,(R Z5095 u106 106),Z669,Z669⟩,⟨Z1545,(R Z5609 u36 36),Z1545,Z1545⟩,⟨(R Z2505 u104 104),Z6436,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3357,(R (R Z7145 u74 74) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5206 u84 84) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1893 u33 33),(R (R Z5757 u36 36) u48 48),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2757,(R Z6703 u118 118),Z2757,Z2757⟩,⟨Z3618,Z7429,Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34956 ok34956)
