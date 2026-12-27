import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s28786 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440955) (lf 9002920932959310135346) (lf 57349)) (node (lf 15100813469) (lf 1134986279256752144) (lf 15100813469) (lf 15100813469)) (node (lf 12175328519692063694914) (lf 9150566962934502342742) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1941733) (lf 945830694041813000) (lf 1941733) (lf 1941733))) (node (node (lf 5033517067) (lf 3285391) (lf 1062968266563715152) (lf 5033517067)) (node (lf 1400875) (lf 1008923970718318616) (lf 1400875) (lf 1400875)) (node (lf 64327672078421) (lf 1004421474092253204) (lf 64327672078421) (lf 64327672078421)) (node (lf 7986798647) (lf 9002812825677532119052) (lf 7986798647) (lf 7986798647))) (node (node (lf 79724123619464) (lf 981874339434151964) (lf 79724123619464) (lf 79724123619464)) (node (lf 16443220117) (lf 9297996775047603634216) (lf 16443220117) (lf 16443220117)) (node (lf 68725987057755) (lf 118753631862840) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719085) (lf 8117540251321749930004) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698127515) (lf 783705503086870544) (lf 14698127515) (lf 14698127515)) (node (lf 12685107357) (lf 1116992771199762486) (lf 12685107357) (lf 12685107357)) (node (lf 7852597349) (lf 1044956066809110620) (lf 7852597349) (lf 7852597349)) (node (lf 3260685) (lf 990883183661285414) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204363) (lf 3457353) (lf 972888576092618808) (lf 1204363)) (node (lf 10773348921001831055364) (lf 981870486713761816) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1941725) (lf 860280996443275272) (lf 1941725) (lf 1941725)) (node (lf 7449944113) (lf 7969840191345168711688) (lf 7449944113) (lf 7449944113))) (node (node (lf 86321394720907) (lf 3539321) (lf 9003056064037875679324) (lf 86321394720907)) (node (lf 12617859212) (lf 7084333436405832597532) (lf 12617859212) (lf 12617859212)) (node (lf 9076798002144061571270) (lf 127556167467044) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528305946681) (lf 8560262104693537964044) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14161436819) (lf 837765192699297838) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730988573316399126) (lf 9150593959243499175976) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16980353243) (lf 1044943978019749958) (lf 16980353243) (lf 16980353243)) (node (lf 974943) (lf 118753161773092) (lf 974943) (lf 974943))) (node (node (lf 85837127663781805736280076) (lf 702640712344371216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516143) (lf 8265105217603160948794) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 6936606350433440595976) (lf 6912794663) (lf 6912794663)) (node (lf 3522841) (lf 846774590507466800) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617319431) (lf 3539285) (lf 990895278289190972) (lf 2617319431)) (node (lf 8486322024707362447522) (lf 927837185984806936) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1071978770998018190) (lf 1044909887320743944) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986896947) (lf 8117513223126915891208) (lf 7986896947) (lf 7986896947))) (node (node (lf 1140973575) (lf 95668450910254) (lf 1140973575) (lf 1140973575)) (node (lf 855780147877691534) (lf 9298023790048298139676) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 66526963769429) (lf 1062954526560845862) (lf 66526963769429) (lf 66526963769429)) (node (lf 1121531563521933528) (lf 81369229557780) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1237015) (lf 981884785264377910) (lf 1237015) (lf 1237015)) (node (lf 66524816023577) (lf 7896071250339426730030) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332555800657) (lf 122609640030288) (lf 53332555800657) (lf 53332555800657)) (node (lf 1958079) (lf 118753162035236) (lf 1958079) (lf 1958079))) (node (node (lf 188431) (lf 7600842263873569800208) (lf 188431) (lf 188431)) (node (lf 581699) (lf 9298122889031309770816) (lf 581699) (lf 581699)) (node (lf 136904835915945) (lf 7453151213295266594824) (lf 136904835915945) (lf 136904835915945)) (node (lf 3260709) (lf 945864778902454320) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1677860873) (lf 3318163) (lf 9003002008747719229510) (lf 1677860873)) (node (lf 26940786647049) (lf 981890277923356696) (lf 26940786647049) (lf 26940786647049)) (node (lf 102158438002440724053245970) (lf 1062926485121916940) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936103172250681428) (lf 8117234002149041668108) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 9346855575561) (lf 1008895936393117712) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466419) (lf 6862972514117985091624) (lf 1466419) (lf 1466419)) (node (lf 16644833497) (lf 6375997488) (lf 16644833497) (lf 16644833497)) (node (lf 16846250171) (lf 7305757411287486660628) (lf 16846250171) (lf 16846250171))) (node (node (lf 48932092846101) (lf 981897979403911246) (lf 48932092846101) (lf 48932092846101)) (node (lf 138001260109995) (lf 9150593962542034059310) (lf 138001260109995) (lf 138001260109995)) (node (lf 876647) (lf 972892974609006674) (lf 876647) (lf 876647)) (node (lf 17249018081) (lf 91263223595046) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564815) (lf 9297996761853464100880) (lf 1564815) (lf 1564815)) (node (lf 5973352519) (lf 8265123242996786741326) (lf 5973352519) (lf 5973352519)) (node (lf 15906726059) (lf 972852292208590856) (lf 15906726059) (lf 15906726059)) (node (lf 3211569) (lf 1044950569250865200) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548869) (lf 3277117) (lf 1062947375842721842) (lf 548869)) (node (lf 1008911880453062800) (lf 9298122862643030704144) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 99740291233317385788735498) (lf 9150593986731289870426) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 909415) (lf 1062924286098276360) (lf 909415) (lf 909415))) (node (node (lf 11476787339) (lf 3482023) (lf 1098999263142838352) (lf 11476787339)) (node (lf 12550791339) (lf 1135026961187029016) (lf 12550791339) (lf 12550791339)) (node (lf 12544200349672429731860) (lf 1062954525352886292) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16712130775) (lf 1044912086343680012) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 837761900606865448) (lf 1204243) (lf 1204243)) (node (lf 16376021140) (lf 8043645199630836695080) (lf 16376021140) (lf 16376021140)) (node (lf 68725718605853) (lf 127558314950712) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131228) (lf 9003056024455457079316) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698111115) (lf 927820693310210064) (lf 14698111115) (lf 14698111115)) (node (lf 1581245) (lf 9150566945342316298294) (lf 1581245) (lf 1581245)) (node (lf 7852564517) (lf 1062977068226936936) (lf 7852564517) (lf 7852564517)) (node (lf 3457297) (lf 8707854085975643488294) (lf 3457297) (lf 3457297)))) (node (node (node (lf 872488965) (lf 3293515) (lf 127550328799288) (lf 872488965)) (node (lf 88859811120685952419553314) (lf 783718697226534936) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 129757137682572) (lf 891787499385962504) (lf 129757137682572) (lf 129757137682572)) (node (lf 7315529777) (lf 8117459179931387346952) (lf 7315529777) (lf 7315529777))) (node (node (lf 1155211) (lf 3391869) (lf 1155211) (lf 1155211)) (node (lf 129754989936780) (lf 9150368772665060474908) (lf 129754989936780) (lf 129754989936780)) (node (lf 9076798001593970114710) (lf 860280998456541222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950812216) (lf 846758097832935444) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 46731190509587) (lf 927837191689322542) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107989974220161190) (lf 7600878309163263246382) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 139103322218653) (lf 1062958370959122502) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105591) (lf 97861903990820) (lf 2105591) (lf 2105591))) (node (node (lf 103914386137229) (lf 6420223621556246741008) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564847) (lf 927847081992372288) (lf 1564847) (lf 1564847)) (node (lf 15638257831) (lf 7748263089678137262088) (lf 15638257831) (lf 15638257831)) (node (lf 3473693) (lf 111055640920112) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134560903) (lf 3490135) (lf 8560280145480326545468) (lf 10134560903)) (node (lf 1384489) (lf 1116988373152940056) (lf 1384489) (lf 1384489)) (node (lf 5436465169) (lf 666609717040283660) (lf 5436465169) (lf 5436465169)) (node (lf 16443662547) (lf 8707836055084459556872) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301723143) (lf 79169333690384) (lf 5301723143) (lf 5301723143)) (node (lf 8781505959233624260750) (lf 9150512887853136592924) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 66526426865689) (lf 972882534281707562) (lf 66526426865689) (lf 66526426865689)) (node (lf 8389615731) (lf 1044916484390125588) (lf 8389615731) (lf 8389615731))) (node (node (lf 5838675991) (lf 927843788759089210) (lf 5838675991) (lf 5838675991)) (node (lf 11511308769138242289688) (lf 9298023799943902789678) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 106390194929471084095471648) (lf 120959097602128) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1056893) (lf 134148203872292) (lf 1056893) (lf 1056893))) (node (node (lf 1319067) (lf 8264925050528321617936) (lf 1319067) (lf 1319067)) (node (lf 1867908) (lf 9150593972437638709312) (lf 1867908) (lf 1867908)) (node (lf 128108541542568) (lf 8117233999950018412552) (lf 128108541542568) (lf 128108541542568)) (node (lf 3211559) (lf 111056043720752) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92918464454791) (lf 3473761) (lf 1044946171204337738) (lf 92918464454791)) (node (lf 57727112224777) (lf 113255335444504) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410953375891) (lf 105013292957716) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028083) (lf 990868890009763852) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 44531361882121) (lf 95668450738200) (lf 44531361882121) (lf 44531361882121)) (node (lf 11289920813158002606098) (lf 8264925063722461151272) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 104576584825608357357895706) (lf 120959097602096) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084845) (lf 8560136008302017871892) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 84628054252200188107210772) (lf 117658683621460) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9224227824150619963546) (lf 837769591886659638) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892581) (lf 1044957723190165586) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 1044926379994775590) (lf 3162371) (lf 3162371))) (node (node (lf 2214830105) (lf 8043645186436697161744) (lf 2214830105) (lf 2214830105)) (node (lf 5973270537) (lf 9298167932724164952142) (lf 5973270537) (lf 5973270537)) (node (lf 16846250155) (lf 1098953083654012936) (lf 16846250155) (lf 16846250155)) (node (lf 3277107) (lf 1062968266563715120) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 103359462211640) (lf 77978150488493595035746308)) (node (lf 352291) (lf 9150593946049359642640) (lf 352291) (lf 352291)) (node (lf 15772377291) (lf 12818571320) (lf 15772377291) (lf 15772377291)) (node (lf 16040943823) (lf 891787497708126216) (lf 16040943823) (lf 16040943823))) (node (node (lf 7453250302387237781643) (lf 3277173) (lf 8117540285406610391122) (lf 7453250302387237781643)) (node (lf 15772115115) (lf 6862945485923151052828) (lf 15772115115) (lf 15772115115)) (node (lf 103367511432038939215052822) (lf 105014500835364) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781975) (lf 945832893065330700) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570207763) (lf 981877088682983464) (lf 5570207763) (lf 5570207763)) (node (lf 31339772796967) (lf 8265069178910537269288) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718556701) (lf 990895278490615868) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872510601273245884) (lf 91264834125860) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 15944730714125) (lf 1008885487810838544) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980123837) (lf 8265006138411358617658) (lf 16980123837) (lf 16980123837)) (node (lf 16443613413) (lf 1099005867393450088) (lf 16443613413) (lf 16443613413)) (node (lf 3277077) (lf 972870983906426922) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3490127) (lf 990910671452045368) (lf 2483134469)) (node (lf 96218610196615) (lf 92364614205464) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644900102929465358) (lf 74773166686216) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577299093589848621104) (lf 8117477194329896861704) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 10537279629) (lf 3539325) (lf 10537279629) (lf 10537279629)) (node (lf 26941189349391) (lf 8264961085922410414108) (lf 26941189349391) (lf 26941189349391)) (node (lf 66526426882133) (lf 860290894061338662) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775456473) (lf 990873288056274964) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10182728842672787832836) (lf 1008901984982138926) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35737953558569) (lf 9297978763947629002798) (lf 35737953558569) (lf 35737953558569)) (node (lf 778331) (lf 972888583004946506) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 120952453529636) (lf 2056439) (lf 2056439))) (node (node (lf 8117414157133615939724) (lf 756683907872915472) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96718788228421268288241712) (lf 9150512907644345892928) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16577781927) (lf 8707493781512778776584) (lf 16577781927) (lf 16577781927)) (node (lf 3408159) (lf 120952453529648) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 990900775847329862) (lf 13355835527)) (node (lf 57727112241189) (lf 100061195714584) (lf 57727112241189) (lf 57727112241189)) (node (lf 794705) (lf 105012756348940) (lf 794705) (lf 794705)) (node (lf 16846315731) (lf 9003056017858387312648) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745239183) (lf 783715955024183312) (lf 11745239183) (lf 11745239183)) (node (lf 35737416622097) (lf 1134992876326518812) (lf 35737416622097) (lf 35737416622097)) (node (lf 8120901657) (lf 105015306240048) (lf 8120901657) (lf 8120901657)) (node (lf 8255135803) (lf 846758097833099284) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642899) (lf 1008908582051905594) (lf 14429642899) (lf 14429642899)) (node (lf 67623924949035) (lf 1008901980485746734) (lf 67623924949035) (lf 67623924949035)) (node (lf 1153045214564942040) (lf 127550328922192) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8658034785) (lf 1062968266563715108) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826977) (lf 7600878292670588829712) (lf 1826977) (lf 1826977)) (node (lf 98531217821735768159698950) (lf 981897974504915022) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 747672307484622856) (lf 1925227) (lf 1925227)) (node (lf 3424553) (lf 1062960569982206000) (lf 3424553) (lf 3424553)))) (node (node (node (lf 756683911430455428) (lf 3162467) (lf 8707908148962381332554) (lf 756683911430455428)) (node (lf 57728185999369) (lf 1117005965339246616) (lf 57728185999369) (lf 57728185999369)) (node (lf 133055269986450) (lf 909808494965243924) (lf 133055269986450) (lf 133055269986450)) (node (lf 16980582645) (lf 76969572433932) (lf 16980582645) (lf 16980582645))) (node (node (lf 82209907429028706310520840) (lf 756694358065217564) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 16308953267) (lf 819747496795750440) (lf 16308953267) (lf 16308953267)) (node (lf 138003407855819) (lf 134148203995184) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366077) (lf 945837291111841812) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1946378251) (lf 123151745450051) (lf 1946378251) (lf 1946378251)) (node (lf 68723839311931) (lf 8043645207327418089526) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925351) (lf 990910678095855704) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 1044926379994841126) (lf 3285391) (lf 3285391))) (node (node (lf 2214797329) (lf 927820693713305616) (lf 2214797329) (lf 2214797329)) (node (lf 7047094281) (lf 1117010363385823316) (lf 7047094281) (lf 7047094281)) (node (lf 8389501035) (lf 7969741112153366380552) (lf 8389501035) (lf 8389501035)) (node (lf 3424567) (lf 1062977062656868400) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 972886377069330488) (lf 1335429)) (node (lf 1466531) (lf 783712100156669976) (lf 1466531) (lf 1466531)) (node (lf 1810635) (lf 666607518017028104) (lf 1810635) (lf 1810635)) (node (lf 16040714415) (lf 990866690986672136) (lf 16040714415) (lf 16040714415))) (node (node (lf 1206973497100812292) (lf 3375481) (lf 8560280160873489334360) (lf 1206973497100812292)) (node (lf 12684976269) (lf 9150341751067296202780) (lf 12684976269) (lf 12684976269)) (node (lf 135804250415303) (lf 12818448420) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440393785) (lf 1062926485121794060) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12013707411) (lf 1134999476013858856) (lf 12013707411) (lf 12013707411)) (node (lf 65424633258023) (lf 1134999473396285480) (lf 65424633258023) (lf 65424633258023)) (node (lf 12839492372788973043740) (lf 122608834707526) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1007735) (lf 97859890708516) (lf 1007735) (lf 1007735))) (node (node (lf 51131384569869) (lf 6420169578360718196752) (lf 51131384569869) (lf 51131384569869)) (node (lf 16980091037) (lf 8265069188806141919290) (lf 16980091037) (lf 16980091037)) (node (lf 7986815079) (lf 6272523563778688778248) (lf 7986815079) (lf 7986815079)) (node (lf 3408153) (lf 8560280135584721895466) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1122437) (lf 3277139) (lf 1044956066809086008) (lf 1122437)) (node (lf 100617059360903) (lf 1134999473395925016) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532684431) (lf 972852292678778888) (lf 131405532684431) (lf 131405532684431)) (node (lf 1990771) (lf 990866690986868744) (lf 1990771) (lf 1990771))) (node (node (lf 1155205) (lf 3473791) (lf 1155205) (lf 1155205)) (node (lf 91277957943850287122169870) (lf 864776895999770652) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8120901719) (lf 91265841102886) (lf 8120901719) (lf 8120901719)) (node (lf 141303956185305) (lf 9002776801278559600660) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10182981046451145187332) (lf 837769597188259894) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 66524279136297) (lf 9150422825756193669166) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827035) (lf 1062960569982378058) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 972886377069330468) (lf 2023663) (lf 2023663))) (node (node (lf 778273) (lf 9297915697060171284496) (lf 778273) (lf 778273)) (node (lf 106115624304800) (lf 1116998268757901376) (lf 106115624304800) (lf 106115624304800)) (node (lf 8121032805) (lf 666607514862911496) (lf 8121032805) (lf 8121032805)) (node (lf 3522847) (lf 990895278289027120) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1122313) (lf 3244381) (lf 8117540278809540624454) (lf 1122313)) (node (lf 31338833174537) (lf 102260219002904) (lf 31338833174537) (lf 31338833174537)) (node (lf 1728595) (lf 1044940126306500620) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 6936642381429482881036) (lf 2007157) (lf 2007157))) (node (node (lf 11745222791) (lf 927831143100301328) (lf 11745222791) (lf 11745222791)) (node (lf 4362477609) (lf 9150566931048665137180) (lf 4362477609) (lf 4362477609)) (node (lf 15034163414) (lf 108864469516336) (lf 15034163414) (lf 15034163414)) (node (lf 16980598971) (lf 990873288056438804) (lf 16980598971) (lf 16980598971))) (node (node (lf 963870385950048390) (lf 1008911880586788928) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916399648939) (lf 9150548926545760272430) (lf 103916399648939) (lf 103916399648939)) (node (lf 1153045214564909216) (lf 134153237332048) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8657838145) (lf 1062977062656868388) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826971) (lf 9297978747454954586128) (lf 1826971) (lf 1826971)) (node (lf 117661570228358) (lf 8043744299713359953998) (lf 117661570228358) (lf 117661570228358)) (node (lf 7315742763) (lf 891787497707962376) (lf 7315742763) (lf 7315742763)) (node (lf 3309867) (lf 127550328799280) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1138699) (lf 3342691) (lf 1062964968028782672) (lf 1138699)) (node (lf 15570641062) (lf 123151745450008) (lf 15570641062) (lf 15570641062)) (node (lf 48933972369429) (lf 945837291984273428) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023543) (lf 1044912086343614476) (lf 2023543) (lf 2023543))) (node (node (lf 79724190736521) (lf 864780749122306076) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929061901273685835922) (lf 7084387486198430908456) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029609626) (lf 972875382422962226) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419772) (lf 1062930883168305172) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6107389979) (lf 1135026963804553306) (lf 6107389979) (lf 6107389979)) (node (lf 12953559227) (lf 7896134305132256542774) (lf 12953559227) (lf 12953559227)) (node (lf 1990819) (lf 1062968272133914712) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 7969885243834116915238) (lf 3211529) (lf 3211529))) (node (node (lf 6509830161) (lf 9150512881256066826256) (lf 6509830161) (lf 6509830161)) (node (lf 12101532535098593296392) (lf 1117015860944044116) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 16980484331) (lf 74770549178376) (lf 16980484331) (lf 16980484331)) (node (lf 3211577) (lf 1098976173398360114) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 90117) (lf 3473723) (lf 945853783786258482) (lf 90117)) (node (lf 12953329809) (lf 8043744265628499492880) (lf 12953329809) (lf 12953329809)) (node (lf 12175256455500754599946) (lf 9298140915524447191126) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2072813) (lf 972852292208689160) (lf 2072813) (lf 2072813))) (node (node (lf 9597722763) (lf 3375473) (lf 1098997064119550032) (lf 9597722763)) (node (lf 10994736874783047434250) (lf 1117010363385823256) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51133264076821) (lf 990873288258060308) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986667575) (lf 846753699786588172) (lf 7986667575) (lf 7986667575))) (node (node (lf 87970662170764) (lf 1134996726765027356) (lf 87970662170764) (lf 87970662170764)) (node (lf 12617924756) (lf 7600923341861002149928) (lf 12617924756) (lf 12617924756)) (node (lf 53332555816989) (lf 122610042732600) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719069) (lf 8560262109091584475156) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12550627475) (lf 819734300642705424) (lf 12550627475) (lf 12550627475)) (node (lf 16980091067) (lf 1135007169977679926) (lf 16980091067) (lf 16980091067)) (node (lf 7047258149) (lf 1044957723861254236) (lf 7047258149) (lf 7047258149)) (node (lf 3293453) (lf 1044926379995037734) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3162443) (lf 115454224498744) (lf 1335443)) (node (lf 1315106069256880132) (lf 1008892084880637976) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1810573) (lf 105012487651336) (lf 1810573) (lf 1810573)) (node (lf 7315726417) (lf 8117414143935113560072) (lf 7315726417) (lf 7315726417))) (node (node (lf 9731940491) (lf 3187075) (lf 9003074085033454960744) (lf 9731940491)) (node (lf 15839232170) (lf 783712102706954268) (lf 15839232170) (lf 15839232170)) (node (lf 8191327264458147414166) (lf 127550328922148) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66527500640313) (lf 9003001976861882023948) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1220629) (lf 864786790262095907) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 9298167911833444024360) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853149) (lf 1044943972181205062) (lf 14832853149) (lf 14832853149)) (node (lf 909407) (lf 120952453464100) (lf 909407) (lf 909407))) (node (node (lf 85837127663781805736230924) (lf 8043483056850111528976) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1581247) (lf 8265123232001670463546) (lf 1581247) (lf 1581247)) (node (lf 16040927463) (lf 7305541231908302716936) (lf 16040927463) (lf 16040927463)) (node (lf 3375389) (lf 97861903990832) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764803079) (lf 3359063) (lf 1044938474622943292) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 95663149137944) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781650092016033906830) (lf 1044957718224109576) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 9002956938666584981512) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154255887) (lf 117658683621443) (lf 3154255887) (lf 3154255887)) (node (lf 1071961176664260774) (lf 7896134290838605381660) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53332287332377) (lf 1098983323579875366) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153058410315186392) (lf 945837291111579668) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1677910035) (lf 1008906383028650038) (lf 1677910035) (lf 1677910035)) (node (lf 66524279021593) (lf 8043645202929371578414) (lf 66524279021593) (lf 66524279021593)) (node (lf 106390194929471084095537232) (lf 118760074313808) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 9445859000902036996286) (lf 120952453726244) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 778263) (lf 783705505637187600) (lf 778263) (lf 778263)) (node (lf 614467) (lf 8265123235300205346880) (lf 614467) (lf 614467)) (node (lf 136904835899561) (lf 666607517010395144) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309861) (lf 972886377069330480) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2751602697) (lf 3375457) (lf 8707908146763358076998) (lf 2751602697)) (node (lf 57727649128485) (lf 1008911876090232856) (lf 57727649128485) (lf 57727649128485)) (node (lf 102158438020455122562727954) (lf 1098955282677751820) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724918087124272316500) (lf 9002677717688710758412) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 26939175854093) (lf 1134996725959720976) (lf 26939175854093) (lf 26939175854093)) (node (lf 32439284424723) (lf 7084333443002902364200) (lf 32439284424723) (lf 32439284424723)) (node (lf 1794139) (lf 115461539381296) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 7453331363877431509012) (lf 16846119099) (lf 16846119099))) (node (node (lf 48932092846089) (lf 1008919577168183374) (lf 48932092846089) (lf 48932092846089)) (node (lf 7010609527555859234970) (lf 9298167915131978907694) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942183) (lf 1004421478253002834) (lf 942183) (lf 942183)) (node (lf 17249018049) (lf 846767993437683750) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826959) (lf 7600923328666862616592) (lf 1826959) (lf 1826959)) (node (lf 7047094343) (lf 9150566958536455831630) (lf 7047094343) (lf 7047094343)) (node (lf 16040943819) (lf 990866690986508296) (lf 16040943819) (lf 16040943819)) (node (lf 3162419) (lf 1062964968028782640) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 90119) (lf 3350935) (lf 1098976173398556722) (lf 90119)) (node (lf 1335331) (lf 8265123208911926280208) (lf 1335331) (lf 1335331)) (node (lf 14698537163) (lf 9298167939321234718810) (lf 14698537163) (lf 14698537163)) (node (lf 909391) (lf 1098953083654111240) (lf 909391) (lf 909391))) (node (node (lf 11476885643) (lf 3506545) (lf 1062977062656868432) (lf 11476885643)) (node (lf 11745452171) (lf 1117015860944044056) (lf 11745452171) (lf 11745452171)) (node (lf 1761367) (lf 1098983322371915796) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 846753701128798220) (lf 16712130743) (lf 16712130743))) (node (node (lf 1543675923) (lf 864783491727163427) (lf 1543675923) (lf 1543675923)) (node (lf 134153036513428) (lf 8265006128515753967656) (lf 134153036513428) (lf 134153036513428)) (node (lf 68725987057749) (lf 129749620613176) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345131196) (lf 9003074038853966594068) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14698373275) (lf 79170474541072) (lf 14698373275) (lf 14698373275)) (node (lf 12953559197) (lf 9150593966940080570422) (lf 12953559197) (lf 12953559197)) (node (lf 15906709733) (lf 1062977062656868447) (lf 15906709733) (lf 15906709733)) (node (lf 3490065) (lf 846770192460939306) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409359877) (lf 3342667) (lf 129749620490296) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 819747494782369816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 1004411577682149384) (lf 1695823) (lf 1695823)) (node (lf 7047094321) (lf 8707754990291166740488) (lf 7047094321) (lf 7047094321))) (node (node (lf 9731940485) (lf 3416479) (lf 9731940485) (lf 9731940485)) (node (lf 15839232140) (lf 9297942725255005323292) (lf 15839232140) (lf 15839232140)) (node (lf 1777753) (lf 105014500917286) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445145505848) (lf 81369229459476) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 15944596496389) (lf 95668451049518) (lf 15944596496389) (lf 15944596496389)) (node (lf 1107989974220161174) (lf 819750795330633774) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1135030266232520860) (lf 1098987168514957382) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105583) (lf 1098976173398310948) (lf 2105583) (lf 2105583))) (node (node (lf 121508719730837) (lf 6715371526736136437776) (lf 121508719730837) (lf 121508719730837)) (node (lf 1581121) (lf 7896134310629814681664) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 7969624018563054534664) (lf 16040911047) (lf 16040911047)) (node (lf 3490077) (lf 5369167920) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3211609) (lf 8707908141265799938108) (lf 11208302727)) (node (lf 26940786663461) (lf 1135002771930857496) (lf 26940786663461) (lf 26940786663461)) (node (lf 6510223439) (lf 860278797688422412) (lf 6510223439) (lf 6510223439)) (node (lf 16443662515) (lf 8560280116893024223240) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301985295) (lf 734172510832263184) (lf 5301985295) (lf 5301985295)) (node (lf 35737416622121) (lf 981870486714220572) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120967257) (lf 972870984376451114) (lf 8120967257) (lf 8120967257)) (node (lf 8389615723) (lf 1062930883168043028) (lf 8389615723) (lf 8389615723))) (node (node (lf 3691175955) (lf 102265520816186) (lf 3691175955) (lf 3691175955)) (node (lf 1531963) (lf 927837186387722286) (lf 1531963) (lf 1531963)) (node (lf 106390194929471083827036192) (lf 120952655151184) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658067553) (lf 990907372917112868) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319063) (lf 9150368766067990708240) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 9298167925027583557696) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425576) (lf 8559955857719852957704) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3227943) (lf 972888576092618800) (lf 3227943) (lf 3227943)))) (node (node (node (lf 92918464454789) (lf 3490145) (lf 1062960569982255178) (lf 92918464454789)) (node (lf 31339370061833) (lf 963883575726948376) (lf 31339370061833) (lf 31339370061833)) (node (lf 133605092909203) (lf 846758100181942292) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712114419) (lf 1044912086343516172) (lf 16712114419) (lf 16712114419))) (node (node (lf 44533509398541) (lf 95662008287256) (lf 44533509398541) (lf 44533509398541)) (node (lf 11289920815357025861650) (lf 9150368779262130241576) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510733439179) (lf 127556167467056) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732019261) (lf 8707709960891962720276) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 84628054252200188107210760) (lf 119857706909780) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9224227823600260169882) (lf 9297996782744185028662) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 1062964973599031378) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 801731998506172454) (lf 3187075) (lf 3187075))) (node (node (lf 2214830097) (lf 8265006115321614434320) (lf 2214830097) (lf 2214830097)) (node (lf 7047012361) (lf 9298276019115222040654) (lf 7047012361) (lf 7047012361)) (node (lf 15772246187) (lf 747672308155727880) (lf 15772246187) (lf 15772246187)) (node (lf 3309875) (lf 1044956066809086000) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1106053) (lf 3473729) (lf 972880879511109688) (lf 1106053)) (node (lf 417827) (lf 9298167898639304491024) (lf 417827) (lf 417827)) (node (lf 14698504331) (lf 115461539487826) (lf 14698504331) (lf 14698504331)) (node (lf 16040943791) (lf 909801896486043656) (lf 16040943791) (lf 16040943791))) (node (node (lf 1155085) (lf 3309941) (lf 9002984000946279481426) (lf 1155085)) (node (lf 15771984011) (lf 7084306414808068325404) (lf 15771984011) (lf 15771984011)) (node (lf 103367511432038389123694614) (lf 12818186276) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781943) (lf 972854491232206860) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570453523) (lf 1008898686447255592) (lf 5570453523) (lf 5570453523)) (node (lf 31339772796951) (lf 963862685006069800) (lf 31339772796951) (lf 31339772796951)) (node (lf 12839492374438441861204) (lf 909835989198389318) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1056887) (lf 972868784883023908) (lf 1056887) (lf 1056887))) (node (node (lf 33537050976269) (lf 1116971880478343184) (lf 33537050976269) (lf 33537050976269)) (node (lf 139101174472861) (lf 9298023806540972556346) (lf 139101174472861) (lf 139101174472861)) (node (lf 1941733) (lf 1099008059235991647) (lf 1941733) (lf 1941733)) (node (lf 3293461) (lf 846770193803214890) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483200005) (lf 3539279) (lf 1044953867785797688) (lf 2483200005)) (node (lf 127005338443943) (lf 963862685005709336) (lf 127005338443943) (lf 127005338443943)) (node (lf 100949364644900102929432590) (lf 122604673957896) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380159482921353264) (lf 9002920909869565952008) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 1187981) (lf 3359103) (lf 1187981) (lf 1187981)) (node (lf 25841409253391) (lf 837755298235498524) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106603545) (lf 909832139229970470) (lf 48934106603545) (lf 48934106603545)) (node (lf 141303956283625) (lf 1098959680723779604) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10182981046451145187346) (lf 1008901980485607470) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 35737953558553) (lf 7084387489496965791790) (lf 35737953558553) (lf 35737953558553)) (node (lf 778327) (lf 972888576562495562) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 127550328602660) (lf 2056431) (lf 2056431))) (node (node (lf 8117414155484147122316) (lf 8043537100045640073232) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96718788228421268288241696) (lf 9298086860234290741312) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15503777959) (lf 9002641686692668473352) (lf 15503777959) (lf 15503777959)) (node (lf 3440927) (lf 127550328602672) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208417415) (lf 3539291) (lf 1044943972181082182) (lf 11208417415)) (node (lf 31339370061863) (lf 981884780365135896) (lf 31339370061863) (lf 31339370061863)) (node (lf 6510223377) (lf 76972189941772) (lf 6510223377) (lf 6510223377)) (node (lf 16846315699) (lf 9003074032256896827400) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892722831) (lf 819744752043212816) (lf 13892722831) (lf 13892722831)) (node (lf 4362477615) (lf 8043744272225569259548) (lf 4362477615) (lf 4362477615)) (node (lf 103972048137830297584173080) (lf 12818251824) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 16980599027) (lf 891794094777892884) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159239) (lf 1135009371618508858) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550665770) (lf 1116988373153251374) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1013431976714764448) (lf 127558314950736) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8658034753) (lf 1044956066809085988) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269911) (lf 819734302656217104) (lf 1269911) (lf 1269911)) (node (lf 127008023109831) (lf 1008919572671791182) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449976939) (lf 74770012209160) (lf 7449976939) (lf 7449976939)) (node (lf 3162411) (lf 115454224498736) (lf 3162411) (lf 3162411)))) (node (node (node (lf 92368171745412) (lf 3228003) (lf 972892974139195472) (lf 92368171745412)) (node (lf 89464347826477860678582280) (lf 1135020364117164056) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 133055538421906) (lf 105013293219860) (lf 133055538421906) (lf 133055538421906)) (node (lf 16712114405) (lf 76971183046668) (lf 16712114405) (lf 16712114405))) (node (node (lf 82209907429036952849072140) (lf 783715955829489692) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12550824083) (lf 7896026211044618059816) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029675210) (lf 891817741525762098) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329235005) (lf 972858889278717972) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3959660571) (lf 1008923975214694486) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 8265006136212335362102) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990887) (lf 990910671653404760) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 846767994779959334) (lf 3293443) (lf 3293443))) (node (node (lf 4362346521) (lf 7896134284241535614992) (lf 4362346521) (lf 4362346521)) (node (lf 7047159817) (lf 1008926169741606996) (lf 7047159817) (lf 7047159817)) (node (lf 8389501029) (lf 8560036922513145774088) (lf 8389501029) (lf 8389501029)) (node (lf 3506487) (lf 1099005860212703280) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 990900775847247928) (lf 1138823)) (node (lf 1315073083908046852) (lf 864776894657298456) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1941707) (lf 1004384089891045384) (lf 1941707) (lf 1941707)) (node (lf 1076488969238724782) (lf 1044909887320424456) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1206980094371930122) (lf 3424633) (lf 9003002018643323879512) (lf 1206980094371930122)) (node (lf 15906349227) (lf 9297915703657241051164) (lf 15906349227) (lf 15906349227)) (node (lf 119311441649815) (lf 6375997476) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440295481) (lf 1098955282677628940) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14161191059) (lf 819750800632234030) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258007) (lf 8265105207707556298792) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101305051) (lf 972886377539240006) (lf 15101305051) (lf 15101305051)) (node (lf 1007727) (lf 3758489636) (lf 1007727) (lf 1007727))) (node (node (lf 85835946946058649289785356) (lf 6862891436130552741904) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 532543) (lf 1008908577555513402) (lf 532543) (lf 532543)) (node (lf 7047274567) (lf 630578717843881992) (lf 7047274567) (lf 7047274567)) (node (lf 3424537) (lf 8707908131370195288106) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000375941) (lf 3293523) (lf 1098999263142838328) (lf 10000375941)) (node (lf 127005875364007) (lf 819750793317302296) (lf 127005875364007) (lf 127005875364007)) (node (lf 1071978770998051014) (lf 1004421473286946824) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986913395) (lf 1044909887320621064) (lf 7986913395) (lf 7986913395))) (node (node (lf 1286285) (lf 3506559) (lf 1286285) (lf 1286285)) (node (lf 91277957943850287122137102) (lf 8043645193033766928412) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5973401625) (lf 945860936248999974) (lf 5973401625) (lf 5973401625)) (node (lf 9445854497302812360920) (lf 81367618945044) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10537312403) (lf 864791194952532022) (lf 10537312403) (lf 10537312403)) (node (lf 66524279136281) (lf 9297996778346138517550) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827031) (lf 1098989367538212938) (lf 1827031) (lf 1827031)) (node (lf 2023647) (lf 1044943972181000228) (lf 2023647) (lf 2023647))) (node (node (lf 221207) (lf 6715398548333900709904) (lf 221207) (lf 221207)) (node (lf 140750441922748) (lf 1135012667535818816) (lf 140750441922748) (lf 140750441922748)) (node (lf 991337) (lf 666607515399782408) (lf 991337) (lf 991337)) (node (lf 3178789) (lf 1044938474622779440) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1677795335) (lf 3277149) (lf 8560262136579375169606) (lf 1677795335)) (node (lf 57728185999399) (lf 981886979388424216) (lf 57728185999399) (lf 57728185999399)) (node (lf 50033618231379) (lf 1044912086343999500) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329415253) (lf 666609716033650700) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 13892706439) (lf 89619862028304) (lf 13892706439) (lf 13892706439)) (node (lf 3288670225) (lf 9298140883638609985564) (lf 3288670225) (lf 3288670225)) (node (lf 136354476007638) (lf 111063492804656) (lf 136354476007638) (lf 136354476007638)) (node (lf 16846315739) (lf 1044916484390191124) (lf 16846315739) (lf 16846315739))) (node (node (lf 31337759301641) (lf 1135012670153392192) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001394393267) (lf 8265123225404600696878) (lf 138001394393267) (lf 138001394393267)) (node (lf 843877) (lf 134148203995216) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 765703199339659302) (lf 17249050873) (lf 17249050873))) (node (node (lf 1237135) (lf 7084387473004291375120) (lf 1237135) (lf 1237135)) (node (lf 126457663250566) (lf 8265105228598277226574) (lf 126457663250566) (lf 126457663250566)) (node (lf 7181262891) (lf 909801896485879816) (lf 7181262891) (lf 7181262891)) (node (lf 3326251) (lf 129749620490288) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1006739467) (lf 3178861) (lf 1098993765584617552) (lf 1006739467)) (node (lf 127554691580040) (lf 136347495596056) (lf 127554691580040) (lf 127554691580040)) (node (lf 64327672045651) (lf 1004418175557320724) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147479) (lf 1062926485121531916) (lf 8121147479) (lf 8121147479))) (node (node (lf 88520417976457) (lf 927831143905607708) (lf 88520417976457) (lf 88520417976457)) (node (lf 12685041813) (lf 837761895305265192) (lf 12685041813) (lf 12685041813)) (node (lf 9224371956382669815962) (lf 1044932977064927282) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 1098959680724140052) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361555) (lf 1135030262339436640) (lf 10537361555) (lf 10537361555)) (node (lf 12953559227) (lf 8265069186607118663734) (lf 12953559227) (lf 12953559227)) (node (lf 1089999768121016482) (lf 1062968266563772504) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3293449) (lf 909818389563260966) (lf 3293449) (lf 3293449))) (node (node (lf 6510092321) (lf 9298086833846011674640) (lf 6510092321) (lf 6510092321)) (node (lf 1663051) (lf 1135030259721961556) (lf 1663051) (lf 1663051)) (node (lf 1941739) (lf 846751500763267080) (lf 1941739) (lf 1941739)) (node (lf 3277113) (lf 846774591849726002) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 990889780731052082) (lf 155653)) (node (lf 15100813457) (lf 8265105194513416765456) (lf 15100813457) (lf 15100813457)) (node (lf 12175328513094792527882) (lf 9150593984532266614870) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1957999) (lf 990866690986606600) (lf 1957999) (lf 1957999))) (node (node (lf 10403029131) (lf 3441009) (lf 1044956066809086032) (lf 10403029131)) (node (lf 10994736881380117200906) (lf 1008926169741606936) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327403610133) (lf 1044916484390510612) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712130803) (lf 76971183112204) (lf 16712130803) (lf 16712130803))) (node (node (lf 87970662170760) (lf 783718705078321192) (lf 87970662170760) (lf 87970662170760)) (node (lf 16376103090) (lf 864783493069537320) (lf 16376103090) (lf 16376103090)) (node (lf 68725718605909) (lf 120952655151160) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664527037) (lf 9002983966861419020308) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14698111123) (lf 837748699420622864) (lf 14698111123) (lf 14698111123)) (node (lf 12685107357) (lf 8265105215404137693238) (lf 12685107357) (lf 12685107357)) (node (lf 7852630117) (lf 1062970465587028060) (lf 7852630117) (lf 7852630117)) (node (lf 3326221) (lf 1062940778772955174) (lf 3326221) (lf 3326221)))) (node (node (node (lf 729663413244969092) (lf 3244363) (lf 118753162035256) (lf 729663413244969092)) (node (lf 1368103) (lf 1116978477548142616) (lf 1368103) (lf 1368103)) (node (lf 1941645) (lf 860285394489851912) (lf 1941645) (lf 1941645)) (node (lf 7315726385) (lf 891787498379329544) (lf 7315726385) (lf 7315726385))) (node (node (lf 9731940491) (lf 3219847) (lf 9731940491) (lf 9731940491)) (node (lf 15839084684) (lf 8043564128240474112028) (lf 15839084684) (lf 15839084684)) (node (lf 9076798002144061571222) (lf 129749620613156) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445950943320) (lf 8707908114877520871436) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 15944596496403) (lf 864786796906020910) (lf 15944596496403) (lf 15944596496403)) (node (lf 135801968418983) (lf 9298275998224501112872) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980386013) (lf 1044957722384859206) (lf 16980386013) (lf 16980386013)) (node (lf 115457138689183988937637950) (lf 127550328537124) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506572230805) (lf 8264843985735028801552) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564859) (lf 9150566947541339553850) (lf 1564859) (lf 1564859)) (node (lf 16577798375) (lf 7453115184498247565320) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 1098976173398310960) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4765048839) (lf 3408215) (lf 1062952873400860732) (lf 4765048839)) (node (lf 8486322021408760414342) (lf 981880382318559256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6510223439) (lf 1062924286098661384) (lf 6510223439) (lf 6510223439)) (node (lf 16577896691) (lf 8117540244724680163336) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301739535) (lf 119857706909763) (lf 5301739535) (lf 5301739535)) (node (lf 1071961176664260750) (lf 8043708243428550230044) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8120901717) (lf 891817740988891178) (lf 8120901717) (lf 8120901717)) (node (lf 1153058410180968664) (lf 972858889278455828) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 1677910023) (lf 1135007172595253302) (lf 1677910023) (lf 1677910023)) (node (lf 11511308769138242404392) (lf 8265006131814288850990) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 106389051217826615441096736) (lf 118753631862864) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2105473) (lf 127550328799268) (lf 2105473) (lf 2105473))) (node (node (lf 778255) (lf 7895990169053459496976) (lf 778255) (lf 778255)) (node (lf 680003) (lf 9150566950839874437184) (lf 680003) (lf 680003)) (node (lf 136355080093924) (lf 7748299118475156291592) (lf 136355080093924) (lf 136355080093924)) (node (lf 3326245) (lf 1062958370958917680) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2751668233) (lf 3408225) (lf 9003056051943247773766) (lf 2751668233)) (node (lf 31338833158153) (lf 1116998268757737496) (lf 31338833158153) (lf 31338833158153)) (node (lf 102158438020456222074355730) (lf 81370236092436) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724936101522781798484) (lf 76971182948364) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 18143082815497) (lf 92361661374488) (lf 18143082815497) (lf 18143082815497)) (node (lf 11289668611578869858322) (lf 7600842277067709333544) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 51133398278219) (lf 118760074313776) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 846758099175309332) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84626873552489231146975240) (lf 1117005968225271886) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9224227824150620029098) (lf 9298276001523035996206) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942187) (lf 990907373118521426) (lf 942187) (lf 942187)) (node (lf 17248821441) (lf 91264834207782) (lf 17248821441) (lf 17248821441))) (node (node (lf 8191210140627507527822) (lf 864770298930003984) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5436399625) (lf 9298140911126400680014) (lf 5436399625) (lf 5436399625)) (node (lf 16040943787) (lf 1044909887320260616) (lf 16040943787) (lf 16040943787)) (node (lf 3195187) (lf 1098993765584617520) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 155655) (lf 3375425) (lf 9003056040948131495986) (lf 155655)) (node (lf 303139) (lf 9150566924451595370512) (lf 303139) (lf 303139)) (node (lf 15772278987) (lf 9298276025712291807322) (lf 15772278987) (lf 15772278987)) (node (lf 909359) (lf 9002812823478508863496) (lf 909359) (lf 909359))) (node (node (lf 13624369291) (lf 3539313) (lf 1099005860212703312) (lf 13624369291)) (node (lf 15772016811) (lf 1135030259721961496) (lf 15772016811) (lf 15772016811)) (node (lf 65426780905495) (lf 1098959680724262932) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880279) (lf 891789697402585100) (lf 16577880279) (lf 16577880279))) (node (node (lf 1812111379) (lf 864783498371137576) (lf 1812111379) (lf 1812111379)) (node (lf 16376103060) (lf 9150449844055423057960) (lf 16376103060) (lf 16376103060)) (node (lf 53332555767837) (lf 105015977574460) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513899808129212) (lf 91262686642212) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8043618171440365453450) (lf 963849490866044944) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980123837) (lf 7600923351756606799930) (lf 16980123837) (lf 16980123837)) (node (lf 16443580645) (lf 1062977070374420584) (lf 16443580645) (lf 16443580645)) (node (lf 3522833) (lf 93463857463338) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483101701) (lf 3359055) (lf 134148203872312) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 837761893560287256) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535523139655) (lf 909801897895477256) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380159482921549904) (lf 9002902895471056437256) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 9731940485) (lf 3441021) (lf 9731940485) (lf 9731940485)) (node (lf 1433647) (lf 6863008536317934354460) (lf 1433647) (lf 1433647)) (node (lf 53332287348821) (lf 860285396503117862) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775554793) (lf 945837291111481364) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 46731190542357) (lf 981880387217866798) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974220062870) (lf 8264961095818015064110) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1826911) (lf 111063492853834) (lf 1826911) (lf 1826911)) (node (lf 2105567) (lf 5369167908) (lf 2105567) (lf 2105567))) (node (node (lf 6936696433977169445004) (lf 6862945479326081286160) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738222010417) (lf 8043708263219759530048) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040911015) (lf 8117197971152999383048) (lf 16040911015) (lf 16040911015)) (node (lf 3522845) (lf 115454224302128) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355786375) (lf 3359067) (lf 945864778902536262) (lf 13355786375)) (node (lf 31338833174565) (lf 864791188308672536) (lf 31338833174565) (lf 31338833174565)) (node (lf 53331750412305) (lf 105012756086796) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880275) (lf 9003001974662858768392) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956875) (lf 756694357259911184) (lf 9731956875) (lf 9731956875)) (node (lf 26941189333009) (lf 1008892084881096732) (lf 26941189333009) (lf 26941189333009)) (node (lf 6510288921) (lf 1044940128319766570) (lf 6510288921) (lf 6510288921)) (node (lf 8389615707) (lf 1098959680723877908) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838921751) (lf 963872585778118714) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487979) (lf 963865983540953134) (lf 33539064487979) (lf 33539064487979)) (node (lf 141302345474265) (lf 122610311200848) (lf 141302345474265) (lf 141302345474265)) (node (lf 8658067521) (lf 1098993765584617508) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319055) (lf 9297942718657935556624) (lf 1319055) (lf 1319055)) (node (lf 5839118407) (lf 9298276011418640646208) (lf 5839118407) (lf 5839118407)) (node (lf 136355080093864) (lf 8707529810309797806088) (lf 136355080093864) (lf 136355080093864)) (node (lf 3260711) (lf 990902974870536240) (lf 3260711) (lf 3260711)))) (node (node (node (lf 756683911430455428) (lf 3514795) (lf 1098989367538090058) (lf 756683911430455428)) (node (lf 57728186064937) (lf 981897974504865816) (lf 57728186064937) (lf 57728186064937)) (node (lf 133055538446547) (lf 891794096455729172) (lf 133055538446547) (lf 133055538446547)) (node (lf 16980549875) (lf 747674509326467084) (lf 16980549875) (lf 16980549875))) (node (node (lf 44533509398537) (lf 5637431320) (lf 44533509398537) (lf 44533509398537)) (node (lf 12550856883) (lf 9297942731852075089960) (lf 12550856883) (lf 12550856883)) (node (lf 138003542139091) (lf 129749620613168) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926889558125) (lf 9002902902068126203924) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1269787) (lf 123151745450019) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 7600923349557583544374) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 1062964968028889170) (lf 1990885) (lf 1990885)) (node (lf 3227907) (lf 91264834273318) (lf 3227907) (lf 3227907))) (node (node (lf 4362346525) (lf 9150449830861283524624) (lf 4362346525) (lf 4362346525)) (node (lf 7047159889) (lf 981902372551442516) (lf 7047159889) (lf 7047159889)) (node (lf 9224444023324234301610) (lf 747672308692598792) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326259) (lf 1062970465587003440) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 990895278289027128) (lf 1138821)) (node (lf 1368227) (lf 9298275985030361579536) (lf 1368227) (lf 1368227)) (node (lf 129207314800843) (lf 120959097626716) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 74772159856648) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944059559947) (lf 3342709) (lf 9003002015344788996178) (lf 15944059559947)) (node (lf 102816082649227) (lf 756690504942682140) (lf 102816082649227) (lf 102816082649227)) (node (lf 119311441748167) (lf 12818251812) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 990868890010124300) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 1116985074618007587) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508519) (lf 1008898681950863400) (lf 65424767508519) (lf 65424767508519)) (node (lf 12839366271999406669852) (lf 108864469598278) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1056879) (lf 1044926379994693668) (lf 1056879) (lf 1056879))) (node (node (lf 51129237020685) (lf 1134986279256260624) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548445) (lf 927843783457488954) (lf 1548445) (lf 1548445)) (node (lf 2007269) (lf 5460866824533992112136) (lf 2007269) (lf 2007269)) (node (lf 3326229) (lf 990885382684540970) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9463472261) (lf 3162451) (lf 1062968266563715128) (lf 9463472261)) (node (lf 100616656707719) (lf 1008898681950502936) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405532717255) (lf 945830694914506760) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380159482652917808) (lf 945830694042075144) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 10537246853) (lf 3383707) (lf 10537246853) (lf 10537246853)) (node (lf 61026049810471) (lf 8264979100320919928860) (lf 61026049810471) (lf 61026049810471)) (node (lf 66526963769431) (lf 91264834330662) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956283609) (lf 9002758786880050085908) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10182981044251920580612) (lf 1116988376039227438) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524816023607) (lf 837765193840148526) (lf 66524816023607) (lf 66524816023607)) (node (lf 778319) (lf 1044946171204460618) (lf 778319) (lf 778319)) (node (lf 2056415) (lf 103359462211620) (lf 2056415) (lf 2056415))) (node (node (lf 8117414157133615890572) (lf 8264898028930557345808) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 96718788228421268288176160) (lf 981890277923520576) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 9076870068535266164902) (lf 666607514057605128) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473695) (lf 129749620293680) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355901063) (lf 3178845) (lf 1062958370958999622) (lf 13355901063)) (node (lf 26940786663433) (lf 1008906378532012056) (lf 26940786663433) (lf 26940786663433)) (node (lf 663569) (lf 972882532268441612) (lf 663569) (lf 663569)) (node (lf 16309182643) (lf 666609713080860684) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222795) (lf 837759150552727568) (lf 11745222795) (lf 11745222795)) (node (lf 3288719377) (lf 8265105201110486532124) (lf 3288719377) (lf 3288719377)) (node (lf 136904298930391) (lf 105015977410608) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980599019) (lf 909808493555810324) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642887) (lf 963875884313002048) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 1135002771931168814) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9445746397716005191840) (lf 129755190755408) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1056865) (lf 1062970465587003428) (lf 1056865) (lf 1056865))) (node (node (lf 1269903) (lf 8264961079325340647440) (lf 1269903) (lf 1269903)) (node (lf 118211393151111) (lf 1117005965339295822) (lf 118211393151111) (lf 118211393151111)) (node (lf 8255283307) (lf 801715503818375176) (lf 8255283307) (lf 8255283307)) (node (lf 3195179) (lf 118753162035248) (lf 3195179) (lf 3195179)))) (node (node (node (lf 92368641532038) (lf 3260771) (lf 990907372917112912) (lf 92368641532038)) (node (lf 128104447402121) (lf 117653516222488) (lf 128104447402121) (lf 128104447402121)) (node (lf 51133264076883) (lf 81370236452884) (lf 51133264076883) (lf 51133264076883)) (node (lf 16980549861) (lf 972854491231944716) (lf 16980549861) (lf 16980549861))) (node (node (lf 82209907429036952849072136) (lf 819744752848519196) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16308986035) (lf 8264961092519480180776) (lf 16308986035) (lf 16308986035)) (node (lf 8191345281055680184474) (lf 105015306485810) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68726792364093) (lf 990873288056635412) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107144219) (lf 1135024764781297750) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311901) (lf 9150449851752004452406) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892515) (lf 1044953867785855064) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 8117414160427787976742) (lf 3318163) (lf 3318163))) (node (node (lf 6509830169) (lf 8043708236831480463376) (lf 6509830169) (lf 6509830169)) (node (lf 1477229061658427400) (lf 1117012562409111636) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 1639378441399517284) (lf 765686706665242632) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3522871) (lf 1099008059235991600) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 1044943972181000248) (lf 1204359)) (node (lf 1315106069458231330) (lf 927827290380009496) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1663117) (lf 74773166325768) (lf 1663117) (lf 1663117)) (node (lf 7449976937) (lf 1062924286098341896) (lf 7449976937) (lf 7449976937))) (node (node (lf 1206980094170578948) (lf 3449251) (lf 8707908156658962727000) (lf 1206980094170578948)) (node (lf 15906201741) (lf 6715398554930970476572) (lf 15906201741) (lf 15906201741)) (node (lf 135804116164807) (lf 118760074313764) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077785) (lf 8117513225325939146764) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12013723795) (lf 837765192095219747) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 8265123222106065813544) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103322218715) (lf 1004421477447696454) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007711) (lf 103358119936036) (lf 1007711) (lf 1007711))) (node (node (lf 85837127537679366701088780) (lf 7084252365015470014480) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516155) (lf 1135009369000935482) (lf 516155) (lf 516155)) (node (lf 7047274535) (lf 6567671468958578475016) (lf 7047274535) (lf 7047274535)) (node (lf 3473689) (lf 9003056036550084984874) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1155205) (lf 3342675) (lf 1062977062656868408) (lf 1155205)) (node (lf 127005338427527) (lf 837765192095219736) (lf 127005338427527) (lf 127005338427527)) (node (lf 999912930287337614) (lf 990866691188293640) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679251) (lf 1062924286098538504) (lf 7852679251) (lf 7852679251))) (node (node (lf 1171471) (lf 3539327) (lf 1171471) (lf 1171471)) (node (lf 96218744414351) (lf 8265006121918684200988) (lf 96218744414351) (lf 96218744414351)) (node (lf 66526426882073) (lf 990896932522786854) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153058410315284712) (lf 846758097833033748) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537312389) (lf 927841589735833654) (lf 10537312389) (lf 10537312389)) (node (lf 35737953443865) (lf 7600923345159537033262) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827023) (lf 115461539381328) (lf 1827023) (lf 1827023)) (node (lf 2023615) (lf 111056043720740) (lf 2023615) (lf 2023615))) (node (node (lf 221199) (lf 6862972500923845558288) (lf 221199) (lf 221199)) (node (lf 1153027620231151776) (lf 8043744292016778559552) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8121032745) (lf 6936642379230459625480) (lf 8121032745) (lf 8121032745)) (node (lf 3195173) (lf 1062952873400696880) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1140924421) (lf 3293533) (lf 8560280150977884684358) (lf 1140924421)) (node (lf 57727112241161) (lf 927847081589604376) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438020456222141603906) (lf 1044957718492545036) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867093) (lf 7748299120674179547148) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892968591) (lf 963859940119330832) (lf 13892968591) (lf 13892968591)) (node (lf 4362477585) (lf 9298167905236374257692) (lf 4362477585) (lf 4362477585)) (node (lf 16644776150) (lf 5369225264) (lf 16644776150) (lf 16644776150)) (node (lf 16846315707) (lf 1062930883168108564) (lf 16846315707) (lf 16846315707))) (node (node (lf 31337759285257) (lf 113260637093966) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001394393259) (lf 9150566940944269787182) (lf 138001394393259) (lf 138001394393259)) (node (lf 876645) (lf 134155384815696) (lf 876645) (lf 876645)) (node (lf 17249050849) (lf 6936741474914936373286) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564823) (lf 837748701165731856) (lf 1564823) (lf 1564823)) (node (lf 126458200121478) (lf 9150548944137946316878) (lf 126458200121478) (lf 126458200121478)) (node (lf 16040960235) (lf 74772159692808) (lf 16040960235) (lf 16040960235)) (node (lf 3359023) (lf 134148203872304) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2885787659) (lf 3244397) (lf 990910671452045392) (lf 2885787659)) (node (lf 127554691580040) (lf 138546787287064) (lf 127554691580040) (lf 127554691580040)) (node (lf 51132995624981) (lf 972882532805312532) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 1098955282677366796) (lf 8121147447) (lf 8121147447))) (node (node (lf 720655664502898824) (lf 89620667334684) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16443220147) (lf 8264979106917989695528) (lf 16443220147) (lf 16443220147)) (node (lf 1810525) (lf 6375997496) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 7969939277134040809492) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537361547) (lf 702640708586242064) (lf 10537361547) (lf 10537361547)) (node (lf 106115557187741) (lf 9150512902146787754038) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876069) (lf 1098997069152944216) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 945847186716491814) (lf 3178765) (lf 3178765))) (node (node (lf 10805813393) (lf 981863889644453904) (lf 10805813393) (lf 10805813393)) (node (lf 58829979639883) (lf 1135043453861691476) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980484325) (lf 891787497708060680) (lf 16980484325) (lf 16980484325)) (node (lf 3359035) (lf 9002902918560800620594) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286725) (lf 3522875) (lf 1044932977064804402) (lf 286725)) (node (lf 15101075617) (lf 9150548910053085855760) (lf 15101075617) (lf 15101075617)) (node (lf 12175328519691862294538) (lf 9298167937122211463254) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 909419) (lf 1044909887320358920) (lf 909419) (lf 909419))) (node (node (lf 11476770955) (lf 3457393) (lf 1062970465587003472) (lf 11476770955)) (node (lf 90068884532267569981440010) (lf 1117012562409111576) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 64327672045589) (lf 1044957719029415956) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130791) (lf 972854491232010252) (lf 16712130791) (lf 16712130791))) (node (node (lf 87970662154376) (lf 819747502097350696) (lf 87970662154376) (lf 87970662154376)) (node (lf 134153036513428) (lf 7896071247040891846696) (lf 134153036513428) (lf 134153036513428)) (node (lf 51133398294557) (lf 127550328922168) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104664395965) (lf 8707908119275567382548) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550627467) (lf 864770297587499024) (lf 12550627467) (lf 12550627467)) (node (lf 16980091067) (lf 8265123229802647207990) (lf 16980091067) (lf 16980091067)) (node (lf 7315693605) (lf 1098999263142862940) (lf 7315693605) (lf 7315693605)) (node (lf 3375377) (lf 8560262118987189125158) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1089541) (lf 3260747) (lf 120952453726264) (lf 1089541)) (node (lf 30239724216359) (lf 1134992876326060056) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906611341) (lf 891817738707189768) (lf 15906611341) (lf 15906611341)) (node (lf 8657936433) (lf 7969885227341442498568) (lf 8657936433) (lf 8657936433))) (node (node (lf 10537246859) (lf 3375485) (lf 10537246859) (lf 10537246859)) (node (lf 129754989936780) (lf 8264925057125391384604) (lf 129754989936780) (lf 129754989936780)) (node (lf 9076798002144061472918) (lf 134148203995172) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445950943288) (lf 81367618846740) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 46730922074131) (lf 864786790463569966) (lf 46730922074131) (lf 46730922074131)) (node (lf 855784546461073558) (lf 7084369475098456277038) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101304989) (lf 1062958376529264710) (lf 15101304989) (lf 15101304989)) (node (lf 2105595) (lf 129749620228132) (lf 2105595) (lf 2105595))) (node (node (lf 121506840682645) (lf 9297861653864642740240) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564855) (lf 9298167921729048674362) (lf 1564855) (lf 1564855)) (node (lf 15638257863) (lf 630578719991365640) (lf 15638257863) (lf 15638257863)) (node (lf 3440925) (lf 108856349229104) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9597689991) (lf 3424599) (lf 8117540273311982485564) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 1008901980485435416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 663631) (lf 1098953083654496264) (lf 663631) (lf 663631)) (node (lf 16846332147) (lf 8560262102494514708488) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301723147) (lf 79167186206736) (lf 5301723147) (lf 5301723147)) (node (lf 1071961176664227982) (lf 8265069172313467502620) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5973385241) (lf 105014769614890) (lf 5973385241) (lf 5973385241)) (node (lf 2056315) (lf 990873288056373268) (lf 2056315) (lf 2056315))) (node (node (lf 3691192343) (lf 864793393975787578) (lf 3691192343) (lf 3691192343)) (node (lf 11511308765289750265880) (lf 9150449847353957941294) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 106390194929471084095537184) (lf 122610042732624) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067577) (lf 129749620490276) (lf 8658067577) (lf 8658067577))) (node (node (lf 86441664369572614215221262) (lf 8043564121643404345360) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1876101) (lf 9298140903429819285568) (lf 1876101) (lf 1876101)) (node (lf 1117020816129425576) (lf 7969660047360073564168) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3162407) (lf 1098987168514752560) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79790579942186610048679940) (lf 3440993) (lf 990902974870585418) (lf 79790579942186610048679940)) (node (lf 57728185999397) (lf 1135012667535654936) (lf 57728185999397) (lf 57728185999397)) (node (lf 133605361377491) (lf 860278798225293332) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936103172250566740) (lf 972854491231846412) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 26939175837705) (lf 92363473354776) (lf 26939175837705) (lf 26939175837705)) (node (lf 11289920815357227327522) (lf 783718699776720936) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 104576584825608357357961242) (lf 118753631862832) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 7969840197942238478356) (lf 2072701) (lf 2072701))) (node (node (lf 84628054144109948558278664) (lf 1135020366734786638) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 9224227824150620029082) (lf 7084387493895012302902) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106994141370981130044981282) (lf 1044950569250971730) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157563659344150720) (lf 990883183661023270) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 1318945) (lf 7896071233846752313360) (lf 1318945) (lf 1318945)) (node (lf 7047159879) (lf 9150593980134220103758) (lf 7047159879) (lf 7047159879)) (node (lf 16846250187) (lf 1062924286098178056) (lf 16846250187) (lf 16846250187)) (node (lf 3227955) (lf 1044953867785797680) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 155659) (lf 3408193) (lf 9003074055346641010738) (lf 155659)) (node (lf 319523) (lf 9298140877041540218896) (lf 319523) (lf 319523)) (node (lf 13893197963) (lf 105015306608690) (lf 13893197963) (lf 13893197963)) (node (lf 7449731119) (lf 846751500763332616) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624500363) (lf 3178869) (lf 1099008059235991632) (lf 13624500363)) (node (lf 12550758539) (lf 6420223628153316507676) (lf 12550758539) (lf 12550758539)) (node (lf 103367511432038939215151126) (lf 1099000914557960212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880247) (lf 909804095912099852) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422724115) (lf 864783491928686632) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 9298023796645367906344) (lf 1499191) (lf 1499191)) (node (lf 68725987057693) (lf 972882535489667132) (lf 68725987057693) (lf 68725987057693)) (node (lf 9335178535360133824700) (lf 91263223513124) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1286173) (lf 981863889643962384) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 864793388674187322) (lf 12953559197) (lf 12953559197)) (node (lf 1908965) (lf 1099005860212703327) (lf 1908965) (lf 1908965)) (node (lf 3178773) (lf 990885382684278826) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3457359) (lf 990907372917112888) (lf 1409392645)) (node (lf 100617059377319) (lf 864783491727163416) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929465414) (lf 105012487913480) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577380159482921549872) (lf 7969903241739952013320) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 10537279629) (lf 3506557) (lf 10537279629) (lf 10537279629)) (node (lf 26941189349415) (lf 819740899725983772) (lf 26941189349415) (lf 26941189349415)) (node (lf 5973401685) (lf 105014500982822) (lf 5973401685) (lf 5973401685)) (node (lf 136905775554777) (lf 972858889278357524) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 46730922074117) (lf 1008901980485435427) (lf 46730922074117) (lf 46730922074117)) (node (lf 9076653868811560468630) (lf 9150404811357684154414) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 111057050402890) (lf 794719) (lf 794719)) (node (lf 2105535) (lf 118753161838628) (lf 2105535) (lf 2105535))) (node (node (lf 8117288054694580748428) (lf 7084306408210998558736) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96716463925156082222497824) (lf 8265069192104676802624) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16577781959) (lf 8559919828922833928200) (lf 16577781959) (lf 16577781959)) (node (lf 3359007) (lf 118753161838640) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3391835) (lf 972886377069412422) (lf 11208351879)) (node (lf 22542605918217) (lf 927841584031383576) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465169) (lf 891817738975625228) (lf 5436465169) (lf 5436465169)) (node (lf 16577880243) (lf 8707908112678497615880) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956871) (lf 756683906732064784) (lf 9731956871) (lf 9731956871)) (node (lf 3288719401) (lf 1116978477548601372) (lf 3288719401) (lf 3288719401)) (node (lf 66526963769369) (lf 1044928579018416170) (lf 66526963769369) (lf 66526963769369)) (node (lf 8389615675) (lf 9002812830075578630164) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 981886984287633466) (lf 12282159251) (lf 12282159251)) (node (lf 32439015923739) (lf 981880382318870574) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890961569) (lf 127556167467088) (lf 123709890961569) (lf 123709890961569)) (node (lf 1056889) (lf 1044953867785797668) (lf 1056889) (lf 1056889))) (node (node (lf 1564833) (lf 7084369458605781860368) (lf 1564833) (lf 1564833)) (node (lf 6912925767) (lf 963883575726997582) (lf 6912925767) (lf 6912925767)) (node (lf 136355080077480) (lf 9002677715489687502856) (lf 136355080077480) (lf 136355080077480)) (node (lf 3326247) (lf 1044946171204288560) (lf 3326247) (lf 3326247)))) (node (node (node (lf 79174032212100) (lf 3539297) (lf 8560262138778398425162) (lf 79174032212100)) (node (lf 57727649128457) (lf 1008919572671741976) (lf 57727649128457) (lf 57727649128457)) (node (lf 119861130453138) (lf 1004411578487455764) (lf 119861130453138) (lf 119861130453138)) (node (lf 139104933028069) (lf 765688907835981836) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 82209907356971112272592904) (lf 5637693464) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12282388627) (lf 7084369471799921393704) (lf 12282388627) (lf 12282388627)) (node (lf 138003542139083) (lf 134153237332016) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 9002920916466635718676) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1946378259) (lf 123156241842260) (lf 1946378259) (lf 1946378259)) (node (lf 35738222026781) (lf 864791189650931766) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876131) (lf 1098993765584724050) (lf 1876131) (lf 1876131)) (node (lf 3260675) (lf 972868784883171366) (lf 3260675) (lf 3260675))) (node (node (lf 6509830173) (lf 9298023783451228373008) (lf 6509830173) (lf 6509830173)) (node (lf 5973352457) (lf 1008923970718318676) (lf 5973352457) (lf 5973352457)) (node (lf 1941613) (lf 747672310303211528) (lf 1941613) (lf 1941613)) (node (lf 3359031) (lf 1098999263142838320) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 108857020432440) (lf 1204357)) (node (lf 1400995) (lf 756690501989793816) (lf 1400995) (lf 1400995)) (node (lf 1053962173398212746) (lf 630578720997998600) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040911023) (lf 972852292208754696) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887580933094851559428) (lf 3252619) (lf 8707908153360427843666) (lf 9887580933094851559428)) (node (lf 8633913991695749628042) (lf 8264898035527627112476) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 135804250415315) (lf 108864469516324) (lf 135804250415315) (lf 135804250415315)) (node (lf 2039929) (lf 1044912086343876620) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 1116985074618228776) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 1116985074618368040) (lf 30239992635415) (lf 30239992635415)) (node (lf 12839492374438441861148) (lf 108858027147334) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1056863) (lf 93461709930532) (lf 1056863) (lf 1056863))) (node (node (lf 51131384569877) (lf 6198808649475800924176) (lf 51131384569877) (lf 51131384569877)) (node (lf 2072765) (lf 7896134307331279798330) (lf 2072765) (lf 2072765)) (node (lf 1892455) (lf 630578717038575624) (lf 1892455) (lf 1892455)) (node (lf 3375385) (lf 1098971775352045610) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000343173) (lf 3227987) (lf 1098997064119550008) (lf 10000343173)) (node (lf 127005875314855) (lf 1116985074618007576) (lf 127005875314855) (lf 127005875314855)) (node (lf 113813078204559) (lf 972852292208812040) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380158383141290032) (lf 972852292208951304) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 10537246853) (lf 3408255) (lf 10537246853) (lf 10537246853)) (node (lf 91277957943850287122169894) (lf 7600923335263932383260) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53332287348761) (lf 105014501179430) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905641238745) (lf 8560054943508725055508) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10182981046450943836164) (lf 1135002774548742190) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 31339772715033) (lf 8264979110216524578862) (lf 31339772715033) (lf 31339772715033)) (node (lf 1843423) (lf 1044957722653294666) (lf 1843423) (lf 1843423)) (node (lf 2056383) (lf 108857020432420) (lf 2056383) (lf 2056383))) (node (node (lf 270351) (lf 9150341744470226436112) (lf 270351) (lf 270351)) (node (lf 96718788228421268019740704) (lf 1008911876090396736) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1908841) (lf 6272559592575707807752) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 103359462211632) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3195229) (lf 1098987168514834502) (lf 13356032135)) (node (lf 57727649128487) (lf 1116992771199516696) (lf 57727649128487) (lf 57727649128487)) (node (lf 6510223377) (lf 972854491702034444) (lf 6510223377) (lf 6510223377)) (node (lf 9224480056519836713138) (lf 666609714423037964) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706443) (lf 864780748316999696) (lf 13892706443) (lf 13892706443)) (node (lf 35737416572945) (lf 8265123215508996046876) (lf 35737416572945) (lf 35737416572945)) (node (lf 136354476007638) (lf 103360468844592) (lf 136354476007638) (lf 136354476007638)) (node (lf 16980599003) (lf 81369229623316) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429905047) (lf 981890282822516800) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 8043744282121173909550) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1153045214564941984) (lf 129749620613200) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056833) (lf 1098999263142838308) (lf 1056833) (lf 1056833))) (node (node (lf 1564827) (lf 9150404794865009737744) (lf 1564827) (lf 1564827)) (node (lf 126458200178887) (lf 1135020364117213262) (lf 126458200178887) (lf 126458200178887)) (node (lf 7315742795) (lf 74770549080072) (lf 7315742795) (lf 7315742795)) (node (lf 3244331) (lf 120952453726256) (lf 3244331) (lf 3244331)))) (node (node (node (lf 92368641532036) (lf 3309923) (lf 1044950569250865232) (lf 92368641532036)) (node (lf 11342758024) (lf 119852807913496) (lf 11342758024) (lf 11342758024)) (node (lf 64327403610195) (lf 122605479264276) (lf 64327403610195) (lf 64327403610195)) (node (lf 1135043461982863588) (lf 990868890009862156) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 82209907429036952849055752) (lf 837759151358033948) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 133602945163411) (lf 9150404808059149271080) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029675162) (lf 972882534818578482) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419804) (lf 1044916484390387732) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3959644171) (lf 1008926174237950042) (lf 3959644171) (lf 3959644171)) (node (lf 1423205656265465884) (lf 9298023804341949300790) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1990891) (lf 1044957723592818776) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 8707709970787567370278) (lf 3350935) (lf 3350935))) (node (node (lf 4362346513) (lf 8265069165716397735952) (lf 4362346513) (lf 4362346513)) (node (lf 1477237858288320520) (lf 1135026961187029076) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 16980484331) (lf 801715503818473480) (lf 16980484331) (lf 16980484331)) (node (lf 3178809) (lf 97861904039986) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335431) (lf 3424585) (lf 111056043720760) (lf 1335431)) (node (lf 10773348921001831055364) (lf 85767544340504) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15906611403) (lf 860278797419986952) (lf 15906611403) (lf 15906611403)) (node (lf 7449976881) (lf 1098953083654176776) (lf 7449976881) (lf 7449976881))) (node (node (lf 1206980094371930116) (lf 3506553) (lf 8707908158857985982556) (lf 1206980094371930116)) (node (lf 15906349197) (lf 6862972507520915324956) (lf 15906349197) (lf 15906349197)) (node (lf 118211661586583) (lf 118753631862820) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528306077753) (lf 9002956940865608237068) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013756563) (lf 837765199141748782) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 9150566937645734903848) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709890977949) (lf 990900776048754758) (lf 123709890977949) (lf 123709890977949)) (node (lf 974959) (lf 5369102372) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280084) (lf 7600761199080276983824) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516151) (lf 8043744288718243676218) (lf 516151) (lf 516151)) (node (lf 7986798663) (lf 630578718380752904) (lf 7986798663) (lf 7986798663)) (node (lf 3490073) (lf 97860293378096) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1220741) (lf 3424597) (lf 909830484191166524) (lf 1220741)) (node (lf 6715398561535624495238) (lf 864786790262095896) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1071978770998050958) (lf 1044940126038065160) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679219) (lf 1098953083654373384) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973579) (lf 92369916026920) (lf 1140973579) (lf 1140973579)) (node (lf 131403384971431) (lf 9150449837458353291292) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510288981) (lf 1044940128051331110) (lf 6510288981) (lf 6510288981)) (node (lf 1153058410315284696) (lf 891794094777827348) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85771907383428) (lf 100066497560630) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524816023593) (lf 864786791604420654) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843297) (lf 115455096930384) (lf 1843297) (lf 1843297)) (node (lf 1958111) (lf 115454224498724) (lf 1958111) (lf 1958111))) (node (node (lf 778267) (lf 7084333429808762830864) (lf 778267) (lf 778267)) (node (lf 140750441922720) (lf 8265105220901695832128) (lf 140750441922720) (lf 140750441922720)) (node (lf 860201) (lf 7305577260705321746440) (lf 860201) (lf 860201)) (node (lf 3227941) (lf 108857020432432) (lf 3227941) (lf 3227941)))) (node (node (node (lf 22541666230281) (lf 3342685) (lf 8707854103567829532742) (lf 22541666230281)) (node (lf 31339370061861) (lf 105558753935384) (lf 31339370061861) (lf 31339370061861)) (node (lf 102157552558725185994768402) (lf 1062954524816015372) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724936103172250681444) (lf 7969660049559096819724) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1187857) (lf 981874338628845584) (lf 1187857) (lf 1187857)) (node (lf 11215908654132681310224) (lf 6715398561528040243240) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 136354476007638) (lf 12818448432) (lf 136354476007638) (lf 136354476007638)) (node (lf 16846250203) (lf 1098959680723943444) (lf 16846250203) (lf 16846250203))) (node (node (lf 48929945329673) (lf 963883580894396494) (lf 48929945329673) (lf 48929945329673)) (node (lf 102816351084699) (lf 9298140893534214635566) (lf 102816351084699) (lf 102816351084699)) (node (lf 942181) (lf 972892981051457618) (lf 942181) (lf 942181)) (node (lf 17249050817) (lf 801731996492890150) (lf 17249050817) (lf 17249050817))) (node (node (lf 1826967) (lf 8264979093723850162192) (lf 1826967) (lf 1826967)) (node (lf 1035945575865442438) (lf 9298122896727891165262) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16846266603) (lf 945830694041714696) (lf 16846266603) (lf 16846266603)) (node (lf 3457327) (lf 990907372917112880) (lf 3457327) (lf 3457327)))) (node (node (node (lf 5033271307) (lf 3260781) (lf 1044953867785797712) (lf 5033271307)) (node (lf 15570641032) (lf 981902372551442456) (lf 15570641032) (lf 15570641032)) (node (lf 64327135158293) (lf 972858889748545556) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986896951) (lf 801717704855011340) (lf 7986896951) (lf 7986896951))) (node (node (lf 720655664502898824) (lf 963859940924637212) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16443138197) (lf 9150422822457658785832) (lf 16443138197) (lf 16443138197)) (node (lf 53332555817045) (lf 118760074313784) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067245789) (lf 8117513229723985657876) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550643867) (lf 756683904919994384) (lf 12550643867) (lf 12550643867)) (node (lf 1548475) (lf 1008906378532257846) (lf 1548475) (lf 1548475)) (node (lf 7315726437) (lf 1098997064119607384) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 972868784883367974) (lf 3244301) (lf 3244301))) (node (node (lf 12953329821) (lf 1008885487811330064) (lf 12953329821) (lf 12953329821)) (node (lf 50033081278475) (lf 8265123247394833252438) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980484325) (lf 74772159791112) (lf 16980484325) (lf 16980484325)) (node (lf 3391803) (lf 909824986633027634) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p28786 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1de29c8076877f081c1df516b842e45aa8aec3a522b944be0fc912ea2131d648845191840644d28c7c58721ed1de61ce8778a31b163c1e442c387520b0a164c3a90591110e29e844289e714e4279443d8a7a10f221dc53d0875110629e844086530e9c194432d874e0cb2197c3a7065d0dae1d2836a86cb0e941b24363874a0d8a122c2150489090610a8240848f0854123423f842a08fa254c53b0951129e29d84a6894b14ec2524327874e0c9a195c3a706550be610c82f8852f085c14b44a18a761282251c53b09450eee1d183ba87730e8c1dc45558a6e155227dc53909f513de29c84f689eb14e427a44f98a7213e22a9c5370aa5154629b85508aaf14dc2ab439383fe0e4a876c53b21d943ee1d390faa317223c331518982d2461e433879b913a1e6a3d8c7b1038d1f4644e87d0909321b442447f1913a1fc28c2c793112516c62d885a90d790f7e02b85b307bd460e06c80d50049460629787590a8d45fe3ac84c30a1a04b4577911f22fb07b41b7917b82e6067a8bcc189019a07928bbc1ef10de067c3d6c8190f5945b60fd916ca2eb05e4368845b09cd45ce36c83648a9714bc2a5517180720f22258c4c9098212c4540516f90ce226e44e889a95df14bc0f7850d0a8d29365268aef145e0cd45154aef86820cec5774a4d86860ce419f8a4c9b4336848b78197033236528b7cdc9032636b2711c5a90b8d36866de8da1032a388a5bac65522dd295e5ba8a56a2df0484238516d8a5e1d642a3910b076945ae2f5857a86cf0e941b351698bb201f42b3828310f21f6e40587da96eb2dd419e833315ed2dd6586833716e9295e52b8a3706622992853d0b3214e116c6025167823611ca236c5390a7611b28b2c5b10b5a1d0a8b1c28906c90ba610982e8a2c30b545a3515f823611c28aec6d906cd1dee430877aa2b7169c1ed50cd842a16a412047dda19a1f728acc0c305750da61d28368a2af0e9436c8368a2ab05fc0d8515383fa02bc08142c787520b1a8a8c2c3229f185c309857aa29b084403e8284a297452c0b1815f1cad452e743815d1cbd0efe3b283bea2931f4c3be5147a28e37e40748e70a28f03ac0768d9ea28b3aec6fc815f1f5d450e39887270d8544fe3a486faa1930f0c2ed90c9227d45061d286470c960d9289fc21101020a1289ec111006611fc877913ba1ce04d23c9c8610f2544de1a186628f2b202c3ca4e43a26e121c23e8e42a26f390423f8e4ca17715c42b986e48faf16cc85d443f8a6e034c21f47cb8eca155a3c4c75f0e19052e22b81f90eaa14bc30683a101860d2c4318869116a22243d787dd11661e244439137057603cc07a86330c6a0a042ce804100fa00a42ec857f050a1f643eb8861112e1dcc43987cb0022159c116814b0cfe071c392816d0d8e0da289cc765040e0ef289bc60d07420b5406182b8a26b03440814393872644ce3af83bca2631d341d9512f8a5e1d5422b85489073161441c512da2361d6c3a145598eca15623f1c0810505041e45187e28203041c0e68100a2570b3c16c89be8ab314dc1038558a253034c07f431d873e0c72884c39b2211449e02880dd07bd0bde01290bd05ee0caa892c80d224722d43ee51218a5e15240ce911f90ca1e9645587a4a23b133c86c511b8daa1b4c2bd51198bc6186a121c215048542ee10a90baa22f0e8c3b183bea22b0e8c1df511382ea13a2888c60d059e18d2868c53d01ba4342887c0d10201443629781fb22121524885c81510d721b4435510983f60eda3bcc6d102f20d520dac539074a1b8c3a141b3836607240da42218b060882362c7bd114a1de2360c6c50e521b02883c87d0f7d441642188b50f2d440e37785f4a20300a40748098a1ff098c10f50fd8dde121c332421d841a087287bc20d21ed21f644b887c8ee31dc44488664a1f71a540ab832a8447083411150f99c2e039c7d750f78062088a87ac593206a163c81986251f5d43ce00d801500dd208e41188a30f7543c623f8111026d43be2c48222a1db1a540ab84a4a1d707bc0e385470f5e22d443150e9826e439e3e0879191021e42872c82311461df2871c6ad0d661d0a870c1490cf6437e0b590dd8d56436e3cf886d113d43661cf81470cfa0c7c35587ef116a226203bc6d709ed01d603b801300e9435e29b8558a1ab1ac435c8742a1a7175c2fa50cf8af6186c3238742800f001c00290ce822b045c08a81e4a1a3186421f42c587520b12388c53d0c32110a387c70f0e4e1c42867c63f05d11f3e29e843e8eef1ddc3e750cd916a220a40dc8a310451dae3b5881aa19710947a347d391461f4a41cc6f10be91fa63b888388fcb1dc43f447c98f9222943f250c9880a20a63ba87d885830ea416047758eea20a23eac7c9114a1f52863c74f0d511f1e45187c68fcf1f9c862c8970fad430e43490c191121e2285fc15102aa009285ec153029e00921dec3a3077942ee02b8244a17314e4205843ea16f1ff445a88a6876b0e6c1da50b580d201ac01250b3898613042568a82a07b18ac314903ca163072c0e981b0843f083410f50af8e5e1c9c0bf8366a15b0b4c16e89bc9f7b3ef431486231f753ef67de862b209542ae027805303c942a616982dd1395429e85384c109622ffa853cc09095a300272ad0a7215200a40168e54a153429c6da80311b29429e015802f0066365a852c1fb0765) (q (ReplayFast.packedGroup 6 0x7543e7527da3de068293dc7ab100947c60b986cf23e2068293cd1ef0df549de14582c4a4eb0b84195527382ea139a938c1d509f149b611782c305821ce4936523f886610c42cd923f080d49be11782c724db076c196526b8b66015c1ee476f86f61dba8cbc2890fb303748cb401180221f62934c059044a16dc13e5267816244a2932d1630a8d498e0ea8104a4c31e6c40883b6a3ab1b5c8ea525f8f4a068292ec1810a3e06c28d8c1fb2361496e0c583669bdf38ec6ee82511bdd0676096819ca4b30ed40d091f58f562052890c60b018a4482294c75d0a511dbe9188289077a07240e6922882fb1ccc8fa414582f605f485a4143828a050c17487e50edd495e140922782e6489a92ac17b02fa0092913c373244d494e0a3816aa267080c89947b5a1821ed2928c8830c65493e2df8063232549363a6837123f1492e3468742a493183c21852478c9e1d0a922c60f0571490e40a924190d6152a915c17f245548fe3ba87b6a47b0134037523b8bde0a9a91cc7690f76088a8abc28923ea07548ab523782e60dbc0d0523586ea1d341da52338a1e1d2c2a4523185121c9c395836903aa47d2917c869110e4304431912305b6030c30691111152097407a522d8a4a1c320a5c2d5029548ae1449229a3ea1ccc1b452278d9e0d5a912c5950791488e3a683b50dfa4886448880ea43f2084434521d80c203d290dc18123a948662a5918702d545a63aa9169225d485e1fd8430a42b0164112827aa4271d7429291a4a423018426680f7241f430c2a5520d80d602ac080520b876648268d1816aa40f42f419652058dc613ea901c29f020148061e68683029a12428ffc45705ba46c28d6c60b235947f6062843307d618d28fdc2d1018647e61da91bd01e547ce30682d323e547de06891f585120b128f9d1c3234e18ca8f8c6fd23df1eb445851ed840a034c08251eb82f21b441ab518b8342462c07951e985020a928f3c0d122a547968b48548a3c705240b54529840214a42ab51e18a4a155a89ec2012279477e2d3843a8f331e640b351dd830213e28edc60b086147660ba850909d31b3427451d7901622ba8eac40b09f1474e2c391d1a31e473e88385f4a36b07bc8da51cd816207f48df51cb881e02428e4c40b21a1471e0c586e309f14716096819e8e2b02cc081463782ce1e8442946318c6e1c5431851c383da47063ab83b4a37f034c08151bd8f1620528ddc0d1058946e63ac83b4a36f065476451b5a25e46ce88f81a0a3631d641da91afa21615228d6c0c5086146ae4438634a353182c1e68432a34f205c44651a5840a155a3ccc7a50f31468e3cf8814a343149c2aa519f82ea1b348cec45b09cd466e2a4919990d6222a88ed11d01e9465e30c82c4a32b183c15d519381ea447431a518ba1821ea28bcc835231545d636684e6a2d31bf48b1c89110c945668979151a18603d21dfc3a3077d44f629385568fb71f6c3dc513183fe4452895c1c710ed44860798633223b1e3444651138d9a21b2886c0c501e9440e3a590ff8a1e151a87ec80710dd43be37d85850df9052e1d2814aa1d708448b442f7874e0bda870c52f21d5429e25890a6a1b30ea48a850c983de4482852c4bd21c1295e19d90d8949b161487e48bd8b0a440a45dc39b221922e619d911c916f14e48bc48b58a6245d2455c081219122a61d09158914b0ea48b148a3949a295a44ec2db22551f2e29b87ca912f0e6c8984889841a44f23f1c5db0fc521b6298911290c300cc8774221841a0882428c58321fd0b9610982e48437083410d43b787360eda15cc3a105710a161088284850f0844143428384220a0a204c3c3081115262978548863f0e7c18f422d841e08b2114c20f045108ae107822a85770e8415d440587861012190c39f06410d4e1ce8352856f0e8415b42eb84260baa173c21305cd20661cd90a487670e6c1d943b187360ec21d7c39b075d11861e2846087a30f041e8445d878a1172232c3c508c9117e1e2845e89d314c427444318a6a10c23d9c8190f65205e40c8816900f206440347f590321fd23d0c8190f411e3640c878c838f21b40e347ab90da1eaa418c86d1061202e43688508f1721b43c5479f90da1e7a3e2c80b0f891e1640587848fdb202c3f6401190c2004242ec86110b91e0e43087829077218441d48879112221a417c889105d208644488208fbf22243ef483f913a20fa423c89d108d207e44e881e912322ac454484f9156213a3ffc8ab0ffd21d645a88748ee722d43b9484d916a2132421c8b5108520b645a882c8ffb22d43fe47ef916a1fba440c8811121216e440885a9013220440447fb91021fea42cc89710b1209644b88248eff225c3bf484b914a212a3fcc8a50ff11f8645287e090e3228c438476991461da241ac8a310691c9645c8724916722f43924879916e1c9243bc8bb0e4921d645987248acf21d42b3487390e6159a438c8710acd1ee643c85668f6f21dc2b341c78f6e071a3dac7b5038d1ece3dc81c68f5f1ecc0e347738f5e071a008c77300211dbe3b780108edb1db400847698ed200421aac39d06a90d5e1ce835689cf14c4273448f8a66123a249c533092512462998490885f14d421744338a6a10ca201c3c30805101e1e1840688030f0c2004463878a118a2a3c52f0a8d150e29785428a8b14bc2a2518183f646028b9c3a522e5) (ReplayFast.packedGroup 6 0x10b46a484e51a7931ce6a4819518e532de07380e919bd32ce123857305f132c625e84cf1409281e5038993096e2842655c983066a261a626cc590c563132654c3a7075232462d98057048d312e019815d2639307e6488c1f0062312c2129330983f32dc60f8cc1084a106c6258cb300fe32a43e18783013203ac6554ca9a65e32aa60fcc911952312c20e8cb3183e319e2c38223220e434a60fccbb197a307c63386ef196132a66548c910b0e32ec65e8c1f18ce463c3df887d0bea22f4658c6f519620c046614cbb996e32442108419084633046598c4b195200c48c7807f195f1eec3e1881b0f0610142278098995b01fc9a14c1f996e32b46578cc3183e164c6608487197a4d1c3e187832676188c65f4c1f995a32bc6619171183e121c65e842318964d1c3e18783264d32be6568cbb192200cc39b872f039e075c6579333197a16548b893090f861e4c09881950a1a141c625841d09f2155c5425349892a4d1602683dca68302042ed8406a6674d1c3e18783084616546259171183e4c9e20c8cb3196e01fc8804caf995e05749868c1e995b32ec6488033264e0e9c9998cbd268e1f0c3e08793110204d49a08cad198632bc1998341170219cc9a24cada64e32b43318341195d4d169a29171183d4d16648803319764ccc65e9345268d4d066489333268232f29a3cc9100664d041115333992208349a38cc310c24d1c6618cad192232ec01987c30f821e4c4408137149a4cca9a3ccbb192200cc9868c1f26124d163e18793026a05746575309983e324498492f4a6871f0c99fc78301394cd63e088810cbd4cb6593833b147d4c9e9938cbf195618ac65b5327a65a324409183a3264e161c6609335267e4d0c55c81cf03ae4d129a1c1cf03ae0e8c2118ab9072a06b299fcc91267e4c9a99ad327266a324499fc58719824cb499f842119794cfe6488587266733040ca9332a66b3244993858719824cb409181cf03ae4cd499f9343268b10940d7534399224c9c9a0c5870842330299fcc910b0e33041d18ac108421cbc0e783a3197a142c2ab8abca66b324499385870c063302993d335198616341e4803d264d4cf63248676a64f16348b89326a66b3244996803304461f0444087c30f2632ec6569335197a121c5268665026e3304379819519620a7c625533599224cb401982230f861e0c99d4cad8c7e4cd4656533b884610646258cb719664c1c03f9101183d32ee088810f197632b499cc3a5074e4cde090865505f14cd61d283a70c7218f417c812119754cb6633932d266333049988caaa3d3024c8f4532da65a0a7c993803723194c9e6558caf04ee4c9a999c42518954c8e01f918c995317649918ca8a65b32ac9968cc1266318a465b532d99220e941d49137053a17846258cab052e00c403c932f0f861e0c996532f9922086c12f8caea65b3244018809901d632da995c21b26534c8404c5137884a0a823f3c003000a0a143f382ea867318fc087833905d21fac0838793111e44dc09a4339866e0ce48c2c135230a198a993cc4b03c2073c1d18c1f01fa039c13589aea64b01f404e5323874a0ea42e885d7052e023c659514d8bb24532990c77f0f7d4c7e01f9224a63b04d48738220a63700cc09a90e7043d4c6624a915ea62f125498ac5a707b94c4e1118663262322043e0530f807e0f22986c59522e14c2e31f8662a613098465553078b1e45c2982c64922cd4c0e1d383a9009608fa94cc60d25314c061ce86cf10e94bfe0e681d525254bf63f7880ca3f31d5c0fb82dd23f14bee10b821505854be623584a8a48f194c92352f78d9e1bf293bc025230649da97ac03304354bce0f581a0a5e30b14163828d046615ea977c729094d4bb633d84b90d494bae0e984faa493032c924529583f2031494a854aa5d302c40fe81b08d8b1b1410f51638e96458a973c7610d7d033e06680cf004947863ae91e0a5cb46f41db52e382e64b8636783548f97081c3e552df8e9614042a452dd83f2114c2a552db8406445a96cc50f03414b5e3e287b8a5ab0b8432c830aa5a7143c58c52d184ca3c928f8c37323e14b3e96792d11e6609847d952d184de09a478d52cf9bf2386c1318dd6a59b1fd443742efa17a0094177832aa59702cc8c852c98cfa0cec35352c78a12141c5fd52c584064b0e1c483b8a36746cc2a35133867644ca18fc33b028e19f418f525182e60dcc3679250a58312e454052bf8976134460252bd899a132c25f8a7aa577055c2544a278a02289a899c14722654ae601c8072a433005400d8072a2671d440fa84cf24310e361c69132a56f0e341dd52b582fe0e040d652b38d9a141489f52b18a3e155a4fcc455088e27e2957c181082213e2956c06124a54aae2238be6a553186406e8440a397035c8e552a786ae4a963ff880ea24b449415c51b983f646e2928c7fd06ad173e43a92508b9b17342b485cea547430c07951218eaa07e489052a181b208e416347b58f6a03ca945c61925154a7e16081db065d4a76030816aa5371b3437e529985aa18ca93dd27b033d4a5e01b806ea52b10c44178868a2ab02ec1c29154a52702ec0d6528f8a1607d4947529182ae129a947c4c322c7151c8b186faa3cb1d2c8f2528da3060b1a945c0dd058d4a26209818909f14a0e2059282a50f1ecc4195285829a1a0c89552838e4e1cac940c4f924ff))) (q (q (ReplayFast.packedGroup 6 0x165c23f863d022200e401383c5041a16246c48d15231e33d43dd87c30f8220d443887931102118423185d30bae17548788a4d0cca198c299886d0dda12f433d880b186e21da6c4c589041a00e40138d88878f0f3c01c8027078e379c10685891b1336246dbc7c110c1362623f863d022222043c887e90cc604d42308697097a122c26e8e48878f0f3c23f863d022200e40138585078e362468a918f19ea1eec3e088351102118433184bd1c8e188c71b4d898072377401c83c71ad7188c6f24d5589ba37821e3c3cf00720f1c6ee87b78c52374a1e3c58508fe18f41e3918f0f8222049938662879f0f1c01c803f004e004c1e28db51b9e08342c4863d1ad6372c1e784210832370c6e68dc10f6e1dd4690842b085a0f6c6df47758eea20aa3dbc5d70b2e169c4398dbf104a10b469043cf807e00e46e783cf1b9a370c3148db88eeb1f1410f82490b910f3e01c803f1b9211ec31e8db50b12083401e802700260f1420d8dc100fe13946aa8d89080e209c3ba87e90f6e11742cb848b07ba0f3c6df4da18e6613ca6b5c039007e373c31e8db50b12083401e802700260f146b58dcd083610846e08dc900fe139423d8d551b12101c412883710e611742cb859b09160f746df4d898bb60a6c6db47eb90761faa6aacda11aa935ae01c803f0c46370a6acc7c5231d35562c4934304450e661cc82aa9a9f03a404f4d49854a0aac1bf82969a7b01fc04c4d2d830213ea693c4e10d121362690c07f0bae101268ac63d0222083443087bb0f8220d44408d1388c2198c2458d0d8d2e137267ad13b231d33ce398872919d319d438547e78d2a4aea3f2c28f030e0d8a172c11305d6325c111428585ca157c10e87bb0fa6041c14242e585ce1f9c3f287c104350a1617382e50aca003c1424cdf8766331c3544c97820e1eea114cc970f76087c2af855b05d21f241144c978f8e041c64b4cdba39e087a66cc1ed24b13336089864308c5331e40b88a0998b0bac65dc7ed0f7132de2f782a29967046c09f4b6b8ad615dc33b4aad874a0e9c1d18b6716d60dd45564ca98bb217d2650c1f7249932660ae8a2a992f08a42b182e899130dcc5c74c738ed21e3a62fc88f0cbd31463e3822a987f01bc13b4c2f86760d045b74c27808205740334c25866a0d0451d4c218d3e198a60fc07f09ca101a004cca11842002464b8c3f0b06307c1d383a9184a309c6aa8cf5043a1f0c3c18c5f191230bc02582470ae64c24212842118a231cc9924c89984e3222627c573048d309e61f8c21184a0f8c64b8c3f0b06307c65483a70752349c10e87c30f06317c6278c270096091c2b49170989f307c6548425189e03a48834c25987e30941f88c89987e307c65483eb1a2930960048c1f074a0e9c1d48c251966326467a8c2f1912331a659cc250012307c65483a5074e0ea46798c2719123312612c009183e0e941d383a90ae215dc123801d00960be46124c9987c630fa644c297009600846594c4d8f8a0872610cc3f183e32a465b8c3f07c6313461f4009992e30fc2c18009184200f420e84231932328410f87bf10fa32241f18d2d1a92434c37792251ab1322661f8c99184210946444c999842109461f8c1f195232dc6934c21987e307c6548c21193232de3128cd8994330fc64b8c1f0492098c1348ccc993330fc61083e3189b189466f4c2199324ccc6108c4d18a130860f0841b0842002464b8c3f0b06307c65483a7075208540eb8c212606012c01c8249048e087c2b887bb0f86206c3c18cb701220094674807d220e4c946508d151a5a31cc2ed811b080e32ec2024ca180fa307c65480eb19b2328466d4ce9987e307c6548cc507c6331a65bc42100120e941d4829b052e01e404c809d1a1a03ac674819919a930860048c97187e160c1d283a9269a09a465b821f0f861e0c8838099184201e498e4d0d9a9206646864c21987e307c6548cc507d63082666d303184532862ed842d080900260048c5f983e30fc64b80311952109462783e318a1002660f8c3f192e160c6548c5f2606092410e800919b20f8c66f4c5f992e00b461f8c1f19523282004cc97006230fc004862518bd002661f8c97183e00b4654873703ae107421184f9001232866508c268013326461f8c1f19520e9c1d4804b048e15cc00485d71a260f8c6964c99983e30fc6548d2719130f8c6aa40098f76307c61f8c97005a34f401980090b06083443886430c4a32248b38d6a987f4ccc6758c3f1932362262cc161026930fe61f8c97266600c462c4c3f983e30fc98182492666325c10d8ccd18b3109462c4ccda666353c666807d192e00c46908cea9a9f307c1d383a9187e012c123857126664c0c6758249192e0e9414b829d00f23164018821b1a431f0c3c1809901d6353a61fd333187e4ccc60f8ca926963482650c3eb07c630ba64cc6291a9d325e9998ca1183e32a464b83e319314d460259296a69f1df440d8404a69b308c3158c2ea6970f946a7534785aa0b7451f533b8c9211c2999cc1f074e0ea42d4824700264632998c6f518cd4cbe35b85c4a64f1a5c2e2531d8bc20a5a984c3a5074e4a6608c82f89153436c0b447dd85aa4a643ee88a8a4830b7416a8b3ea20f01f404c4d3d99520e9c1d485970b36091c0258c268bd717ac0478296998700b41104cc1a622293265fc5db080932f692087f29977) (ReplayFast.packedGroup 6 0x32ba6a7c0291a9d312e1388c4a889b113494a47dd8c1a1f72890c44f22414b660f792d8a51f1d2c94752ad83e24ab28f9c75723e547ee0fb91faa167168c9b944b1896242ca9aac1f926a94e4e018821ea72300cc10f52c78a064b1a915c385245546a622391a8a3ff07e48ff519f8a0e467a45cc75111714db60a9936ca5f31a3497c538f86e64b8a958c20125614abe29192aea46b07b491a525d84024972919c1ef2465475629091d4a437148c90d47e384221f8a430c20d10c120663ac8818a71b07240ea8102a7174e2c9c6895306de240a9c6c37106ea23da9c5c94712b60dcc47c5389a59e097c1368de48bb301f42ec8282a70f103c06b843ca5231a5494853858b4616943a153838ed21eec10d51698a1e45a218ec67d06394e061448a26a6ff060427b537d8402154a9bdc03900dd4dde36d9376a6f301541ec53778302119c29184f6a6eb1154228844713ed4dce2ee858b0af54dc62d583daa6df01440f2536d846a0cb2968c26b04e24b429b5c4bf099a262a546d36b17f6131c546536b897e133453e5367a6ce4da69b480e901da39d29b4cdab01d6380a9b3cfd526cb38dc0738e929e773d141f28f3aa6c7043c87453618a7a034c0f2535f83e605a2960c1ed03ee07cc4be52bf8d2e4afc960485990b220da602c52f0a663012859d0b3151642cc2598c04a3fb182c062881510261e2c418888723fa03d29aec6110af54d6e28d840b26b34a0c2ab81c9039a13e49abc7330f9d4d5616a80c308ae4a8c89748bb8eb222ea9a9c0c5089e182c219534d8c9619da9a5c75b0d754cce10281028e2b034c1018714a4cf07f4933532583de067a98ec1ef034148de0f69236818f0314063877d01314c2619a833315154c0e437881722114aee31f82e8a50f012c03750e9806643a410f4c1ba61e306a61bcc3715990f3e27283cf183d358e241847d1ac5483e00983c8a2f3439c7294c59822211e462c50f788fe198a853d311043d394e0198134998709a46614d91833202726c6c47b0cc9360e31e86629aef024c152485180622142173c10705cd35a60c786e70a55354e321831105d134de68c91cf186531de0fd8759076e442c8c04c6f98de2fd260dcc1b019131be5fc8503159d306e63b83e318de473c1f88c1a88db14ec29c846c88634a1c2184d25889a03140fc920f01e9342623d863d22f21cea643c03f18bb164c1e44c4390561e1404b483b8b0643da39dc4e51999136e37a90d28193136c2ca90a709b603249868c4302ba342226dc4db0e76364439a872d0a6e14ec41d84250846349241dc4bb01911cee06484b51aee12ec6c88c87107612d46bb873b0e5a1aec62e8d370e6a14dc29d8419083634966c18d531b1a1c242a086ef180d31768e78d25019214ec29e8d53085a2f5425e8bce907712d4396873b1aee1aec6218c5d0192078c29b853b03a2354c07f80e91075321e6c885370a7635a464384851ca535a66c885370a7633d46b484771ca549663a88547249b45bc35552458c7e1992236c46f08da005c2b683c8a39f14ec29e8cb0a14f4c3c6434dcd8a6e14e45688bf70a062fea6c4cbbb05a62d52064c0c909b735dc25ac5370a761362064c0c91b9a1cec255872d0d8612d2064c4ab0e5a1cec8e786bb190e12d467a8d68818f031c0648768896b362429b853b0a72136c6bb90a70969473e6c88d890e5a14dc39d8d770d76121425aca7b096a29e28d5d2210df144ee29b853922754666195832d05e2457611b857a9127224c8ae8a850a1e2a228aec5030a122a3289dca7714f2140c50f512581964912729c4d91aed39166e585488c1f032c30791249b9b34546b44dcba33218d23b6c77f0ed936fe2238bda9b6f46ac4094d898a7a14ec53585371502112c6a94d55809601ca67ac53b0a7233d268ac64908d933d608d846e996301341ec4caf8cf605243a98341076e20443cd8847113605ac24883eb0d5530de5688acb8a022b2a513c6e303160da2510c21504f1281e1c1915c912728845138a2291131d848d2483b9962281a230c793107604d425e84608ba7011411543cf8aca118a1e3c039004e11641e783c71bd2174c7218421083238fc7298e3310db463c2eac07f0bae32ba2e9c039078e37a41e78111004e17542e98e328bab01fc1e38039004e0f3c6f485d50aca21b40ca8e4d084238fc4448e5290db01fc01383cf0222027409b87818f221e022eac039078e1754719807f079e044401388931c9a0654272886d0139224e01c8e3300fe37a401384211c7e394c2eb8889995e463a436c463106a1df22eac039078e37a41e78111004e174e20d84191ca639340ca90e9231d0f1e1e78039004e18f423f83c7083610842e9820d0baa065487887911b6d17562c4847f0c7a04442ea883d112a118433188890d2e122c25e84dd1c89175610687c510c1174e0888ddd1bb6378c03f819509ca118c41e88370f0a209442c80970806113428a43c7879e11fc31e811100720f141e385970ba6379c2c285d508c220dc3f48835104a223c5268de3083237746ed85d71a42159c216820f1bb216cc6e845d588fe18f40888039004e004c24585d5111e224c40d879321e206546f1841910d9175624585850072009c0098a4d0baa378c3c78419103621b66ee8ddb1a4210ac21683d91bb117562458663026a1a5c25e8d548ba7)) (q (ReplayFast.packedGroup 6 0x1894821549fa93e18ac3128e3ca93f38ec3148e4ea93b034c21e53bb8ea64eeaa49c2d303e607b450c53bf8e660a641b39488a0b740d43129032a09f1d4c9df4f79808601047bc4e27a09e416c1f883e31c4d416e72383e520b54ef69de862b0c524272a34c1fb03de07d450d4bf1a6da0bba541c53328d129d653a84bb09a2131c5f84a7594ea29ec2578a82a913179414b4a6594ca5224268949294cb13342658a64a09f38dc83f83eb209d526e0ae8ef2a9334a4425854978b1e5162a4ac5ab07ad4ece0e593b294cb29941698a48a927298c1698a4685ef4db417b54278396509a95fca6303d22af2258c4b1257a4afaa48c2170549523e0598100834707bc0d1548d8b165162a45c7410e661cfc395938528b215ac30d54878e821ccc39f872b290d52265e482d316c1020e042808303c94fee02883da892319ec1e693fb0921521e8b28246a4c707249314a0785da281ca42c1d30655520e26684c717f15206010813ea84716dca115463825a14443a584c328c545be0e5916ea8f70d04a3d547f877e291aa3ed0b725ed51ee2649126a8f301640b5547789ba1542454c8a90d5551c63a381e9099204b432e9470a8eb0e049d1c2f5274532f619d8cbca53f085c10a8219253d51ce2d185c8a8ab085413b542f83da0dd444b8cc728a90e2e1c59138a6bf07cc3a987330e56051ca38935f0cb250ba893c12d03e60dd42888897102220543cd87ab224d4dc69b884a8a8e3051c33e9428a8df072c252525b85ea496aa36c32b0652054c121542783b604128b7c1db020532f60fa942722de133c3a88cbca8d707241de54378a2250daa34c67b2601519e0bf838105da0d9aa32c21504320ca29fbc6050bde4fdaa31c1e90a8e219c432879b0f4a449e8938168a8c3229c37d545f8a66467c366884f10f15176288945ba71e0dcc0b9927aa8b3168c2e2535d8c2a4d72a2bc2f506cd51563a3865d0d511516286812d0a8a514e8c38166a8a31d0439f8115027d50bea17870aa89f05fc503544d82460c1aa23c5bb288d49a61179268a89700ec09f526985e20ca20aac4a5094205541ed5133843219542bd4cbd997a44cc934809ea8930bc41955447866a027aa22c51b0aad510e81982631e5d51062c3821ea743085c10a93a0a87f42fc2535389a71209ac9675435a86a2d22a1ec65d0df5447e88f8544a81f129ca0784a0a87713ec0e984a8a8731b340ba94378df647be8f7819ea86b2d1c32e8b3ea4cb499497b53b586824ed2a19d39504f550c6a188f4504963e0aa18c26304ae3c42a17c79b06da20441d9542d8292059aa15c1810a4613e23b6c76d013950a645486a8a84f133c3a8854aa84b0bb487d448f829a123a137c1470f36226c0b5826f013d508e02c827aa2ef45dc2a44af3828e0524579531d83ea07c44da511fa23e4c72a10c2f9061122162dd8884a83f013421e53f788a24fdaa08c451282150763a5850b0a8d506e28d8550a833072427b54178e721cac35e541583fa4d82882d10502d5504e2878375230150460fa939ea81f0544239540d845e09e28d7d1af04de098c6ee540b83a60cbaa04c1470639501e27c84f3030a11c28d7cf4504c238ea40cc759235e2062a02c7511979500e33d8490997b07d465e54018eaa152a9ffc14702d14fde2dd93f6a7fb147427c53fb838210ca65ec31f099e32f29f2c5bb09a24f929fcc58b04fd1b163628066a7ef132c9cf4baf888e2eba9fac0ad21794fce33e833b0d554e7e3aa939f0a954fc608f81e4a7df19f40a390dea7db16841e850db82d6436c35453eb82ae0cb29f4c4d50d854f9e037804b04f14f963a78a5698a331443dd53e3803a01ba6d8c02d006236c2077c4530ea203ba9f0c4cd25b9430e71e908b07d64152077c1f90996152c86180ee8ba716842e953df87d2414a9eec1ed27b70dd444b53d9909e203a9ebc65b10e14f560189321220d4f4e018800326434c8410f53d182ea49f494d48239046101a893c1bb033d068e2879233223e068a1efc3df224e0b029e7c3db01b20b029e6c35906114f2e13682531e294f263a9920aa07b40f4815862520514f1e13582531ba129d625c84c514e9482e0f9920aa78b148438453c380ae090a9e0cde107e23d3a86ec67d21ba4ab297ec75303e64bf29dfc1f327770ecc66386aa8937015424d83dc9e0f3c1c9dd52bfa57e2fe29ded07f0c4a4202783c62b0c523c1a9ddcef90c4a3bda3eac75103ea133c2a5422b8faa08aa9d8c1fb27614bf618f92fd07654e76017939ca7731cac39c86730b861af29cec5d92292441a90fd21f0a9522163a788849eb3081486b409ba73a026c7ac539d8c4a4e729dac1f327694eb60f793aca31346242a553b7879a12429dac4cf27614ece0ed80fca30346048858818a7631d649218818a1c305cc87053af840644529d6c4cb249a152a9d5c157045e0cb29d4c7831a79027e33e86aa813718a47a24003813e000c04d53a7809a456a9d2d16f0a954e8e0bf8366910b19f431686ab113622129d0c0d105814e7e43488870c594e763158f46a7370afc30d539983fa0412639cc73026d4e5e0fe81aca72b01341ed42eb8c7e043c1755373826e003c04e52f1821e4aea674c7330e5633a28fec45523f90b9632182e4a4ef4bec93b5295a29e4bc2908c1f1242130862c08c20984f09646134caf8972) (ReplayFast.packedGroup 6 0x4cae03e932aa57f125426c4ba7974e4afaa73c7551b953abe0f78eae9b6f1d5c6db91c2a9cb0cec5b652bfa8d24afa984d4010b76372a5c5c5bb0c6929569848b8b06822952a70d469273d53560ba850326492ebe2288baea9073f9c7ea83e31f854af695e948314f2131454554bd8eae0edaa57c4a7096152ae3ab8632a95307cc0b3548da4864422a45c119027d06760f4819ca8fb07ec3ac854b221646e2768c15f1da151e633886bca8eb19c435f54238eae18bca10d1a723814fde8cc946527eb4ecc05293f4a33351948cc515da8ca055c9f5944922b94f261f88daa974f51a40f981ed14452ad65d3837106ea2ad25d3cba706de2b721b4c28902fe0e141b446fd8d9e05cc37e53ad872e0a2417a9172a3df1b340ba850909cd1bf68f786fca5fb02cc99952ab85120dfc1515251a46643f687e922697174c245c5474188a24aaa39fd421061902263a0873f0bca0a5ca54808903c9485616e9478a2c71974260850b22c547161cb82aaa1ff13449564cab9d0a039c70a4a83842e0a823ffc03104351a66022822c856317ac152409f813e32aca45872b22624d1c85482b129361a641008cab072a0a8439994670ffd1a66395948b013e44c4854934719560ac4a4d839504020a8410b94ad0d321ffea54852703611a663999475216652ba158d4ad03ea4fda04fc72b2996027c655869929164d1c15887ff013d266e28891c490f31d1c26790fe8fff530c0f8948b2152181416e874f05aa51e4a628b3324821444096817306e6516c0cf82e10f4643ec54189e68563027c65582b10d331ce41cb82ab05425194a6185dd0bfe0a5c00a802129c2535485942b1a9164d1c04f94bb2916530c44294df21521d3c655860513360e743679257242a49441a089bf05621ff43ff8807114e21e44f1853511661a6437c85ef295521e692b88790a124bf243cc6cf073a44fc34c88790a624bf69ad89e8a4af53444ce5251a916530c4cd888529be42a43a78cab0e7205cc92889bf24ae0ac440287ab033e14444f242b182e61b3c1ce86050e724e3c91382e1056243ec19589e7028214cc33d912aa4af1ce4a458cab2152530c928812d13c949464cd86cf110a537c3a7889724a22044406880f05021e6c3fe8891054a4e3c2f782e10df243ec195865913ce050418484bd024605a290ad49b297a143c93285470bde218c15287fd24ad266e85689da910b266c4ce837313b5027e39594cb291642a49a384d1291642a497e93ad072e4d1c4e781f106da4854a3c8747298a0dfc65582d51666027c44282a4a5fb522c9a390a909a24bf29afd47d244d49461698897215a49444cc52fda9164eb41b6839729760dfc9a394df21521d3c4e78cab242a26744ed809f054a522c854874f067652342dd935e813f051c19d82810bca0a5c913801b1002521c3cd889b02d6508c04f488588aa181419d85ef1109485633e833b277616dc0a3833b2792485497e53ada95e32aca4682aa939f4eb44e7499b86e20dd44cd535f828e295c04f8225113e4d7c13d54e38c5618a4851522d8c0648b2a70c279046e15eca6ac2f129a9537e0f981e913395366a6c89e4a9bb40a434e902ca9b74094841869f20fd536616989c2a9af0dfc1b454d5827e0c0aa69c1fb0a9552eea5d89ee8f130e443c451618bfe15ea655d1610e7232aca57c27f04f2012ca4346f791221bda9d6c2dd27594a1ea578024806b09e401a92868f13180c3c454d185a62662a67c12108e553361e69016a2c31cac8b094cb87120eeaa64c123061150861bf9420a98b0b5455054c38e661ce41bf948585da52141b3547985aa2d22a38c67d066a4eea916c7330e560e5c916535f8f3e51e28b0c5b729161ce4854934722c232aca6284d105aa4d7a8b0c5a30b8a5234a4585b70e7232ac854934719d2530c8b080bb28e14586a6184d101760b4c8b04ce9872e33a2a63c395060953161a0833b27594fb602293eca97f00d40374caba8ca02a405c8bf0939f52fc4e749d793ae32aca61c3410676273a4ebc9ed13260ccc4eb53ad85aa2c9a222c751088a4eb2a38c9cf13de2794a38899ca98307242ab54bf85a626eaa5dc2d31399524e10090d6a6bf0b743a790dd164d45864df8999137645849af812d138545864df899913762734a49867d06ea4eea4f3d16113ce2712a4dd49b2975458616a9160a9370b74a5f516185ba2d024f3c2d313cd42a6a4d90a922c14d1e9a3898705a62602a5fc2d5168952f6a5e82dd05aa2d142678b46a97b526c26794bb93920b4c4f5549ba15227b2a41c4d129053ce66f083e51e714da671b949b20494d969b49364a9730bc432b54b7807a0f2245cc62b117152d69358276a9670e5409d81aca8771ccc39c943aa23f449c5644eaf82e6447a72fceaf0062397aa58c0312881529e228844714dd522ea4794a7291a17740348a21291609e4a4394b30e7245bca5852658a1e49923f2c37f05da1f92a59c06b0e72028c5f854b1a89218049ae54af8e821cfc08e93f0a94f1cac9d794a6a95b0e5415554ab854a1794a4551bf840a46faa53d4a701660a94155837f291203349995251a4a220321d9c757076552a60459488a94f2994a4b84e12779522ea45861b0b5a09e290fd21f07f15296314909e9797086408f90b497231d4c1d94abd957a2e441b98bcaa9470b4c5a854a1a08a)))) (q (q (q (ReplayFast.packedGroup 6 0x45c4413864307e230b2413d171104e216c1f88c3d22e214c42978515032a328e9878c1898c311748b883f1188921ee3b0855090a330e42428c18881314d429880810bb6102222ec45f0ad2163c2c9887b1b160f8c1f883ed1a5231146bd93491ada164c652858f1b1611746c284230832318469c864310561f144288cec88bb18f423d845d106a223c6108d0a90f7163c2be85690a6214bc3118ca31afe35d41f783e11882348c9ca887b0832102c6c086ef09022fdc5f9875d0aa135fe2c78623194615b42be85350a6621ec20e841918b6360401888590dde359c8c787bb0f861efc3b5878310ba21f465385f5090e158422a8c8501324c6400583d11a4521ee69a8c471056206c3e2887b1afe360437790d29aff108c8c78c5a90ab311c42a8ca69ae7359424a8d729adf1a2435d4d3b803a04fa321c5350a62190a695c10f06224aea653c5310a5e318a22ec5310a6618f422e48598a6214cc31e847b194e216422e4ca78a6214bc377847b0a25323600e847098c71bbc2894c478a6a14c42eb8400983f099c9c8464380fe100a22fc643191a14d4aad8c4707e20f941f7802b1b1e34ac6bf858f0b4e0f24009803d07ba318c24a80e91ade307c22f847d1b0e108420c8d932a7e34ea60fc643191a163c1e48ca7007a318c41e88370f8a20942e482492962364c9c88421083615746c38c1f1a75556e01c8c5d1b264c1caad555f832a145222fc5310a66044422f4cf18806215640d88548c87190c98785931b261894678555d82360092aadc6231b1d190e9918d8e85d3190c17455598ebe0eeaaabc5d7080d5556287837523fd0b9e3aa8548850b0934188821b050a1eec2b282e68fb708443ed481983f62062aa9c3a70d161d0a86ec4d121b9544626893f285af0b5c3ab9510aaa3015caa850aba156091aaa8c5b307b5553e34884a6a6271624989527b82e649ec913464d8ca219343a1554d8b52091285bc6cf244e42dc37d554b8c8e19143a15549827604f48c154d5980e0dc45d0519581964652681c37529a933fe6818cff03c9551e2c585c4a91b1d5c0fd84512919551634386850af54ab61db81c110221e6c94e526183ee0ccc93092aca2c317e48b051318ec644c2319c60b089e18ca972c1f725c9550e1b69138a32707dc06287570c16113c8c9554183b61102a9fcd3d21ca3482972d2e501e954f616e94bca807052425e9402a53b07c494e51a3a34652f2a9dc75525b954e63ad8708aa6f1d3c22b92dd10ce21a444d88870d4a54d638f8634aa670d04884449f893e01541ee55318d12129aa88c60d0186493aa6cc03d231902de09e80b70365490692094d89ed354447b4826704b63c32a97c5af0e8554b69c285c4aa5754742e655298b5209daa93cc5d08515496a9282dd05a626a2a92cae305aa26baa4ad26b058e1864a4a5523961a0b744db4f718496097c7b85521842a0b22038c019003e01c2a8fc569079147f60fb83b4a1cf07dc3ab91fd07692e2e3a78b8a826300cc10f90e702610146028843aaa3b09dca8dc5a90b8954662b985c4a7f715cc9fd55119f66544478d405187ba01443e75397839a07540579397296604f4067551785b2182c2238634a6131d3c2289308aa2b02ec0d955139f7a3eda921c7270e6251e2387c3970e1d04e63a981fb2212132c92141338ec2435a002c139000a04caa6fc5a70b914e0e106824f00824e0a2d1c5a3265d2a461b88a90a36f46dc73c4b8d956e2e341b98bb2957b2a4c587837315f12ad655a8abc984f00ac613539b8bca4e6aa24c1f129bd4ff636b93fca7471b749d152b78ebe4adaa04c68f289149a63479268a7571a2c9d553eb8676502292dc6e324b54f0e34a93eaa5f316cc9e152af82a24be23bac6df255d031e2c3877480f701ec06344318a6a10c2662c213198911860888460a49f11549274143828e050aa73d4e728013da67b4824d1e4954461288f60aa0f0cf419f8a7aa8a716ac2bd54318ea2151a3e8c1f528a50d7e00b801d00e509ce13987d110210636a1895068117022c1af811f03194eb69d6914eaa1f006400f8072a573013495c461b8b46186aa86cbb71572140c5da550b806e5142a84cb35167e0dbc5514097832a04dc0078096aa0f3c7c7ec82511ec92a2e19f8a8aaa0b081489445ad81a203f2120c5ad0481540e14494d68fb7176c3ed87e2a3371d548cd8632aa030bb48b954ab89662c6a9cdc5ad273537c67238df104a237828d3d0251c2e0fc48195095a12a4702588c44708a22c42657c1f3195d42568d394aa997f020465f4f5788f2120c84a4eff890a120423b8efe9e973d2c758847f1ead53fe57382d3160937ae1328deaa9170c34a458304a9f716247fa4f158b06428a6f9cf151be637946e8825b1bad37cea7d8267049a37caa7dd4fb1c353c56a7f827104b2099478a54ffa9fe3c3c12e8f32a9ff09a41278f70a9fb16b412154fb84a237b2674c5ff19d153e63118e08a9ef381c1338dd2a9eb18f433254f38b46509e2c585c8a4c7509c931810526c24feaa77d2bd21e939163aa8e449bdf53bc6f754f1a9e2132c2668a36a9e328d42688b20a9df53bc12e82691e2153be7a2824f1f0553a630194e8a13b0cd45274e49a13a42041f88e48a9db161c2bf8f4ea9d73f5470183f11fcd446621a9118a50f086494354e981664712a67c655299d) (ReplayFast.packedGroup 6 0x1c5c2918ac7025a2de45cc83730dfa108c1e4803f1892009c638886d18c92de60c5920496bf03fc234882708ba117c29086d709e613e40eb85330a5e14d45ed8467092e1b5c4b1852d2ac2138435c870921661d0a5abc96f17f6342c36b935d08ce14842794b1d8a622b0e2978bf287ef03fc298852f17e603fc29a852f17a6117423480ff07ee14bc561896f1a152b0e399873908ba11a407f83f70a5e25bc9ae845508ce27fca1d84fb0cae034c1ea81c903124a1c4fcc0ad22e244a24f9c46726b90fde07f85330a5e2fba07fc4690a6a14cc07f89f913e60fdc9ad8bce93e727cc29a853314d74d6c5ef43f787ee1d844fc92b101fe11a425585350a662c740e481cb039a153c10384f909ea1cc43998b750f9e0cac5358ac317562de41999126963b27e41fb8761288927e61fb876101fe11a429a8531037e06e438b853317b22fb453f90d116ae364c293854f0a4a2b4c6019115177a0dd44cd87a5101e0b4c1da49f38eba348a1fbc0ff08be0fdc28d85310a6630042928bed0cba300a1fbc0ff1b2611a49ac8469238e1f2c07f84ab104e1c8429a81b90a662f745cb8bab14d60d049dd8d6d06e201845ef921313e503fe23484ab104e117422f853509aa2c746b280ff07ee1f2c4108b5f18c217142e685710b4a54b45388beb13f22ec48d2915d0e4e2df48ee8333223d2d7eab4843a87ef03fc22f845d104e12ac23484d5163a35942a6851b0a4e3184868843f08760f2c5af88270a6206e40e18a8715b20fdc50640ff88be117441384ab08d2135458e8d650a621cac89e94591042153c28d8c6121a22d7c5438ad908aa04b45068c8501a65144a85803b01fd2d7e413845f0a6219745448b5f2a7e11545e393af141d318629a853118c135962968525242647843e58821039a361c6b294590f9d359629a853113ea2f8c53690df1759348e28e94c127f9347e170945a9a1710ec3e7849507a60754641cc1509f52e56a1d843a963b2c742a68531172a146c9d78c7988aa27f260ac6db0dbe15ea5cacb1d09aa209c28d91ec963b135441385350f9647b458e935b17a92c7641384ab09aa1f2c23491ed238e1c8429a81b926b62ea45348b95068235b49dd806106e227c49098bd692cb162423d86f329e911a620c882708ba117c29a8533163a102c234896510422f3a4b2c5350a6611a458e840b104e10644b28c1517ba14bc5ed87cb175612ac22e845f0e4214b40dc8d8717be29ac1a093bb0de2106c6c24c158a6614bc29a888917b52596299852f0a6a2c74205846917b61064413845d08be2594444c88908aa27ca4b2c5330a6a14bc5ed87cb175612ac390852d03722f746c38a6b17be0d0437993ba89e30d044544469963a102c22e845f0a6a348c93184f109aa2f5463c8d230a6a2c7420584f109aa25945ea926308261064255845f190635946b984691a3e0f942e689f9216a30f2278d2631a462c7420584110832117422f85350a5a14bc4b18be70d722f4c6858c1509e252066b28c8388fe4c8c6414d0b8a6a14bc58e840b17a6520493144f189e2119c68552639a462c742058419104e117422f95610a6a13544108bd49a472c7420584190956209c22e845f0a6a498c6c095610f9620845d48a692ab6348aab0c5350a5e20845e95263a4c61a5c27052638d2e2c7420584190956209c22e845f0e4214d429681b90f96361ca968bd7175229a41a08d6d277601641f280610de627c460a8d1f040a169c931552d8a5a117434b8d870f96209c22f85350cba54b45d983411ada22a41f29564aa5b14d42968a731b0f47843ae86d7039e54b258ec4190956209c22f85311b262c74ab087cb2ac647b46c38a870cba2a249098455131d361e3e5845d0a6a14c46c38be32ad65164220845501a62832ab5c5310a6a2f8c22e956987a617129fbc33d06662c7c8ae8b889b0f209c22e85350a62361c9fb8d6d06760d045d68b0916e21034ab3c69522b94fde4138d8708be117429a853100b20f94030956511520cec1a08bad16122dc44f4840d0d2a4fda454c7210372070c38b88a8aacb121c23f8d731a3d47b625585311a522fd453b8bb5068235b402c806123da27f2ab1c4191b2655843e58b1d0956209c22e845f0a6236044108bf52ab629dc5da8d239ace0d0424a8d6d07ca348aab0cb1d09c1556e413845f10b2106c6c54d8780ca361aa9fc72103721c5c1a082d30d56331ca5e4d7f81a6110258ec4191b2614c429784d5163a2f0c682c52f0a62115496d8a0a963b117c22e88270832364c298852f09aa2fcc410853517c2103454286892902341419e83331afe2c72a40c45d08be31e623d848718db45c49918c1918f20f9424a8c6c90433604243879da61e32121fbc061025a059c3ce882107ed437e1a080611ad9364e29985310a5e2ffc3e58bbd0a6a2f6425588270e4206e46c98c0108aa29fc501834124264eec6b68c0300b20dd49338ad29b2714c4297853317fe222422a8a029b1f44e45de4d87868635b26bfd15d170d35b639081b903861c5c86f4d398e7210d42544d298a6a14c45e84d0ba70a15ea676c019004604fa652c0152901328e2d2868d0af531865f1865d17c9209e3118826982f45c4614485b806e48f2413cc61084a108420d845d104e45c422f885b090e0fc4651485b87e230f2413c45d22e2209c1f88c16904f)) (q (ReplayFast.packedGroup 6 0x34d467d8d670226119441b8825188e10243218d8b199e0a7462d4079818e14d429885330a5e03fc27d87390c32209c31c864b0c9211a4252843503a6072c86b8a85098e34cc6b08cf90226119441b88250812100c3218ccb00f24efc62b48278e721844063940f0b2a0f2400c945289f7031c29687cf088213ec1e9879d8b2a0f2400c83f681ff03fc85c44fbaa96192432281dd094903fe1ea80c701fe192422fc6110c2a1176624857a87ab165406340ff8e722e5423440c781fe0f54063941b01fe0f54063845f0e521e7422e83c90a36004c2a981cb094e13ec1ed468d8ae615d41e9846a88bf031c1ea85350a66117c346876126b62f72346c0ff018e506c1ea445f818e0f5407f845f0a6a14cc34688270cba29ac2a890d70a3a073485c8bde94d7117c413865d018e0f5429a85330eba29aa413c5350a662f3c3cec0c726b60f52346c0c707aa03fc395941a830b061401240c781fe117406391710d1a0f841f78c288d1b346c1f28c3888cf119c34640c789f6031a346c68d02a913ee07f882708ba169c6ba83ef09f5031e06383db002611741e4446ba6ba10ec220841503b6553c2bd40c788d60f543ce846708ba031c1e4840b003217469ae843a818f0f54205879d07a611ac1ea846701fe209c22e85350a6245c41e48019004e4d7460a857b0f9e17440ea84f908422eac1f78d751a66327c0638d7a975714d42988c2d1882307462280c7818e10023cec3d508162eac07f882708ba1e746ba85a717b52eae299852f17551e7622e83e107de305c413845d0f3a2f6e90783dc8f3b169c27dd171188111ae1ea840b0a6614bc23583d501fe117c5ed879d09f607543e787390e562fbc32e86bf18091e761ea85330a5e11ac4b9882708ba117c3998c150876169c3ce8bee9733074c0ed935709f511ae1ea80ff08d211ac39c8b958e6610d497584a488d70f5423581db217111ae07f846907aa129439890b9086f075421b84fa88d3128c25081db0e7211021eac45f08ba03fc1ea846908d5208619d90dc8f331cac35f446b8a6214bc5f98a85098e358423f930f18fd11a607f8531037e06e40e185330ab220842348bbd180611ac6008133040a080453f8a0315a62fb4263812d00c20dd43cc899a88d714cc298882108d2300c22f865d17d911a641083d501fe209c22e845f08d611a45378c6107a617143ce4a6f82661a24a37446b94de03fc1ea84a50396435c39581330aa6076c410845f08d62d6e20c87ce94df03fc29a85310e521ce486b81cd14de1f3c5e84a6f8d221a24346882108ba29bc22f48a9868213444544a6f8a6211ac4b583f6904303fc278c75d0a4a1542234c5590a6a14c423481cb039a080425395310e7211045e88bad17c629b4562812d099213c2234c13321ae1ca4395875d094e550423543d587aa03fc22f84691eb2484c102872b0ec2154c2358419087d11a61ea80ff08be14c441085510ec21d74234497b806e32ca410c82107aa03fc298853308aa280c428c68925cd20861ea852508be14c4234c45508d111ae29a853118c22f42234c9fd141a197450743d581fe117422f85350a6214bc5f083d501a6282c1e485310a5e00fc01c8bf310a2018454243d58a6a14c42978be112f61f3c2998bff08d20f4c1ea8977104e117422f840d081e15ec2358bf3004a208429785310b92115450580ad14dd208620c882094df14bc2988977216a04024bdc5310a5e14cc5ff8469093a14d45f080ff104e1174395861916b62fcc4bd94591a0a2f0c54282d3098e339a4bdc5310a5e1aec6ba84c5181111a6297853112ee14d45f0853317fe03fc413845d08d2110439c8a8508aa2fcc2638a0b1aea346c9c3947307ca50fc0358c3888d314bc29889770a6a2f842998bff01fe11740ed954f094e1ce4346843b07ef10342bd40ff8a6a14c4299852f08d203fc4bd8bff17c20fdc24a949d13f31154505479d9ace11fc3ce43f78a5e25ec07f85310a6a2f8422e845514160fdc56b917124cd0fde298852f01fe25ec22a8a0b07ee209c22e845f031e53a4298852f15ae302c2958511290220824f9c43b087a1ce40ed84a892f729bc07f846908ba14cc2978b9913f22e545f38c0712f627ca5f3ca6f08d22f9c2908b9697cf03fc95f89f8972b14cc29787cf0876075424a91d5180d27e65cc8a6f01fe11a422e852f17b627e43e78d0b03aa25ec36b84fa93f311a439984fb14de03fc5cc8bdb172a0f545af845d0a5e11542908a1312f627e25edcb5f0a6614bc2908c06973303fc26c846908ba29bc5cc8c491a152e6622e80ff07ee29bc2348b9909fa2f6c5bc8b9509321ccc69684fb07aa11545f389f9189300641e449f9830a06240e489f900492f9e39981b90a5e23844d289df26ba264432b812d1a3d2f6e22e846901fe29bc29784d9092a119c21d949d26ba11544704baba93a11545024b9996be4afc5cbc43b087a1ccc9384b5f89e613d4399927e94df0fdc07f8469104e117422f85350a6614bc5ed896316be2fa432e8be70d1229bcab08b9709e613d460a81d30b4e12a25cbc45f08ba209c299852f0a6a03fc5ed83f714de5584255845922e231b4243956507ca30f2537cb9708b214d429780ff0a662f6c1fb8a6f104e11741e4803f0a462b1c0968c6d19092e5e27e85350a5e03fc1fb8b5f17d229bc234845d0372) (ReplayFast.packedGroup 6 0xc745c8468d8a6214bc22a868c88070fdc298852f08aa100c346c7151415127606386590e421c5c35483ed0d4d0c761b6837506e22b5c5d190af28ce0b8418e8b86880714c4297853317fe071434b8079018e11542dd876714161c040698d8b080616342e24499818e196439081b90e2e188c3148b9487ef01e40dac75d038a1a5c0da41c580f20fdc3b281c509310fde03c849d01fe1cac298852f12ee0f5422a8a0b01a6100c1fb87ce838b1274391871d0a6206fc0e287610eba30345e28a8706660cf45c48b1f21f64f0ca1282e1044a08bc5d28b5d06e20d5416988030fbe0aea24ec5310a6614bc5ff87611801126623580790e5e1cac39380c70a6214b42978c090d6a438c68383ed1a0111ae03c87610eba06d607f8837018d03fe03c8729018e196429885770ada192c07f846b0ec21d743b28499095606d4513849d181a2a1c5e2845527ee283489391cd15b112762358499018e196403c864b01fe1d843ae8765095606d4298849d21f61a341a0833514a51a36530833b16e1127603c846b0eba1d8406384990cb2192c07f8765095606d451385730ada17142a687210a6206e40e187170d52227c3cf849d14c250a486d929d025a01644f492671575127632485310d1a1274544468d8e421c5c32c86a91142205c0dc8b9106da0edc3248531285e0dc434693a322820a241698aa48d1b14c452d849d8b7622a46b3847d1b0106d6390853103721c5c2998c03177a300434681b519bd126603c846b0ec203fc24c849c8d1b14c4299836d06ea0dc456990af173d13ee37d92211721127629985310ada15cc53f85330a6230042e284d10b7635d224cc07908d6031c324872b0e5212940e581db16b6154a235c0ff018e19242b680790e561ca429885330a5e2ffc21b84a503b62a143e7846b0a6214bc5f984c722e230e2235c5310a5e01640308a0b083a4eca21bc079018e1ad427040ff818e192403c872b0e4e102c07f4207a4420ed207fc43b086e1f3a03cc0c70e3a06e42978079040e126427d84fd08d615b432386490c8a12744f98b1d1a5a2de45cc8437094a1f3c5ab8acd1736168c1b9845501fe27fc2dd862b0c462fe491192db176d127610380790a6214bc2058bf288d7126410380790a5e29ac235896f07aa4d742058d0a88d70f5424c8a6b040e01e4296852f12de4d74346846b182a15ec20a87cf03c212743a14a6b840e29aa27dc20709f629ae2988079158513ee24c80c708162d7c5cb864907a613ec535928089f713ec0634499840e14cc297807917dd081e103935b0932037c03c853118f1126603c853114ee3d6424c4a7780f214c49ad89fd275e289e29884d517ea29dc25580c70cb21c840dc81c30e2e2ed48f6834107e2436a24cd35b13f9081e03c85310a664d6c5f641b58a6214cc5de834114fd01e60da807909321a5ca3b82070a4a1262103c533040e01e424c853126b6300a103c49926b6081a501c335285d081e06381b5093201e432c87210e3a14c438b8533227a289c288820721ae12ac56a8455177a4ebc5014465aa86119256ac375227e22b444d8ad4840f14c42998207177a51ec53f4a278a6214cc9ad8ad2893306d434b8079018e12645138b1a970b20dc323864926fd2c6e299852f0a622ffc2058b5f0c9220da56ac5bb0d49289e0638595036a1a5c063849900f214cc2978c070a622ffc32c871d037e06e438b86770c92102c2918b7915aa2e841b9846515011266298852f0a6601e45ff80c70a4214c4297853317fe1b5c20594070c922d7a0dac4990a5e01e42998a8100f2126460281b5018d25ce371921a836b14cc2978bdb15aa25cc2988bff0cb21c7429681bf03721c5c33986710cd644c4603935d177e289c5ee81b517422f9c45388b10ffa205c1aa889705c20cf41998b1b170a554c194823718292f9e37d86f909fa17bc20594b708512f76398921a944f14cc29789730a622ffc1b68a2729a92f6e299852f12e614c45ff86590e3a06fc0dc87170ce619c43358c0726ba11941b683731742289e51382912a8a06d224cd35b09312f3e36b851d0e86073c2ab49f986ea119241ec5a72689126629880790a6629fc06386590e3a06fc0dc871708aa280c89e921315a6300c232836d06ea363a03cc53100f20734069883d093227e486b84d508aa28324fcc5310a5e27e25d5c41b08751bfe00b9224893314c4297883d00f2034c4fc869700f2073406385570932165420c8525267a27ca24cc079039a435c2ab869703c2031c29684390932552c3a186ff106d2e561db8cc70d4d1276398849d086d20f641e807903aa47540f0852d018e552c41b883d081610ec1e9807903c214b4063954b0d121d0c535c6df08d120f603c81db018e1ce430a8611087212a43248468906f165433b48278cd611a23f6c56f0af219da3ced0db07e2413a232c51124f2266a03cc403018e01e423287cf09f71844234c59508b9119603c84030f3a031a204c58d0ced100e30a83d3088101e603c80c7080619ac06386490a5a1384204954b1a72072c20c85568813192432586390a6214cc0048c13181e044c232883d18221fb46a9440380f21f3c063856d0b46100a07fc0c70c92192c31c80fe8807031c324864b0c7203fc31183f1080619242b6930d0792108461a803f187a11f460c4403a61a311207fc5310a66))) (q (q (ReplayFast.packedGroup 6 0xc462a455b8226343c26d8cc9069a00240ee873703c21cbc0e781d7084a1c3467f80bb0c650a160e781131a1e136c664834d001207740f081d70509136e0898d0f00120e941d485eb1a62156c0188c55053a35e46728587049608743df887d0846136c6b8455b87520e942f58d310d1a35e42eb855a8d1b0ea41d285eb1a62044c6878009053a3154672824b04361f0c3c1868d084235c2346c07f1b21156e0898d0f0b0e4cc41118d710f861efc3c1887d0ab620e46be455b8b0e108c62a807f0d1a156c63e42298e42350a089cc9d0012073c0eb81dd03c208a467f824d06220c046be8589007e0e5410e87bb020e4aec0898cb31abd08a664e8c7d00660024114829b1992339412582af04361eec3e987e3083634c2114ca61193a31f40198d79054a043c1144a61993a31f401980090532332414f8ce51af2092c15794410f761f4c3f1841d1a610a161428cfe8e470d04391455b80fe175c8c791d10f761f0c40d8783080e02742718373260a0b946af4229853231541d483a50bd634c400481dd03c2073c0eb8c9d19fe339412683110ab608a2319c311155903ce40a8831089e182c0629217018a113c40a88130f16221c0798633012617bc2144a5b8a76492a2e5c5730ada172a529c0bb2959293e92382f8944f0b742279094943b034497e4a0d99d24eb2340c37f054119fe3fe850f0d9e05cc913837326024bdc87792d90cfe1a0487549f58c7a04448c241b786fe4e0207bc0372ab903c607881b701ed27ce3a788111026226c44386abaa6a1aaa4f4c39f028e1eca4cfc1d306cd25be3a681750a123362476c36f238605cc95348a98ec6532a436c38910da29ec44cc763077521b61c4886d227229e2436c86d14621a5c962898b0a7e01d427092bd08a6018c71b48898dba515a436c249258a262c4278a1f077e29e43a892b714fa143c1c48457225e2194448886d14b20dcc92892f7050232da436d2c5131623bc476876f0296290a427c1ff071e0ee2422c24d049e37e241bcdeb1ec1200e34586c28fdf13342a547df85aa18343aa953b08ae372a3ced4cf0fcd1e0687d84dc85d3044c17447678226325c17447658b06087228ec2cb0a391d7e2e085c30af51d7639883668e470cec5b7865d16ed1c86018886c8b8f15d42b785c68e3b085ca9047178a4e4df2383c3a7029e4fc4381c68b06551c063a6874706891a9e07380988d1b00bc0c9809c8ac352c401893a90f85156ea5880310f860b549d4452d83e607dc4c8451d8662089c7b04211842201f43b444c98d6e135a24ec7810269126624c85370a7a35340599374880714ec29e840289333534235c1e303a2040c29b853d26e911962c490a729e9118e088847f086f18f423143d587aa15742ad822b84560a0a1eac21f07aa1eec2b087d305050f56628821e863b54ec885953c838b141445a416780c2059a0e1c50724e506fe0e5911483731a2425041b5909e2112063c3a90c2e1d0a03cc1ef236501de2998717038606e40df85310a6a1c7439080c70cb201e40e2831d00ee2f6469484d514da2f8c1ea8ac5036a0d045d687cb08ca44e43838be487ab14d403b80790a6207141ea838b17590f560e2831d0a6614c403c853500ee2f6426a80c717c629b44b084ab0cb21c840dc81c30e2e0d0486d806107e227d49dd836d272e454a03bc1c50a361f2c18e8079018e196439085350a5a06e40e18717086e135403b8a5d17622ea41ea8ab7036a04b419d8b6d0d2a43eca1282fd05fe31ac5c6875d08d50f560e2851b063a10dc26a83d5018d01de0e2831d086e135428d80c700ee0f562948b8480ef071418e843709aa146c3e58079018e1964390871d0a6a06fc0dc81c30e2e01dc24c8bd515920f545384499838a0c7428d84ab00f2031c32c87210a6a06e40e18717093228741a090db00b20184a47899e8933071418e84d50f9612ac03c80c70cb21c8429a81b903861c5c24c8a6917ae0d041ba879c89331964390871d0a6a06fc0dc81c30e2e0f545398375140614445278d11092f0bf487d43d593f20f5203bc1c5063a10dc296875d23c2072403b849708d748b45e74437838a146c18e80790a6a14cc44484dc8807169c1eb43d597ae2fac5d9834103690c760e280c707aa146c0c4c31d0b2a154c2a881c90ec24cf40c443d5818e071403c871d0a6a14c40df81b90e2e0f545e88559175a1964292852717ca2b144fc8a6c87ab14d403c8531038a15645d680c70cb21c740dc87170aa64df42a8820514da2b143b0875d13ea2f8c5f282dd06820dd41db849923550c763ae851d0aa1062627b87270aa101de28e8076830b06240c241c587aa0f248b8803d020201e49ba41b5825a1324a1440ffa4fa1bea03cc3d500f211ac0da80ff0e5e1cac39380c70a5a14bc941840b24361c0c3e7867703aa034c3b190e3063a071422a8a12863b11544ff41c58a5e11ac03c84030e4e031c32c871d037e06e438b81c502460bfc180943706ce2ad20e2c52f08d6100c0e2831c880711544d241c5838a04b463f83ed19090c7622a8990838b11ac21b41b580f206d42978531038a0c742998bff018e2a141a0833b17862e1c87d82fd08aa282c1fbc20307710c761fb81c500f214c42978403063a302c3af849917850c760e2849d1142205c44c87ef07ee01e439385310372070c297868d1786) (ReplayFast.packedGroup 6 0x2641bf891f037e24940f693db101a1ff49c78173102a1eac408879b102e0dd43ab839b11820864105821506123214091893122fa066c284892d26b624a447485350c164c0433c832912360b8c0a3831902ca071c787802d00f503fe0df8925043208544748341066603fc49a46f981320864a63439381762a0a04cc1bf124a0e4c49b809906ea0dc447988ad123d02661c989370cb206fc4928757042e026447988ad072a247c66486cf0df222c440b87ed112e07dc46880af05411fb60df89250432085447487ed066603fe5f6891a81330e4c49b8659037e24943ab821903da24ac49681750a121b3458e943901fe22bc4588123005e024c4058817222648d403f82dd060652441bf85ef123e4d7c04c91490fc524ae0df892503da0e4c49b86590eae315c48f81730d9e2f9c37d88af0f56067c474812d12552f9e288892a963b14245ff48ad8432085c1c28be687270e5c1c741bf837e24dc1c8838f842e180c15141bf8726327c479838f0e92325c58e891f0d9e332437c88ad0f3623a45ea88d1198e06fc48d913121fe24d2664c2170bde02ec1544c9f8712327a663c1bf123623a419d88a91269327e58e891f0d9e0e4c10b8bd5054644e446885ef22d224c20dfc219042a0ca41938729037d0e4e1b68b1d123e08641828303072624dc1b988f322621fb21c9c39319d92f5610b8bd4992f196410c838906092c7610c821706f22c72642c1ef0a1e21bc3a58549116208641ba8c97102a1eac6428123061219645ff86fb125a1b3c62b891e992f0dd410c8c97123e315c4968bff0cb232761bf8304992f48d43148bbe98af062c62b4c8586ea143c0f78c111a064c9448f892d02da315a63fc219042e0e0c8b94bcb897e5232042c0d3074e055c34a832b26c22f2c0428102908707a49c7850f100a516c4358161187120b6398872906f251ac1b3471f879a20b442184330e3e4eda63ec019003e01ba63cc395061931c633e81470f361fc444d816927d61aa4636c12325a931ae24a926a84bb09741348f1298cb1344a234c618d5e1ad43a145b58d0e16d2605c5070a2214346054c5b9d1641040ca8ee498af086410b86e306d5315644e952496b713849484ab7956e2d6c4d84c5182ba05847014c4d80c24b9260ec7591839123e341848e988f1d6ca3c4837908a20da622c22f04ed1fe63fc87bc98830dfc5eb4c3d8d160cb261cc74b0a8d06d624781b5038920863a785bb104130d61a081f32a7930b630191c4891f116c2474c2985a60cd48844c1da606534a60cc1f52311305e8c394308b5b07f405785ac86fb0df45f3472381a21c8a609c37f05da0c0a608c37322f52c761b18b1d06c9303e05d8b1e8def1bdc4324c0d8ec21552513c60b144d30263a692e4980f1d5c1698634980b1a2c35f4c03849e092c6fb4c0183da05d40cf4bff8d9a1d3437d4bf5a54a4e3a5f6c68b06512f9e0bf836297cb0834018807f24712f8e10685870bae4b5c1114bdd8296115c917499f85da0ca41938731133d2f6e39887270d7d2f663ad94748d33168434c425784ae3da25ebc28917ab02cc1504bd189b2349c2544bcf85b60314305924e978b024c3194b1d83921c9c1de47db86e62c723d1c289054d196e17683048b3f0dcc0b986cf073a1d24305844f018a14d4288863323e203fc3d185f30ffa20b443a865b244e476c9a9859f0fb52f0e2659308977f0dcc97b4bbd8e56155a388c0dd0e211de69528778976b1b348cf87470cba2134a304bad83ea21e496693ea974b4f341864ba386860cfc5334ba188a249425cfc62924a12e6616e8b0a96af16445ab4b978ce61b025cac7550b76132c90f40798a1a01e25c6c37125ed2e2628781ef23c9297e2d7868926890d762f4835d052d095e52f93cb04ad2e16215840496e308140994905936a0b5457445dd8bba177c3a142d1921a2334168890496db28a416a897e95b32b6416d82d9130d2d7e30085fb0af51a06144868096b70b644f24b57a29e15ec2f082c4963f0e540d940a1a4aa07f40f28103014242f258ec74b0a1e4d7a58dc76129252b664bf82dd145d05460a88aa495ab19242394ad38e721cac3614ac98cd219bc2bd4ac3839a0b1255dd52305b60b644f64ab785b60b745824ab59f7a5282556caeb05aa26da552c68909492a2616c82cf167d29862bb8a60950f4d341814a7f9ede0abc7c8425794be3c3c12b8f3294bf098c7b840878556021c151486d90da297a230c47908c129de65f88290fc529b6136825f1e9d12f625e8149220a500a535c0d1058d29a63b084d51eb1298614690d88e6f15cc2b685c48e4708bc163470da37a03c2346c36f238518ce0b983730341136e28493d0850b0ccc9294229845226e416e8b0e84530b6416d89ee83bb02ec0d84113801207740f081cf03ae044c67b93391abe08a46b882851a1e136c63e82ff193a33fc6be824d12ca16242adcc4d1129136e64e811319ee4ce46af82291ae211f41428d0f032e044400481dd03c2073c0eb8033026e1e443e08cff049a4bd2142c1d7022633dc99c8737045213dc6b881cf0e5e15546af800903ba07841d3873d07460bf417d8c9d1afa31f467f86bf0b1200cc23d8111049a119498d90e90dce14242878723181108a62118c55193a108420c8d79045234c2089cc9d0226136c142842108460aa2142c2850ab6)) (q (ReplayFast.packedGroup 6 0x307a25cc1fb0a5912460fb953c884f135453743df8706540203bc07718e90ef603b8ce0876301dc618439380ee35421c7c0771a950df603b8cb886d701dc67e436580ee326a1a8c07718a50d3e03b8d56869b01dc697432f80ee34fa18dc0771ab50c6603b8d16862f01dc6a24313855a008c8c14097805e025a137c33704dd0c2e1b986fc85ef07bc8bb42d18e964992166c4b909210b2e0f485448287084c0a142b580624caa113c1e91335082e34782f683ff1334a08418d88a648420bfc4851ead05ee0f48878828305eca5940998fb20f7a038c8371e1a3c6c12c8dd280db034c3e74019871e006200fc02d2705006600c8a83042a09dc0598c7c803301c4011801f042e006404c8141121a251c541817f271602bc46b82cd031a07fc1a68f17049e01b46fa41ff8432007c00c8f1900da300a0c6c219042a085c7ad834d1ebd05fe038890d00460b3c5418071121a02cc0c6414197aa050404c8023059601c4541818d01764e2a0a0c09900e2008c1d082ad0432085410b8919121205fc3a68bd505a223347b18cd71f163e8406181f705c60ad41a78815101a071c9808141063619e4197890682ff24641b8890881e74a8c2a44099813224640798945004601c44ad82150a39026610c821706c605fc07980710046085404c820b061607fc28e88f883ff008c0388219042e0d8c0bf8099041603cc185822718ae0dd44ab850903fe0a8401182150626109c7b382cd0166235a189c21508463e22185c93b06ea23d2105c90d06ea23c204cc0710046082c18582270131082e10c821706c605fc1b286c701e6315c011893b1282241c47a82cb03da1424105430b80e20c2c04cc219042e0d8c0bf8c57121a2444478874d03da0262105c96f0416488a185c0710696315c10c821706c605fc10a8f5d02da008c18588f912020b2c3a6833107622054406880b2246465418988ab09d10c4e28288fc861708540ff8f77061610847ba430b8432085c1b181c906ca1c9c62b84fd0a1e14242ab897683ff085c65b41bf843208545f640f38432085410b836506c61cc4a05407187ee01c400f8215003230fa03dc1cb077901c6038807b042a03cc2e38df280f744e403d8023042e233448c82d503f2183422b81bf12120c2c47881ff06264d54105919a862713f4280891103020772185c6cf042e0dcc287817322d246d4105c5ef01260aa20dfc457117e008c10c820b042e0df40a5923311e101ee0798913003e006403685c700f5063600f821500323c747b1806d049e37ea079d131043233b4181407b842a37ca011c07b00464e842cf4023804601ec0798219042a085c9d092fb05821ce4302872b0e6602f40ea81cd253e0dac88a875511ae07ec46a88d30a5e06340df839711c60c2c1ca88ca86171b3c0fd839f0a5e05cc919850f10c620643fe877306260d520dfc39f0432085410b8ffb1f260c5c7b9418d86da0e4c37c40f381e6063403d8215042e4bec160872b039a06fc88a890c837f085406f8c7d04ed03ce01181f901be14bc03d81bf042a085c3ac830b05ba0d4431391b901e64bec16087390c0a02f494f831912790d4618582dd0432085c7d1834d1f190c2e03d80230eb207e40df821905ba0c2c8d891b901e6252462b89610a06140447d944f12cd03ce27e82dd01e50c2e0df821706da0c2c4a48a830546024c2f791208047008c03d81bf12c6182c29a8219042a085c9d092fb058223842cf87390e561ccc05e81d5039a4a7c1b5894312a20c6488a895886330e7c10c8215042e0b743ab81f71f463e347b28317869e0d4418b831922551c76260941c831b01ec9d0859f0ade15d412482150b9206322cfc02300f606fc38e859f11c11c76011807b037e115c22789628df3235c46a836f1195189e8ff91b10b3f112c46c448d8a1e46c2185c219042e0d8c1b281d50e661c72171c37123f906fe06e86190e39008e03d8215042e4bec16080230a4e06d60e68bbc804701ec97d872b042e085416081cd0aae01ec9d092fb042a4a2c10b82c1017a073439c929f04320754399836b03b61cac30285790046007c27e90d70956478428d8473037e12343f682e30126109c151836d036a25a44ba894d1186167c47f41b580f64bec10a821705821ce494f821903aa1ccc1b58605036a253c37c88f6836b14d403d92fb042a085c16080bd0e724a7c302839d036a240c4a2897903d605cc227830b0d06053436887b50c4e44aa0dac39d0a6a01ec97d8739253e085c10a82c1017a181436781b512d623f449f81790e9207ac94241b580f64bec39c929f036a2314480859f83d6167a0dac8b5036a05e442988f50f5a4bca3f6c8e311a6235446f88db036a2372246c967127a25744af8949036a2582171c2e3091a23d447b890111fa06d4481448d891a253c37cc9391296254c1cf86830e92517a246c217292217bc150836d061707ac513830b077e256a185c173073a07ac29a86cf0e922efc45788a71062071c43a848d26a506d634181b485c725d44a688ff06e607aca4885ef144e0efc4aa41bf8e724dc204cc21705460a842f7809309b501ee03d8099043203fe1cb830480f724dc0df89250df223cc1ba81ed0132086407f93db102a1eac03d830b02460b8c48f8c57125a142460042e3837e24941ba81ed02e6066c0498a8280f724dc37c88f301fe) (ReplayFast.packedGroup 6 0x3ce41f783e11bb12f8631f8f4895172a2c5314bd59fb60f947e24bbd8ca60c125d8c2f321692e462c394fa971b380c1f28fc296fb07c44d2495f92aa0caa4aec95f12b92dce2ef86e4963b01844cb4b13959e09da577c8190611224e449907c959f16a446d4acb857e09da3ccc7390f312b1e34a8bf08dbb1b74370875e958b169caa74a83a0660f8c80c45b18b621af43458246814b029485f4a6f8d0e091a52dd0fb24d5293e20787ce940719f45014a338b0604c2513c3a905860b14027896e93a7013c122405589aa01541ec499b8d16311a4bcc8d30d7925de4bf8333135525d6255949892df1d0c122496b93ca262c19989d292d3296c348857a929b2dcc4a68bc892cf07d44c34963959e2fe4a098bfc92c31b842bd495fa29636540b08daa92bb452c6cf495b87ca406a4acce1520520fac80b49579db240ec23f902e92ab1a4c347857a8bcf179c29c47d18fa2168a4a9c7610aad25462f0857a917322e4a02494f8ca61b924a6c33b14c5251600c911b1279250e4a281631285252e597833314912526921893c928f00640ea81cd2a9206b24a2cdbd02c238824a1c15d1dcd25067078ed1202524fe112800910320c942ee857a927b19c449dc75b0e1524e639887270d7924deaa28734926b00e491e49318406040a496c119004924ae023941e9253421c3128fd6924b45e497a491f92261f0a48dd0bf095117b614885ec923330542794913805e1e4c3c1937292231f0c10d490d823a0562484d1330611241e017819500fe4d0c10d490397620ccc5be49018dea1bcc84748ff8b124e42439c1950b0e4f4a2eac5d529611df63f4855d0ef920962c385891e15208e37784648fd303ac3c7c0312642159a3bec0eb00fe4d3c2b344a3a17e128a2b3c0311a7913e62eb88228423441c108877c89af111c2288be8893b111c56343cf982a13e209bc111032a00bc1e7878f026d10de03f84d6882716142eb83c309ca18f44398567104a1fa421b4185805e127469e4091830a104c0484187830e060c01246a780521a9a47ec5530aa2072c977452d88a214b247dc4cd08a6307247cc7d5221654ca1bcc05f03e20cf4904849080f70bb41bc807a91ef4a6c8eb9174852b0a540c3922891eb162ca6f44b58a2212d219cc58900664c2c19c88950f8a4e42479c2bf291123c6a8c86768193161c10e40558192015243cc0c910f12116064884491d3032463045dd81921772050c0c90141238e06490d491c3032452740c78192031a383c0c90e0d020e06480828c9b032432648df8192552a46dc0c9215520ee0649552907303249c248198192491a3a1c0c922c91cd6064912c8d7f0324871453b8192433a08ac0c9022914e6064874283cb03240f244b7a5a24e24a7b44b58e8e50f2256c4ad096a2c5425b8b12896b130ca5544ad946228cc2568a348933551435f446b819201541ed41d98ec213546b74191821a064409b41d186ea2062064c1d109320324211846a819312d46a381d90a724c1c0644537a65220ea26bd18f00624ca2264c5730ada1722201c5a110e1076620184ab0a6e14ec26c81d88807135c0ecc40303b20322201c4030991135e39a84d701920fb461944d78806135c615473587e60fa41f780c9080634621e7c81b106a0f3a396c31105d113262648d1c8a7b16a42e444d787d2135a29cc3e707e634da0eccd4707e20f8c0ec8c3a8a0300c498944c9899230ec26bc3e1186513261f483e51a8d10deaab800f086d11b62c4924483c708743e087bf110221f433285651071077e4d389a30a0226920e8c46d03a214f429b853b0ce2135a0ecd1cf1a39074629c85370992236c39681d1222a543446f81e303be14dc29d81d103b2238439a84b1068233fa470c4c911b614dc29c8c6e91bf11b4338853c91bb004c69d47358992236c89d44c988da14dc29d873508fa11d446e84c90b2a4c3c64048dd88da165439a847d18351cd62368d150b2a1cd49878c7a8e6b11b468a84b51ac511b6396873509fa14f423687088a7b236c29e88dd1b9914f629b8539181614f427f850515b914f629c853718162b6c2858ad688db237c23685370a7214f447085070a1a111c5f048e191be11b446d84470a6e14e429e8ac709fe2b12236c8e11a8233d46ae848708d9238623d8d5c91bf236c46e86031b99237646d85370a7223745658acc91bb14dc29c850f0a122fca236cc8f08f611b463d48db872a13f40e881d903b923662278bd291af0b4c84a48d589822bba416c7390e56185430888d30d7d01ee416948506561c9c03d45f78bee17f4aa248d38ce619ac2bd48d183e61d4c9f748cd919a290c2678b52919b13042618a48919705744fa48c58d121afa461c40b085123062b78c4880ab01549b741afa4aa06ba45fc0db004922c619a8b9087070e0c8b0829119e615ea457d2f921a25542456c45703f245622adc58904ce156c61048ab8d9a140443a88631871225e0f88061223a2e2a43cc5a9042a163435990e32a9617a42bd48458b5654ba3f7c5bb25d91fb679d8de48f6b043c31f8cc485a307bc16842cb89860b2a37ec2dd21cd0b8e3a682e28df30dd458e46278e9a2e322e3c60d180d0e1e1c391568b4707d43f7459f84962112233c57308cd0c760fd831c8af30b748c942d783ee0b5a2a2c58d0b45082e2bc820a8a5b1d64a69451d8b06))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb6c4424d4d8fb2554412693fb058106b60ea81cd0359352e1128008848346bc78f8fd904d237fa11fc3130589013e97c823f0482013c22148bf8c1a21da06bc0d7117d351e988855e9a87013c2204ae59a86265a0d3c60d0c162b920d2c1a7034a07924d0c4551341351639394c0986730cc58a47318e521cc256ecbb7159a0dd45fd433796460cdc5854ad78b7a444241bcadd0a0a2b5a398c7310e7220da6a1c9b906e626b2512c33f144909c613282711ea535062888a969a7f0dd48d84d3d8eea4ddc2bd4d3b8ea24e943a886a48e17446c3854c778a1a31da69cc68927d134de34f85811195346e87c8e8693fb26844fe85091401326e64d8d1a97032e041998bb89a6b0f4c26c4abda51e2af2699c06103f245442d14c498e9a3122687c9b9135e0dc44d6436186c2343a4bbc977135d32760308a2e85eb0bd464e4bbd977a34a2698c15d1d8d277e4ef89ea9a5f07ac4c84ca383f207bc4be4a55958a15ec6518a5497932f24a83886d06862ee246fc8df0811326e697833d193534be4c3833f132534b6170945c85230a44a6b4d29860a4a64186426b84be09ac6ee4d199c2a057c76b4d179b360f1c70047f986921fe410f4c51a28a34646284d0f8bd21b922d7d5510b5d323e10b8d1698af55340384c519f5e3144762459f98ae323c62b826b1a1d095678f8dff04ca3eaa038c07104aa167c9e34caba28e32ac7d54d2392aa0cb22d7d3c307ae4de42d7832c9a3f4f047a04d1da7923a8268dc97f136e0d044d7432992aa0ca268cc16302c236e268bc5e511a5199ea3690cc8bcb17942f486be859307541644661823a0be208ac1152895157e333855f0cc134563fd83489a2307cca5e4d0f9c0609947904a0b8a12282a647cc8f1bc1342e70c86ef1c39341e2c794de99132c8422b89b6973b2b345db836f173513fe605850b09fd2ace5ce8ab319122eea401c80307b9244e0ca8912973b2acc1ba836f1739277e509837113bd2f86128821c908b2f847944803a1762112039c07300e9047e3118fec80e702cc039411d823a047a39ec76110051cbe39e872f0d7933663ad86bc98371ce42f3c72b1835178e2f185e689d7114458a446f89d611ba61fc51b08dd09b6136825f1e8925be41d896e8cdf19bc39a47478e8e3cb2044c43d08764aa40e681db01110ac61bf82b086bf410474a81931de901ce03a930719b24c3401c8d5500e6012461e835f243233dc68394ad187d341ea0b873f14d615dc6a44ccf851a333a682c3971291340634582ee857b079415e8c3c99b30d7ca8780751a0200e40678cd89a034c1c6838d05260e33dc68093bc9a0b4c1c6828d07972e45c2682d2b9260e520c680c07500724c1ca87835f1aaa033c12b933329e133fe2b8856b0b9133f61c482aa95a30b6c5684a89951253fa67dcec1090e3f7267cc3e31f891aee39887270d7524c6067893095fb143c50f433786e22bf2198ca2d06e228e2129c25306622dbc19b886c99ef164c8b84cf5960a2c641ba8a9499d3160c9e9449d88a21272568c2d913d52ace5598ad106e22ae246cc45711b12ab66748aac94db29b4a214adf85aa2b7a679c2cf05b62732674c2cf05b6272a673d35d088133968a782c699c34a8493b4cdf8b7e16ec5864cd9a666138266bc51b0a9a42ec3a14ccf847615ea666cfad1ce23ea47d881371d7520a672f802f1ccd1f8e3f188292681232e23f88ca91a30d044684b5791822d5a0c8c02f0321283663f8a0c8fdf1d3c3f74ccba5f64a32530c56b14c132de3ab8cb699930e549cb4cc791824a52126c8c121b1092e126824a998b07bc881429581aa0a5246ac75111a932e622791ac8e8708943a149f98e9a27e25f2c3c317c927d623f89f498cb1d5c6324bb58a0e2ed25cac451172932de2df9516993f0dcc93d42efa8ca0bba64dc34313d9325e87d823b22653256983948e8fd733343f582e898f70caca3290bc95172a2c63d495f92be08541934297854a31f414b4c8f84be380a642ce1504c23cb2640c341152531f6152835905552f2658b8b05068228c2545ca8b067a0d0c5e44c7b96162c841a08a348e8f098c81444fb8e8e13ea615d465240d295632684a4929b29544a64b01895652ba578c33316fd2a6e1cb893c85270a4c152411f823e0792129caf114610936004824d04a6324a198c33d06622942125c24b00112a4654d8a90957b30ac63d4a9b957a0dd41b78b0095232a6c5488a9285e70bcc1b14c7b964628d458a8b0b224e2a5a63acbfb17360dc45db4c6fa912006ca434c61a17e129237bc74b0dee15224b4c2e1271d20de4b4853885a30dcc16842558b3e3c6c6eb82551e1d167e41b859f04c2097c6f6424b99a6092c64a4c579f5e385c1308f2e84bb04ec09e8024849f37c412e8f87049e3d3a629c3e31c5931268d583b48a6f00c429b4c3f806e0d7c09f474380121d0a5f1c3c317c530ee1f58ddc826f11f409b4c33a5a62a52618ce19207209a47984c2b946a2c2c1998af495e32c141998af0983f14342858a9a896f12dc967496392c62ee2362c02d0d892b6e75b8f9d090e3e6227fc4ff15b5306e98686bc96b72d6c26f4c078ad215cc33b4c0387e237625fec3e307ca37925fcd0c317f2418c1f88e2a97f30f8c1f28e4e919700ac4654be797ce3cdc7a083e91bb92afe1a1833d157d2fa6907915a97cf) (ReplayFast.packedGroup 6 0x198627287ea810704743308ee70646020a6fec031220d30160189329296122963b18c0482fb05f44524d698c7a43da4a4d40d28b249ba385c70b129109ce03281f30eae16fc13984ee8c6f05240f485071c9604b431b4731a31e1f0c3c187bb103600c42eb807f080e474c04e84e31ad11aee95486ba89431cc425041ad853606b21f0c3e107de37f22eac5d51f953a0676285a900e138362ca94b69ae7163499742678062099c751856523a509d62c4802d04ca087a131cca9201a402c13a82631952403480583f11c1a09e495c4ca9a6460c2213ac3e31ff9098e13a900d1f4a098c312900e84c73cac7d28275201a098c2c1842520163a0420d87e9200109d67d28f2b19523a0401882751c1a09844888fa519523a0413a8e0d01ce3cac130877b1e023ff40218d7326463b3c0ae8ff89e033e946548e8104ea383479582612aa210ac805877d2002106c314900e995332a47808ffd00ae16a41ee830521f60a646b84f0187ca402a654ce0d04eb09d4039477f80fa43143bf887d229a02741b98ca897131b3c1b98b888e1b0b7438684909de3453ca44470b80321d6c2e085c30e153b9e012823505f112e625c83b68733180c05d83989db309e4039470992721c22656c031195a4e4a768c031005a366a763c24929e63b161248eb780e612da751c589266a087a750c0371d3b4f9c0394e51899a14b23a9c2dd08aa1d4a725c175233919be1128009042a19ba720c275251538fe16e89f30921350e345926e92f30b84a2648038dba25e2277c2d9067a0eda21fc14909764a721adc76110760e9c21f91a51afe13bc9358803133e0d6c5f648978186183416a88968ea707c403084d10ea60d0495692e48f0f0314886871f0f0d30ce0398100982f01cc0824169899e07d460b816888271674209482d905a11025fac3a3074e228a46fc6bf11bd2dee5fa92348b8f0b4ca1085c696472ebc22894a706662dea48dc4d90d12246a2d0c7c11102198c985863d200508ae2d0822a91e31634478493b964630ca35dcc911a86091a253c3d3094d0f1e72083c71b5917de00c934b0d7617dc49d411f8c56047a6f9ce971e8a37cc84545ab8b564462714ce3f07e20f8c7144e3fa0ba0f947254c539c7e0fc46294e3fa0ca0f947284de19c7e42341f590569b5736ac6f04e8987d63a32738cdff1ccf0fac7df4e37852a00921b0c62b29490abe40c83610a7108ae1578045045508b62ce822c88eb11d4240907a819b03346a44ab5956a544a682c6031a0938ae1ec83d70026547a6f9c43720d13736a518bb69acb2dd4184479d8f3a43ea589cb1304fd30c66188bb69a83143c5574c3188962ea2307cbb717a62b345a8860f238509c61388c309a7340e476d81951d1115fe5c88f270afe3c925bdc44716f527ce2dd89f292cf12e44b34a638972298c0f889ea9a5f07a46974ae195c20b544d64a638972259c531454b8e96152a672cca324b13216117928a92cf07e44b34c1fa582286a52ed09d14b91d1e7398fc91d8237cc7eb426ba482353432e90a884ab09541358c8484db307c1368746983f3f6478f82671f552c8e60f8d411645313e71f8e9b01ce3f723a1c743048d268e28289a2950f313c69440eb9aca03ac6e64937950e0c322fcc5f9126d09c61388e4b04ce378a64bd0511c720fac8424979837e25e2481ce2b1205078e37881e297c3160c5f04c7f91823392638c7611a710a46370829094c32304530492d843224b24a8c21712a119fe3a5867e97bb1d545ee4c37867631c24fcc1eb231522ae29888aa81430e9c05047d1899a1f424bcc68b12f1104e23d8412927f086449f41e38b0a078a44bc455112d0e0e63f8382906f07cc4fc4609992e4f0a27fcc3709fe20da303c6070c1221c2105c20b046e2d7a716c0bb289538ae1a094e49297252c5a34e2186762db2707c76f15590d7e7308ea308fe3a720d8d2550361065e0cb835e81d703b40758dac9c0305840b18dc2994707d46514dfb845e4f0a6fbd2a104721ce46154d6d85aa276a351d4db29ba1a84351908c92ab25548cc443d851635b20dac43b036a10f26fac7cf087a18541ee4dab9b56121c23d8ef08e230b74a62404f8fae1c440274cfb99f63f5a6a9d0d125f2354a6f9c1371fa527c622389f09be33f1c1f28e0a9bdb3f743798fd698b7316c6f5c02f0066399262dceab0062396a0cbc19718b537866d5907508fe3bd26e6ce0501d239da6e5cfdf1d8e11fc7f74dab9df641ec23e90889b273c0484d847f212136466b28d789b1f08c493b4d8baaa243446ab4d87a4ee091a6c2cfdd1fae11ec7e944a38236128a6c0d07d210611ec8394d7d802e4f8a0d6c2c3058e0a740d64d7b81ae11026bcce951e860ad47ca4d7585160c4a630cca519663182527c02501ae293a6b9c02d00cd35c60cc8c9095db33cc57682d5137135be3b0913c9a9b4854a5d41998fb206622f5d49501b203741ec41999a9a55442b493ce811317ac0444197832e066472d471b8e36466a60fcc1f18650c4e18982c09adb08c40124d67964a2c842878a989acb3f5c74a80e71c711aa63a886a89ac7262c16e886c979b2f3416e8a149ac3080429391549abf149c0d94a0d8a4e303a1c3ca0d070d35765918b0f164a23e451c4d5b834a23726abd26b21da32426a9c43d0876036ca7e4d51892a2dd2442ca910452)) (q (ReplayFast.packedGroup 6 0x26004822504f24c1c0898009044a07840e783a90746041413b8c548227334c0eb8ceb0e5e075c675811319de4c8c63486970012324c125858911fe1eec3e08107110235a467193391a563342089c1d719d600241d283a707462bdc35b811304962fd49838c2302c628ac517867106220cc466882fd19a92fd60eb8ceb0012089413e4af783ae33ac397c009044a2fd413ed30704ed075e0048225074a073c0eb83a30b6e096c13e8cd10e5e2bdc17e827919aa4a4c548867117e92bde2db827d19a21cbc634933919c633bc2c0869f1ad222543e2851d19251cbe004822505fe09e461c427d84fa4c7c004831104b616dc11283a719de1cbc34f827915ed09f6004831105c209f4986830884fb31a4004825b0b6e08941d3827d1932308a354c67d0d5130e63978bf4980735f409f46678b52199a5fec49526752fa673d80e91fb52f760739256854f0a041534bc581ce03b474c49a7989e03a40768e7c904b412485086f1213d05fe412817f090e11f484944038782100a283c9fd134e141c507444b88961f521e9c3d31d5600ac6ee4bb187e2508a3b5cd5326e9158e8b8856926910f463dd87c10ed622041e8856314992e96132931a8e834c6c00686c488c31f0444087c3006618f42308d688e1719c438541bf837e1d02591c2171de113be0f984ee94c71a3ca5c46918b1e2fa22aec50b0ab9129e34884a685e70afc637418383060bca4b3ca630a7e259a564c1ef1a5d19fe297867e950f07e45ee4a8399da318215ec3a9057922ae3a588aa836300640d84a6f842e333a4aac52519ad24c60c586e329ad00d601a827e9083102c03647ed959254e23f3c0b30f3b1e7415540af815e52b41ca879d81620a82385c3970e151d063458bf0852712ac5b840a391a6091c68080a305251c263b086c30e7a29ba307c50f0bef48cc5c4925110ca17bc14087a5178a0a922aec1f5098630e226bc1e903d607b44c344bd98a63782256c7ed095a2ff460144ad98763cda1afc35f203a0f9470d435f87c60fc4708429d86be0a74128847d1d3d0a7623d84871cb9086623d8dc4819f3d2c0678eb308fa3d32067c47b090e3ab2058c0b100e6180414e85e1042e45bc4aa93070536033c76c8073241a086221ed487192235fa10cc04b042e0c341828219023210f454344a9a60e0402147c073291d086610b828f1761067ea8e827e820716c413c40cfa61a02c614e8100814b11444a640a1814a45ba048c09100e601ac03480b322de02c49838ed92aa24c348b88c5d0ad20a9412391e7232212b405084a9196610d2050c6891a4e53ba048c5af016645bc058869500e60cac10c806b00d2529c983805925221f9c25584590242033c49890b5020602845d781e7093a138498693ab12721e7462e928901220aac27e828106da12f4096848910821eb43d0819f037652a225ec4511b9a183a058d4a701624b145d78b2306821d0405984bd22de30f225ec0b301624b1459194a7175e0d043a0868b037e4c1c039916f046e0caca048b5f05560bf426c86c084072e5c1e440b180b2529c2ae8203175e135c25e81fd06da00640588cc90205135e0f984bb23c61e6c40883b2897b080c5d7855d00b2529c0f984bb23c61e6c408849d27ba135c25e8741260e0db433884d90bed02c602c94a70aba080c058849d15061d045d781f3260e12ec212842323c61e6c40893dd09ae1d6c986870895072ebc0f984bc8407080c6589307222e137c2588a82897b1d3c25e83e3214915762288dbe895b503459143ed9c0e03a47ec43d3805a00cc6e1424f9916093c1e986150876169c5d283ef07da381a1e9c24f0c2a10ec1e98c8b0f9e07346aa81330b4e16cc6f7827b0959093e5d28fd50c2a10ec2d38c8b1a3e10ac6e380331b9e093c2ae94ed0b0639247238421084a426468e819500fe03a46218404849f185421d85a71916373c68f80330b66093c5d2821f0f861e0c7178d1d084a39243118fe69c5f11542b34dcf9c5e0fc48374dc79b8e0fc47814d558c2a10ec1e98a75191618545d2843b0b4e53aa645c6150876169c2d98ed8974b18543e781cd00da43445d28615087616cc2d38278974b31541c483b918a92bbe94585b3255120960bf8d92886b0c245d2933684b3138caab425184a24c1c6e78efb1e0a3bec12893071b9e3b3420e8e6301d2106c75a8c8b0b1e1ae46aa8eed17d210d42d38edf04b23acc41293d51d722bbc8b54ecd9df63b347774dfd997e43946fe4ecd84a2163c6aa8eed17d210ac76f82591d9a3acca6c877d1cc53556128930707ca373a12cc251260e373c2c7824904b2355275acefb04a24c1c6e7858f0b8a169c1f28eec9aab14f475a42519df63c241f18eed04a2398c7878dcf007202cc91e42519e1e373c75980391e123c2c12482511aaa3ad2785cefb1e163bbc7848eb30b061fa47664f0b88363c2c78486231df53c161f78f049e1f3c241f88efa9d131354a984d4b9b4e3a2474b493fa78624fc87d4a0b83b60cac4e943278a1e282a0a9c153064d2e0e5c18333177532066408a9893572b7c4d547818e22267207dc03b027e35f498380fa822b34043c040fb81f603e408a8d4b1db13c3678080b103fa45c42b780370276033c0814f01806e01bc02593231db12b061cb839507122b02773c4c7224d3b3ea5f8e4b80963b623f5c0d1182d) (ReplayFast.packedGroup 6 0x2acc3ce80ab291619d43368cc680b753a41498083143a021405783ab174e310416080d100b6028c12581d109562a3405685c3198e19ac3cc91bb0502133450f8ba114b1092e1d58211066635045c1421195fa29f20e8c2930eae151c8b6886310ca1e9444881d111de29f45288a1f14b219fc30f8bbe83a3219444883ab06662e0c5578b690e162efa051caf114f1016e04280af07562e9c62082c101be0ecc4088815101a1e6c43587ab0ffa028c0e8918112e229e45668bfb17362dfc6089227246e0a14015812500b608420e8c0d109563254056cb970d8219ac66340a3815e310406884ff0166028c54680ad0a8248cc7288a1e815b12ac56689591736489c14087d9058a0a94233861716ae1e62051c0af0166310416080d10a5a29e45668bfb17362dfc913938f050a1ee414082e100b2048c0ca82c5061209fc2a28e86810b02bc1d58ba70582092c1d98811102a226c43592bd12c614b453c8c6516fd020e149802314861d5c64a8083010a07445a8876129d231c413f8279169a0164034806b029212ec38485b124161abc339833316560d6c11b853b0bba028a042c293075602140418c9506da02bc551879d04fe03ec1ba85b91b110216042836d0fcd02161498a4303e6470440a886b010a39445a840858526290c0f991c1102a20c40418b7101664bf426a91bf017a2d348d48b4a81070a4c5a985bb1486020c1a08c952051020e5218b5309a216ec1498341192a008c223845116962d443138b2b040a034c81984dd010a4f0ca1293f521f65414a0480ad0105189e2288b5124262d542238b4b148613442dd829303e651c4468837500b2499c55141d1a9d22d54313829308a207440578aa28c4f0a4c52181f306820ccc5a98b2b1ca2219444880af09ae2a8c59a850f0c4e1c2e2f7872e889720544358e508527112c53d92db167e28742258a7b25b62edc59f829301a2454c55c87eb0c321f648fb8281171e1c2c5dd90fd19891c2e3ec80b10e1601cc059910e8fd753a42258a7b25b62cfc068915315722edc5dd850f10da112c53d92db167e2eec1498bb703ea30c4a0088650f4a037c0c780b30fd617bc3d18b8f15663abc928939d18211e8e1bf87a28fd72e246208b8e852721b414984cd176d112e962869710da2cfc068874f0b7613443f582c116de54449f2889f044a21ac9458ba908964bf45db42c181a208bca068a6b05824c1c56547eb979217343f584e120651fae10287ea94f72ee49658b528a4b1494a5b8c2c94d3161c66d45fd9b9629a4761847b04a105fe2fe817f1dfe0942387c6030e1d29c60b9835493e311544f842199c86094410c8dc88bfb05fc6c9825108f63bf2292c5fd0a4a16543874a699b9611f42438fe4919737fc7ee8ec11e3e3f4c2c488ca80130024a0a40838012020a02ac00900a9128600484a091bf002446f42af80120aba531c009162517e600485f894bb00246ad41a58012069252ac00914a928ae0048c8e8bcb00242f2411d801204722f1c0090bc525be004896e92d30024567446b801211aa474c00911d1177600485dc91c7002447148e180122382326c0090c99236e00488da92c300249b04839801220e240cc009103122de00488b68e6b002439a46bf80121afa29dc0090a7514e6004853883cb00240f2495992b2131c25d8bee92b32a042578a7892070b7422b947c917f0fcc9ef435f86be256243cc9af08922c0a383c27f0b1a52da15fc009057e21e227fc4ff258e302c5fb850f17e518460f8921c88df114422a89b486b729a43458761040a4db4069835b1bea1c1c8d287330c2218549dc846f11a6298c9ae428583e60a1245cce0126d11b6636c8a9a8f7307a49ff47b5802a00841b14747802a1d1a0bec38502f91cbe43287a510c61ff439786328f2b08bc936828b18551d1e0108d748b730e5c338830c86c7363c66541d18a1e07420b4c4cf198a219c44d860d10d6218c287852f0e9e0cec5d6867d028e22e49f99301218e0d8c0b4859d0b721b2c3da472fa3d2489a26bc37f09ad110e20584428ccb132463f8c548bb73af477285db0c523baa2edc4250b26176c32dd1710201176e77285db1b7a4dec0268ee1260e0f8c77445db88363b8c77284251cb2164c75e83f107ca3ba477083c900263aa48ad826109d310ac3be44e7885a37f226bc0190d16267c32d9485046e19cc335896086171d3497b830b114e048c239c7fd12d20c22202c2dd2469061628486cd02ea07b440a87ab101630040d084e909ce04440c243a99ce63f5c1d4805f1fb50ea637783a880bf3c7c76086590b26109462e842122e239cc20d8013002e3f5c67d8dff1f921d1c03f805f105610142b28639080e138c2394405912a162432c820d0cca198c6f686971f6e10142ed829b1f19101641583c30f72101420385970856138c1ed84730e6e0cc202fc1950f2a1e143e28097000a017c47f43a98b1219648c791d30f8215942eb88810cca3f2420c8cfa874f18f423f81111a250e96420840b1b410e8e0f891a325390d8e1d088be82fb0a241b181d502f90c4e118831286633f642cd8fbe8497092c6178a51066a21b2125cb8114f5078628e87c111021a7c24386ef0abd075e3e088811ad1073e987856d2631058e04a87688227240c52e8a70820b135ca248c1e8013044c0f081cf07520e8c0048c1718a9))) (q (q (ReplayFast.packedGroup 6 0xe6c1ce8b66891b0dd424645df8b0e32b2130ced70bbe163c13094b71cad098613085df8c2e3aea130c261260e36ea130cea70bbe3b6c75d805904c2189c2c38edd08363b543be842b085a3b4caa882771a0d189e75d82610fd23b5420d86291db9187e899895e8c2f3b6c3158ed68bbf0fc476b45cf88a25002221c5a71072110c85d45b9872a52b404380b517e116c69e18237127d15e61ca82a08a9709e49a8827e8a8f421c37890888a8b2e8c51c8341161d054e11a81528a83252c612932c889305240f8806108910df692f837c889311243c3453b8836408229ac0b1237514ce23d8d828a63175c1e185810b3a083c43887bb17c114be2eb83c3043e29a49eb87ba8a5b18ac3148ea484bf097c97a40d381a61d7a294c2391a01145e94b804700922972278c36b101913ae6b8827689a71f042b2877088cb411479a8e8b0e6240fa231cbc517d10c9e019846283bf077c1938a0f0a06284a231c8ff0f861e4c3dd883508ca118c28490f0894331f4470446180161b121dec71129a10c961928276876710342e84023855a008c8a743b184f209fc02587428007000c2e743af800627a21c9c00326010e3e00187ae86fb000c3d841c78006071a1b5c0030ee50d9600187b286b7000c3924351800622ca1a7c00310ed0d360018874865f24b463d404980924a5a18cc4ab0d824af218bce970c4a3a62160c15d022211f498d429394b635c2139d0b30b1a551c160857a800709cc2ca94b7000509a61998c4c80ef226c9f9400386a209cc98f8595000601dc1c9930d07920ec41498365002e0fac18b826906322ff4197834d08c20e3a1a6c47d032a14c4297835b0a2a0d3442f841b0f8a52c41a7429387620fcc1c9400384e60a4c2ca931f06a2106403b83bd071e06541b585c50b9a169c2d4824906320df41d9881d0eee1e142e982d500050dae13985310a6614bc34b86b7062e0dac24181610a2a134c425885685270d441a68273077a4c3414941b9894206e45b5431b8a4a1382160c5df0d7d09ce160827308460d42160c27306a20e3c1d782c1069e0c6c20e885506990ebe160834f0636121c03b9323072618941de427385820c6c1a78461071e0d941398077090e065448f886084e709cc18b84eb065e0ebc0e7831884e7120413943af89d60cbc3779323075e0e4c1f583b088c30b041a7841908c20d32275c461069a216420c838e88c314d421f836484e709cc653443f9a42356441543b38a6a14cc9f642678d3e099a1d7c5310a5e25ec0c7851704e709cc8c7435b80fe14d42988cf10a6214bcaaf42c1884a0ef41a8841b069a33dc149c3b100fe190c87286a6850b162423042738f8a217a129c4d510a105ae130821e81a717a447140af95122adc042c2ad010902ae057805b015622a492040af80b6270c52181f10156008c057827302d62cfc199833d16562b9c345875704a616dc2e085c3050a2d545038bd90e6a12ac30294e70c6a2d4444680d3102e47f2142c2530b6e016c4e1816b167e290c057833d15ce02ac030857916961d5c1998b2b0d164db413984d7166a0b8c40a881310d61e2c405888727c2184431a8b51017a181414293150881094e0558a43015e05ac59f83331656266c5aa8757067a2b9c139805b1386135c59a837105c61b3c4088815101e1e6c3c5889104a6196437d829316a21d84638873d169a12ac030814901e252a489e819515450a4e0558a43015e05ac59f83331656266c5aa833d15ce135c59a86cf0eae016c4e182e3101e22441b882530cb21bec27e881510d61a2c9b6827303e2008c287854b25be2a8c2558b4f181e450c944825c84a702ac0578a4302d62cfc1998b2b0d16016c4e186bd0d821d84255890316a105ae45480aa815f016c4e180af16a2114c02d80af16a2270c52184cd2a7601840f8886710d21e6c860816b0497070430840af815e016c4e18a4303e2092c1d78811102a1e6c3c5880b04a6018421f8b4d04e644345a582858156135458d84f126b62a8c2138b55169e11648f7427380b611544e1425380b6270c1298a428497092c40a878b10221e6c1d5805b1386290c0f8827316a2034c030845501ea1c340e0809302ca048c0c98aa304024ad2139c05b138623ec521425391f62d42125cd11148507463af914281572d4c0e88b5301562d441258b5316a2016c4e1875125ba219c44d81f9148613840308b950796094c4108b4d25222caa129c05b1386018422987510fde052432c87d102460e24186424b80b6270c3a892dd10de205c9208b3f2a66290a108c04d1af5034e59f8b352a120dc42948b54815702ac057c3bf167d02ae02d89c316a61d4c521405b810a0a4c1d5805b151202ac521833d1a2202bc5a882051026221c65b8b4b01a6305a0e8c4d1148502be14983ab00b6021454480ab14860cf42258d10810b53a404240ad85b209ca042c0d100b601cc9cc80ab0526287404282d9015a29f450f821108a234fa056c759089613ba042c085075629e456e82d92382204c443833d05b209cc65b822525162f4a055c05b05262b9c06880ab25fa2c52055c0d100e64e640558a9514620eac29f80b3276613ac26693b527622c5c129870305c20bb457d884329d22c62055ca95075633d41b7838715f502160fd81f314f1020e08e830880b7020c14983ab00b60db45eb80d1015e) (ReplayFast.packedGroup 6 0x3f4c991826d1e3e108420c930f0ada459c2718423026b3f247ed8e73296201fc27c40e58b3616649a98831069d02860018fd508ee017e98f8fdc800704d4050805f04fe09dc2d48f1f0006064c7608fab04862dd424a8fbf1bfe53642c784211ae639cca958b9101c9064e02f80a103263f74094c12904fd064e78f827b032604d4120427b826a3c7c02f8003014231ac13d8241a9b20ea209ad32300be000c050827b18d6064a094c6b70b1a54aa02fc0a11bfe000c09a824105d23efc02183c106363f7499194d91d8233ec02f8e7318b6106478f8fdb10c23f2410684370f761f0c03f8129267d0c6e35b85cc85d3125498b801d08e215b432885cb28e6238a120c13500063f641208193092a2dd47d18f1f05d23f7467d863f18d6108420c8f651fb614c47e442e980061bfc5fe42419fb2000c0508dff039e399a0c9cfd9014239c209ac1351d82090401f8fd91e3e3eac0c992251fb9064e2c18003014237fc13a869f0f82220498583eb03263e8a120c13526463b0209ac0a11bfe04d40ae8faa832735447df41358142095451840039fa604d47ee8f1f0b12000c760819303c31eec3e0883511020e9a0c9cf1f026a3f740508dff04ea3eaa001cfd3026a4c8c0018f651fb23f7478f863d014237fc7d5827f04ea1f044408c2107d636147df8419115d000e05082411fb23f7478f85891bfe00b4106863d078a33742ce80411f5609d434f87bb1d46181c3a487c710e208b436585f1062a000a09ac1e1014237fc78f82551f5604d47e9811102ba11f47eb80f708463f6413f8e730a3a28cc3dd8193020e3edc1f582fd1f7e3e8c1748419062222bc7b24135826a078698f8ec0826b3f4c08880a11bfe00ac7d5815d026a1e443e080f71fb2330c78f40f78d6e35cc18d8c0681434c1c9868fdd1e3e16240508ec1006608347d58fd904da147434f87c1110235a47e991710ac6164c1988fdb03c23f5c21184191ce63f24398852f0a360ce4a678fa2814300dc0398f01260e48947ee806914424c3c2b6841f0c7a18fc7e98fa322be03dc4bd94cf014207f445b441f9e024c1c6438fdb006e48947ee8f1f1f563f6406f8f0d12f603ec73984370ab63f2420c8d8487ab169c24d43238b4e1712121c2431eca09fc2d48f1f1bfe048c2c783232a5635cc34b8fdd119653642c48c6b1ce603947df432384fe163c1218f650b523c7c6ff815d1f46043c1248fd506460c3c1ea931b090a3f741f48fbf0ee254aa1eacfa31bfe3f5478f802b021e09242c38fdb12223c7c0ae87931ca6120c2108fd686473c7c0ae802b0492086c2c782490f821fec99383468487089413b8225042f4c1c13c41b9a6d222e468c416384ae1dac120414f9576134456c411d92564dea07ec0fd1c2e3cbc7d7811d01be4c1c059903314da3a1c2c193d51f2202c482d411da04a047481980fd1c2e0f8c49a9018823b03f49838e1681fb047481994d9204a016408e9033029e058ca1382770b3e3ebc7978e8701fa406420d955109d2408207ec0fd1f223cbc743814f00b2346c273853a82c73a1c07e8f9100fa01642cf8faf1e5e00a408e90330b4e16a47bc8f6f14fe0f5207ec11d2066053c02c80fd02b3058caa340fd823a40cc02c81590b8203f20acc14f0bc2085c79781590b12234c81b415980b20474819814f0536346c7d78f2f1d0e00a40b587c30f821e0c44090f512a218e434b90131e5e28ac81b865f0de6159c818841f2041053e81a90250c523eba08ec5b700b2469a07ece17234e40941f28d072031016e02d82d310d9016e02d8d628107072c07e932303b6020c0a7811d01fa4c8c0dc414f864603f4654411d8d2e03f4991805303b6072c0e985a9042a0c241868323023a24341ca837f072e553439f93370b8618e4329825302b2053c4ab84f709fd053e130815909ee053c27f80331e61056629584191905053e27b84ff1e624c4c81d40fd80a6076c0e581d301fa0c8c08e815881fb4c1c2c6932304c2014c0ed81cb03a616a42e488db04860c3c0ab814f04924cec33494d901fa35cc2e2911724824d1c4f384bb025a25741818e17072a2f72334cdf91f3e3c6c7d6802b0ece086a2e4c5a90cd216342e44159aa9a05644b446698b1a076c66385770b52085446985c483731cdc39f41598b5235cc2c685c500a6076c10a822f198e05643b886690c9206e23bbc02305891dce26a8b1a8eb31d640c6471396ea4f0c99b419191c620e42e24163aa521732072c15d041a010c02c83c104924e441f286c50f7603943898129032204c2094c02f0252058a389c15d174a06460878fa281cb057434b824927221f043fd83470f861e4c01787f907361b1407080e504ee08941708773174a0644002810b038e064c3f9881506421c4c1da4773934e121c12480eb084210642318fc90bbe04a45f2477199220afc6b8472f998223fa279c4f51a8a13ca08fc11f1fd51c9649487251e0e026c312908f064e41e2392cfd31fba3c7c1938ec08e1b3bd481390751c72421469b90888e1721241a741af83fa06ba283c9fd0a0e14444d147098b9a163c2e286dd8b5209f235ec5890b0a3d5223ac47520ea11dc8444089a5520222353c45513ad19fe2c7949723be171233aca7317662fac6578bde8c871b744714635a8e610ea313d08d0c4a423a30bc173038e20141ab439f873e)) (q (ReplayFast.packedGroup 6 0x12dc0a541558c924c7c322891902aa06e4258889287ef17ec30083f7118212621fbc38909e24c1c1fb84f10c02180c76c804b252e24da278c4f127f2067a278d3f928aa17ec24cc3a304e612621d1c763074512663b1849884e7180c46082730b82301a139d5470cd609ca277c83d296913a650d8a25142d137620e843a816b4f0c05a832d09b213740e58952816b1a2c26e40a7816a029c68040a18cb20282273d3d905c50e361c6923489bf53e470344bba93e039c18b44b392524212251c56d0ae60e5c301894489371a1432b42398026006c11c8c2a877b0ef43c0448391d219da226c60b0eaa1132240c3bf09c111de22a844708eb278c4c4833313a104a6986812888cb1154228899083a31b6c36f81d088974cec6b244498c4e000a20fc6250005105e983908f29c63fd2201c5871e290f7e4a1894087b30fdc039920287af0f5c1ec857319190f1e2d3954687631694aa343a98c1a235a1c0c381133e0bb4a338237215e1b8440143a5838245420dfcca5007e06fa1d1d5450d850e369ec91d8830f115c16581c1115901d645483f700e900ee1bf82ed18261f940a9803b030e1d741774383914603f2198c4751b010ca601084a2864f423c8368f490bbe3a6a18dca8506662e1a189c6e10bd90c0623d832685d312ec22442d3802637da164c74f15ad0ace0098312854f083c20140ad867a02b2046c575011905ae016816a81f31d5c27740cd81f20332143c039078d09b622a8e3e84b712cc31b42418bfe17e20f7c643177a238a0efc45503bd052e0a58b21077e09020a5c25b153207bc592853f1ace052c57f824104da4b144db426d8d9e05cc1b991b522d2115c04985ef24a20e24153414b84820dec48a891704b614fc0f78d6704da2bac1fb814b136d09b63b7824083df09b40f782870a7e322400142879c1e2aea0f7c26d071a2c340f782d3070e2baa0f7c26d050e0e345868a3704b62a640f7844b29790a1e1c688a304f7281c1ef86930d1e0e0a136c25b15322c5c2868aff04da26dc897886f102e4adc5868abb06de46e2136cb1715fe096c54c838d146e45fc586425b88a2000c4278b0d15760b4c57580730b59090e1ca92fe84830a3c4db8abb042f1154001421188fe1be2103c45500c230240e083a2840716ec51b41d9861a00fca4541d7a46a0dd48fa8226835f19bc66c414b829644ba0d2d3750005064e52d8bec822f0414057822901b6045c54982dd132d045e2888c9e81b726b416e8af8811b15a42b8823b065101d64d58e211559012616e8bb68067315c9c440278d16170c39a4009801200b40148e65004e46341f88e6a801300240138033009200c46d38dad084236c48c686231b5d012600480331bc610846f38ddd004e46346b54033801200cc0188ddd00921edc6f34049804e3172019c0091b4e365c27e8033004e549c20d8db10c464c8c6d7402581ae009404687ce801300cc004804900ea036c94b40759182216c4164049801200cc98386c106021e72004c033004e4c8c98f930f0ade002402480751afa4ee46bd4049a82e35fa004c033261e15bc2b4802718ba4c7c991856300e6013452f9345126a126c0ec804908520e942078025022e002462384ff023e3d0c0188e94823f0d8408f404988324ee403640339caa4c340198419260e505c0248e55034a064c0199307261a505c49c8c5b008e15342a7883b035e01cc89a83b0835f395498380271d3900ce0eb8e55034a064c986802722e24c1c2b4856b0ada15bca0b89390fda00cc62d8429035e102c02384d50ec246942ab8d7d08e250620d7d1710ade15ac0d78761234a24d48798d7d1af6105a0d7c4ff008e06bc00e8210835f293c0d78d7c8067080c01980311cc1080e734802f1d6107f6725937a83af33dc72a41a5834a4c1c72a41a58956009c10141939cbe00cc4144145a99e109a046c08d03c904d63eb8ce125f10436a8182890591042e25884df01f902861ca830680df1d341038bfe809301b449a843a808f02449ba401980324c34186401980724c34a4580bb00e6011c8b78039008e02842938419003205140fe8c5d12c202442324047809200e40378047034a00e4050806f0096085a050c019028a4ba202fc1d711fd003608387c70622096c95d800d0459000e02f8fd900063f5408580a1261a3f72085c3f31bfd017e02f93071bfd017e0508fdd0b2a0164a95810d1fa6017c760810b1f56016412180a11fba533c271864b0b2a515413b85a90af63c7c12486ad0d6617742f194b7026904360858fab00be3c7c760824900063f540b0847902222492085d3071bfe000c7ea83e91a0e3efa050c0a102164c1c136410b80be3b0478f803300063f547d581610b121a844fa8fd30cb20c24170848519ba23fc3fc931b0f761f0c3e0800f021a042c3e9879311021fec002855f0cc60d1c5bd81ed246a159431d830f1022205421a87f1038e3e3419082b3050d028602f8ec100063f547d581610d423c7c2c48033090a33746ff825507e61d0413a8ba50ff23f643e187c1021a042c0fb94d90f26220473980050abe0384278923480bf321c991826d00be3c7c7ec858300063f5498f8fdd0d3a02847d1930b112a1f143b240a180063f549918fd9263e3f7434e8fdb04da017c78f82fb1f6e1bc46a380c880bf000c7ea80a11fae120402f40a18142) (ReplayFast.packedGroup 6 0x4ccc48d84e0810b4c8c98f803f18ba1124001930f0afa15a4a93808f062e012c9bd892d04ce0ca408a847b010a091a194d0850c4a421a133cf3f20ee408c748907920ea1bbc1334317800609fc08084b3207a12ec18b809b13624f4c23d851120ee099c83c4007a0aa4144003904c86330c44351430186024c7c255803f231a1b02180c311263e12ac10a803f063229d41a2830102360ca45418d8b0e5210642a84345895604fc18083188623163ca8d430183564df2116c58f0b89084e360827f0295039601f8a531965000612a9323000212ac98f800d8d821a8c13c814a80030004991931f190e1122003c47b1045000617d803f000206a4659932304261094211841d000e00348148f83200e41dc834831108f61982006c0e5001a3dac801900908263ffa072cf6d204640ac209901e801b160434f800d1efa34247bd400d8d3e16040068301111e1bbc2999078800f084c7c09027210a401435e9075210e419c2ce863f078a1cb42eb8cba8003196412a932306da048c10980011e5a3d147888f29108a1a7c2c0800d0b3a0c4418087f7111e321c3808347068a4c2c7a381f3013617c437783b51e86204420c883f1e7a12241e18cbb0e59000699180e5000200c47428e6d1cfe3a5c18880070f9208b2072c58904264c8c07290071ed63fdc73f859d0d3e4c3c643856d2012099c377900508323ffc398852f0a36459c1d440e58b12087c3dd932307ee4c8c64380e52052107c81540e5990e162410f87bb020e1f1c0728f8306221cb434c9077039e414a072c63f0b12087c3e187830f761a7c0068ea3196a39b47c286ef0dda1ba47c0861d08323dec5f1843f01ca159a1fbd07f1efe003407e43a98b12168410f437983722b6219cc6ad0cd60afc505877684ab0924039825480fb42ec241401180fa00442ec43018c7e003462f42d7807e24b2154c277050739049d34269993a26ba107d1d717fd04de8568d6d166501162c991710842106c2128269190e3954022820f0b12087c3e182831caa162410f87c30f0632b42b380eb032a04da141ce311b82121c489420f8842106c7268251120e38ca09bcdc30fd236e2022c425190e395413484210836164c6ed8db51bd2378c03f8195026e121c6ef82831bca463400993171bb201142d495470d721ac42ee8908808b376c1e18dd1041e0114639810f1baa533c8e38712850716dc2568c5d092a005c22542698b264c3c62e84251b66365c2c48d9f1caa087c3e088810f76206c2108dad07ee3654243841b1b4a369c009801704d236bc98b8da3085a32fc6cc82830d2e551c2d480b508690a0e2c483390cc636742b294cf09c61002134c589043e1f044408c210c7211c41f184951b45066e1808ef682ef000c0dc934682cb0fbc1f4901682ab0e5415440a381ee028a056ca290fbe25fa051c05d01fa057c130409d98aa000a02ece151bf25364080809d0146106c02e40a38b1a10a413981550b9a4dd435b887a814314f4038409d884237e470a805d8c523872024c68b219900a6014839900b900a602e818f015a2e6c4548bb70eae27fc0fb804911822fec63a86cf05c62054407878b1062224453c80a1037a06ec0bc817717e6028c29181650cb2312437d85ef0a2a066c42f91f901ea1e14014809c82cb1dd40b2942b24360fec65c8bd282cb1b6c49c8bdb0ebe12ac1bc8b148147024c22a8ca08143017405d80ad17362fec4548c75176e27fc02482e3101a1ff497082e110221e6c02e80a1024609a41ca8a7921621c0c05181651d0509a65cd86cf05c620343fe83570502203c448875709fa06ac91d92f681432edc4ff804905c620343fe92e105c2203c44886cf163e13f4050913e8337230c46c405d91522edc4ff8049015a2e745cd8acd0d1a20343fe826917f6489c14082d7102a1eac9c786cf0f1605cc0fb896d12e211cc1d48659189217c48f4819b021e11543ab91f923f603c405f80c105060174008447382e6048c6bb819a87531a34239880c85af27fc0fb85ef034a11543ec83a9015505960fb839b16fe028c0a3836b01c20592134c8a9176e02b45cd89ff00922b34346880d0ffa20543d58b9d0ce205cc1cb86030e1e24f427e86c722fa25e41aa40ad91522edc3ab89ff0092115405682d70156030c26b8b7f04d229e216bc9ff115201248cb81a4815b22a45db875713fe07dc58a82d7179e02ac5e9928b044a02b453c44438b862e5a079c1f901e50e960fc84530b460e943e8437d82e6185c8f4837c86033d148469077060242121fbcd951b5236cc1808d96836710942c98421261e06ca1ecc23325150f5e24a83d6842708341098f2887472b246518b7c8647163c191432d8daa1b4c3af893882ab23d431a4075a56e0fdc961838907761cac0e681cb00ea055438a88c10bf61804a1383a30ab211041ec8257058e348c0a594f1065a26ac5b6833b01f90f6697c87d724d6182487640758ad215c42b9857507ee0f649ae807511321d8c88b83a306f60734221407587ee0f6403985590b9a01d425b832d8b9a052ca7885bb1fcd01d62e685750ae615a42ac838907720eec0e581cd0e52129c0858ce70b6617ac12b832d00e90f662ac83d926ea22a403985cd093212dc2e694f10b7641fa0aac3f70ab2106c2128593084230cc46085fb109e2d7c9ba9427074601cc0aa86a30933)))) (q (q (q (ReplayFast.packedGroup 6 0x11b4985931b03d2293431986ed00ee1e9a0b1c2550002396c47f87bb106a1f0c2c487c111020e9c748811b1d2e3a640f18e8b260e369c8c68013262e3a340218017002a163c42e877b103612aca6784e302c63a3c20c84111d2a44cc377872f07a2318c28c85a90abe18ec2228e6d089a309a0b1c4e30caa0fec9a084291cde146c276835905f22c8c4718b5a828b024420d94cf1d1e138c9a0830d053639ba08dc2550002396c47f87bb106a16243e08881074e3a442db811b028a12546a5841f01623a620a2c8ff0f8222042c48b751cfe3434985411b8002396c2438e950842107c74c41099d0a040412a8deb04421f043fd87bb0b0616dc02c820d02ba28cc3628d4b244a005c5fe8e91078a11f43b48e95017e05c420c84211d1e3a642eb862513f229a42dd83750691034612a8111021e03447488e7f05fa4c340848e9301ee12546a541099b4e3a2c0af8e8500060eb412f886d0f82131468a410182024c346d3410382c23a12080c255124a04040af8e92820303dc74b8c4b1d090346084811126763a42067c1ed06de0ed2066c6cf096902d645f8e2507ce38ea058c073049201640be409b8c060142035c27f02c611ba028c0b1083623042c98421190e0f248b880910026026c9ba90d10bf60334028935d26ea1854763846f04ee0bc412340518bf64dd446087cf087607540ed80b516be44cc02883cf0c9e194c0ef84a509c2238c03540cd8c9611a42e880b59a6a093a04dc4210f96164c1e480170026321c04891710162109420d88c10bf6026c9a682fd0202234caa2887b028a1d842ab81cd1bea38ac07b8659054204a474082af019a530c23b835e813702c421087cb0b26106c64383c922e2024408285fb002e23042f7830d06da0dfc04d8b5f0e7e3a0405a84f326b62dd42d788fd2ace1824022887918aa069c5d840b58b26321c186829b06da02448b883c9084202c421285ef299e034414380eb020605fc14e80cf016a0ad42d483f115b5040e4d089dd14020c2c4f240d188aa141a04dcc870b26106c21280b108420f248b880910f96004c2b9864f0ca6195417884f3013621ec0a2876107ba14e40da8ec7008a11dc655850712b5026ea95819f0d4e026c666862b207102c62108c87181d01ae13f806a81230c24042c3030e0a0a6c2c99171010a10842128091072a02c407b85cd0a7a21ec03880d081630c0c042839507120dfc2c99171012217ec382829b0836489400b88c10842109432c84b701a2040456a80b1180e5514066410189e6062499e84d526750346237893b1b21033685d80cd01d613fc3b08455018e0272066c9b3135e26c44cb89ad137225fc3688179106d02c62fd88c11232234c04d80eb132e326c0188d388137141c01884551c763a5c07383ec812309cc13f4085884a164c32d406d88a200a2035c70d04e211ba02fc58900bd01a62c48402808f037c02382ad01a2001c05984a9020230cc99982490122186429a806905be1f843de852d0ffe026a034c047000e02cc08080d12666024430c85351866021425491e700d2114481e8ab10666288a034c047000e02cc08080d12666024486884190c32210429a8c33251602149548aef232212a4228903d06c2253418d8a5f035e4b1a023c0b30f3a033400380b31866040403484a900d6011c3b0930d020501ae03580cd016645bc6198101095202c408d806d081e103413c82970e06324208dca5f0bcd02c660d8d7e80d702cc619810100d201ac9c684a901623b6408d8a212396082c21e40cd819a106c06680b3056103360598c33013e001c080806b00da011c97e811b079215ac066411b800e02cc0808047040a016408d84210aa605f698680448237092414740e381c606541be4115973e1f6a07dc28906fe060c1598e36819348ac0be829501b20b5c97f40078166040401c8c5d260e095400080df01923a647a3908b1df233a42c181950f1e001c84340c9a60e095406f80c90832107c74b8f450ac241a2064c00104aa4c1c20f80df1d2e3d1484288731ded023e38d86f6810b1864391407f94960ccc59840318b7616fc0a5400d80c20e92003c41920d50006000803f04aa4c7c0039323261e31742b4857d0ada003404780850846106403f80850de23d2474d906d064e03240188731086e063c1b987bb0f7e1dfc2a7851b01be206c7cb91670a2e348483d842b05ca098c045846b1bc1023e12a8001007e31740478423055501fe74c8f47211641ac03f853701be145c2318e3c811f00fc62e82ab011e00fc62e908721964c7c847800d261e15f410e87c11102259407d9078811f107498f930f0afa4c8c0478f49083a3cf47a190d310fe220407d8f3f08f653d207dc11b1c59023e06487bf10fa17d42eb841f20d1003601f8c5d26462ad2003d31f000e4c8c00640859202151a003d31f007e317418280070096021c4964007a63e4c8c0428212800309540038000810b1a5c18c40078602001c01f8c5d2646420420f907e800f00fc62e80e500064c8c01f8c5d261e15f498f80850352108c20e82fb01f609fc457809b293e325c10e802d0f7620d46f0800707d6401c83b906908f61cea042c03f18ba023c04282a4811f4c8c01f8c5d00061064047827f115e12ec86186251be5023e20c82fb03564c3c2b48215007e145c0258ca5022a091c86880d12aa2) (ReplayFast.packedGroup 6 0x28c4ae80db022e2bcc1e180e308f900ce07f94d9006503fe33880fe80671a04454844d08f10076091801d0066045a226c1230b1653cc29e844d00e60b0c03883190502045a23cc073054a0a04a568681024622a423c8071022d11e6152828b295a00fc294847889070a1423ec2dd152511e646e954c88ef1c4ca67841d238d0d961d080c306c911d601f927700420cba1a8c60b088e2e2a15fc24900e20a9415f8e22816b19f418f86210fea0d4203bc8c100ed026e05a809a83fb02d40fe4051816a0142232c0b508c9027605a809c81f7230407d406d816a01b2035c0b500d509a605a8268815b02d40564137816a04da0bbc0b502ed0de605a8378874702d41d14029816a00a2239c8c119cd047605a811c865b2304196438191820e020e8c8c103a109ae05a826a83df23040f74471816a11d201dc8c10075069605a81a4804f2304013446f816a300a06dc0b501b511b605a8b1c822f02d408b43b391820eca012c8c10049053e05a814e88d702d42a54469918216e2231c0b513e1041605a8104889b02d4332425d9182097201ac0b50069112605a89aa877b02d41de4229816a08a2222c0b526f510fe05a8ece887b02d449a443b816a12e221bc0b512cd10d605a8ac8885b02d46724429816a2b8220fc8c1158d09064608240882702d46be4411816a3532207c8c11af5103605a8b6c880f02d45764403816a241206bc8c101ad100605a846e87ef02d45e643eb816a2b921f4c0b511090f9e05a8ca287a302d44ef43cf918234f21e2c8c114a90f0e05a8976878302d428343b59182320a1d4c0b51a1d0e9e05a8c9a874b02d4568437d816a33ca1b0c0b515590d7e05a896a8697230448c4349816a2aea1a3c0b511390d1605a8ad8867323045af432991821d7a193c8c118290c6e460954486332304aa44317816a3152187c0b5139d0c2e05a9240860302d44eb42f9816a4d1a178c0b529350bbe4608bf085d702d485442e5816a4c7216fc0b521e50b0605a936a856b02d49ba42b391821cd2104c0b504110ac605a898a855f02d44de42a7816a232214ec0b5118d0a5605a88ce851f02d44d44285816a265a138c0b5135d099e05a89da84c702d44f0425f816a26b212cc0b51309093e05a89c6848f02d44cc4245816a26ea116c0b51399088605a89be843b02d44e44215816a27ea109c0b513ed083605a89c0841702d44c44205816a26520f6c0b5142107a605a8a0483c702d44d841e1816a26d20efc0b512fd077605a89d4835f02d44ff41ab816a27120d4c0b51301069e05a89ca832f02d44c84195816a26320c4c0b51305060605a899282fb02d44dc4163816a27620b0c0b51429051605a899c826302d44be411b816a2692088c0b5130d043e05a89ea821302d44f64107816a284a081c0b51411040605a89ee81cb02d44c740df848a1a541774007800e3a82069c007252d012602485a906710126024866681a308040c0851f072a077205ac007291d02ce20c8e12808f3fc47f986ef1fd5001e0038047260e02d40598fb50c463eca059c0b3016b01cc9068c5c81674c1c003804701663c943118f2681674c340238007016a02cc3118ff4816702d49868047260e15fc03982490166001c06f869f043a1f0444086231cf64f4c3c78fd108323fb40ca85331d9603947f140b5a61a011c983857f00e6092405980df1fe23fcc73c93d3231e1e3c3e087bf1f9e220443e84191fd646dc37788bd01ca15946c68fe080ef09e42d988d28087010c82180770136412a03bc5ef1569010e0238fba808302d4713400f89d22afc640400580823a4c0008e5b0206010474980431d3600143508e84800b001474c80011cb6010c74d82551cca23fc3e1879300823a4c2428e53021e39fc00787c111021eec40d82851d22157c3778e9508323a3c12c94ce800b000472d80411d26010c74d82551cca23fc3e18793090a394c00780050f8222043dd881b0b1237ac2f78e850d421fe42af866303da1d341ba85650836136c2038e8e8087000472d80411d26095473280431d0a000c0b0825f01a204043e084790ff64c1c7488da70c920fa474683230b4e1a5c234834719fe179418784ea80873a5c0208e93261a0fcc6d340418002010c07b930d1a963a1472d8043244a005c5fe8e91022201dc74c80f71d2e39942c1930d1b4e095428e82c102121eec74a800b0082206c20c8e6d1d1e55442eb8b8480ef396c02180f71d2e39942c1930d1b4e09540488e8505fa057406881310842065a021ce651d3609542c480431d22034c9918e5b03c223fa021ce9b008601da069ce9b00ef046c74b40439d36162410682552646396c62d88ff0f76206c0a28e99008608b42cb8077090e3a5420c852f1d1d010e9918e9b04aa396c47f87bb231a005c3e08881008619549838da70ff61a5c742815d068e0c3c39f4043a60e369c8c68013262e3a3402183c1020e0054460932318b6396c2c4820d1cfe0244087863f05d64bc474c8769149a0d2c1878e9508323a3c2eb8081054e39bc73683112a9a23cc35c864d01a501de0008e5b1d36046c74b918d002e095447f87bb106a16243e08881074e3a4403b8b7508e239fc2b9930b0d2e08b203bc0011cb63a6c08d825511fe1eec41a85890f8222041d38e911036041c255848b028a3a640b18e7f021e4d8c31f82eb25e2)) (q (ReplayFast.packedGroup 6 0x1cc03a807107850266010809901aa09cc2db80c701450356648827c813309cc3cc87b501aa0664141829b0131035601085b72552028e15a80770bde01d421b84710c160b049cf4021814609cc01087991a85028e2c5801d11ea14f426481a5187a076c23940218d16162c2e0936d0042064c05183dc804309cc3cc88a50d164db401080c7034a0ad417c93071171031e3cc8baa804300fc1978021081e02c615a800080fb1a5c2e686dd2a8d01de03e807703da02c407e84d1032d02c603b81ed0162043c1a08196816301f403a408599ee09fa03ec60100fa01dc058819e80fb01dc2e6807c80ef17bc042807703c200742df8075018e026c31840c7821e223440b80f9032d01de0428077018e4aa415a80d5260e00040dc819681ab1b04020859122e1031e03b8085018e026c0fe8040818f021403b85b704e617043cc8241020e01d43a4821d0c1a17bc08782f1034a18bc2208883111a02f48918817057248d4140811b014f02ec2bc4077810a01dc0c980a70d8209e432585b30671029e0c9868b26da162c2e09315014743b42fd913280ef01dc04281dd192209e413985c10f32090408387490b6e087430685ef00ea043c178862f111a205c0cb8333087501de04281990bc2028c03b86c081470664145829b04e60a0c04cc27704620122042c08d003a021404c80f7014613bc0cc82831bf60a6c56581ee8147023400e808501324c1c13b80a3045e0772051c099011a02149549323056a023400e80990d721ac42ee858b0b82117431c80f7032e12ac34b88a918f20c34251810f02360a7c00281070666449c81685011e590266046801d025202340429417013222643b1911505362b0a04cc09b011a0074042940d03ba065c0878333127212ac04c868919b206bc083912702360da41e88395202102660f485eb25525334109408d8136000a042c8a905e101f675b81e0809f2224148845c8067013c16a801d06c20214373807d009e00cc046829504e244e41dd884f0772100c3948727050a10340e5817b02d2218c22487fd290a0cac21483eb05c24b8a046c2cf009d021603e8033010a0d1caac837c810b05f495b827080fb0eac18b4055803a1c22027c04f00660c5c89c805505b6087202ac04f05b60c5c427804f062e015495b837c80ab091c0d481f5003a0d84267804f068616f43a8831702f6143c4338863085a09bc3fe87190cf609140d5807b21f60abc170817306e60d52027c04f15d20a3c019801d02960c5c22b840d0faa218c3fe805315be4adc03d83bb109e0ee420384290e522a3c0e586cf02e60dcc93a835480a71f54433889b0fe2133c3a8833b028e4fac3548c6d1831013e0199139062d00ce1c48316803b00744548316803b013c03980530066015403e9389003901f6335867305fa125c5f6808d14de026200ec0550d16014c3358673004608e423a801d11d200cc39e883b115202bc1a28d0500e648c41ef83e907520cdc05384c326cd015600e80530cd619cc01188e9115200cc682804f0cb21f5c02a874704ae093463f810d0e8a1d8414080d901ba0e5412e92fe809f0074029804f0d5e1ad447480c70c26209a02acad30d86289c146831a809f00cc03988a9068a02bc2638e26803b014c0198733003a298402785b5104d013e019805322860074945873305860b1c0ea81cd03b60af439391150512095c03980551622489400b803f007a238404284bb078640f200ec733003a0a241bf8183047e02e4150401d803a014c01980e30ce6191c8a187330dca01f45b9828d058a035406c89d31a0202e4152401d8066014c071804f1152450c25587330d8e196437186df104e16cc11d801d058a073408a80a30632090a08ac95512a50076371803301c622a41a28073050200741ca829b1d8a045c81e815d293d0076145828101c6014c36f8827047608f4371801c81ff148ca8a40a3815e08a41a2807307d2028c55e401d915201cc07f8303007e097400e813e81ff1ccc39386ff11c1013e3ec828d0512014c32380e30dca19cc537840b009d038e019924281bb0fa411480db127642dc24140a3874a46bc051849d067a504a051d2a9175e46ba029c0ff00661b04a0b80a3060a0c3401f8119026a338411f92770512014c99b88e10ec22f42051c0331d8a03fc45483451a0a08a4a0b893906da0dfc1ca80db090604140b980dd058a0a04051922681bb036406e896f0ec22c4430780e281ff22a41a280331a0a08a4360941712721d1c12b82c3058e043414080bd03b6036406d8c3d073a1b3c024836d072a120c0828617022a051c57984d515e9012618282d7061900ce0198049007e046417d80ff047e53cc15140ff8066012417d82ff05160a2416b82d3099234a2024d4d90091038e5cc81e0809322a4024830d072e08a41b68c790d0200cc170834501fe16a4a1382a50502038c16d82d9028a099c9c781730145038e45480e3090503fe0248c79115201cc186839704520db4340803300e2120c0718281054a53cc16140e39152036c0b986cf068a0b841a980a3900a1eac11380ae80931a0401988a90b1a03dc335867105fa008c15582a10a7a01cc0d683e907be0d12019c8a901fe00cc18483030b1a03dc359866b00920db41bf8395004631fc1268a6117da237c0ed828105320a6c1cf8073020a0d1436383c5057e) (ReplayFast.packedGroup 6 0x2cc00541198006026c08b82b5255202149c394d91a91045e00180f72646163ca9584d5231a004c00b9315022a112c048411587ca3afc0ae8fa68057000c1f280f72646163c075952b005613546f884ef1a0d00ae04d805f0b0a00ac2c7952b0d2e13544fa918d0026005c98a844b1f8103ae232800280cf3834023402d98a21192004c00308020694010805f0832163c33f800900ce0f2400a802c80cf3c842ea8e74805b008415281a521a20aac1ae858f261e19fc1e486b911c6004c13b874318265222005cf2300be161c702802d043e1eec40d842b1f6209fc005841d1f9a32fc7c782990229002e79185871c0a00b410f87c30f061dec73b800301d6440400593231a62019a08ac27f29b20aaa04bc4010005011e0fe8117022a3ecc023808d00bd011e703802d0bde025c73c841d08463f3c0238c66812f3fcc00185ef1c0e09d43e187830f26024c1f6872100fa025c7e784191fd5045608a8002822f000c79281158136188c02f40979fe63b24243809682272e4c16e8262821f120c16d82d9028901a6991810f00d212b420e930f017615a446e83db21a203b613f803280d30004087862b021e4c8c20e84231c1a03b431480692146427c8388e4f17f205ac0e787c3212e217423d84e508a2144a076d3231c1a01a405d8423083a043c37386292146427c8388e4f0de603b40b5804307821eec14c84e310364d047cd410fa646000c02f841d0846383425b827f00d611543118525008e05f2085cf2507e2374a07dc58b0042537c2778159092a109a03ec07d263e382c991810b1fe501f6001805f0c4603ec20c800300be161476882230f861e0c991803f0cb2381c7f58e79008e353c03e818f08f632cc7f040fb80064c8c02f86231cf23f3c390800280bf017c07d8e08821b3c3401b405f80be4c8c086405f81f6382402f8fe907de000a02fc0fb1c12017c086cff102170fc4001405f81f638247da8f2704ca3b2c07b858f1fea54ac34b805f1fc60f24009931717a903ee9838ff1000610f467c40f9864e13dc20c83b481e709c4032811081c7030407a40dd8dea1bcc20b40d581fa057c06a40d980a2109400240d580ba0132059c6ef01b1017698381fc809b385404d8e1d0166375c02e80d51b3e4c8c04d804d1c3e342c70c8e1d04c20366243807c81ab536404d8e1d0167188c70d404d8846375c6cf809b1c3a1c840594025881e013401240d38b821a1c36140cd898e059a04ac5bb0e9e134404a888d11421aaa04ac78d0f4218440e0929c8023143c897886511221e9443187fd10de115c3a5839d177e4e3c0b986330d9e494404a86fb0c7e050c1b2801106d5031e338875b27890046060801081630e5c056c3990ce20762053c5bf0405024601c8090809f0dfc02740a586e60332024c04919f902162b580848037006c16940a3803a0d2204fc09f006502862db872481330dd40c24091807a345a045c03d050d009e2e08026806f00dc23740858aee0eca03ec587231e134c8e94077807e03ea03ac1c909e901c60568a3480971154223821480930efc0104029a19206f407940218052138401040298052007430080730006100405084b680530234454802109b2012404280210d621ae42ee8329255e012c03892a9056a00a401f8e2d0af204fa014c6b10d72177419482730b6e12ac1848c79103219543028029084236aa038c04b0042021435886b90bba0ca4301827309560bc420885ef05ea04dc16880a70779012e01080850d621ae42ee832904e6162c14d804b2ace0bd467b82f304ed012e35c82730b1616c40f74049810a008435886b90bba0ca430184ab009222a402584ef092a4ddc03886190506554413b40718bde0bc420885ab077a2de416881368097021402488a90e66181401083d50d621ae42ee832904e613bc24a849b009644dc0388283159501c630d84390366082404581e4809716dc2f7829b03320bc40ff82f8809322a404280210d621ae42ee83291032064c1398049009602141e582a90c06008404285b709560bc43aa80710a86219c40f83f900b209da038c2f10822142c185404b810a0ad4025928b08a20bc2025c0210d621ae42ee83291032064c139804985260a6c0f740298bde538401440218092026c038808d0042012c2e082730b1617ec03a80b10372108404891330662016a03ac075013601c4000817708364342038d3070091012e2c5801d0a7a01cc0018071080101260108041003a000c7628400808307f413f40218c0201d403e802104f2089403b85ef257a03f44a680a506021d540cf87dd00960b7c0698541046601046b8829b12a20c0c024866d2699010695482b5088a0102010c09900fa1cdc1d883c700ea00845328b0103b6331a010c075086e551c2d485b700ee17bc07e8021129a02943ef939f0a82182c9458112813301f403b81a50c0201d404c85b70e6e551c1d883c708e60f640ed8ac51602042c010894d0fbe150204cc60100fa07f40cf407d80ee1734039807d00ea228c1c18fb307e637e203ec07700ea053c1c140778c021c2403b897500fa01cc713407d80ee25d43848279046a111471340778e1201dc13c940d046e355c24f85fb0c3d01de039809b0002000c03a83788043162c2db80770bde01f401081810b9a0ec403a81ff060218344a481a68043162c01080990a7a))) (q (q (ReplayFast.packedGroup 6 0x29c2033c023007a08140348067056101ae919886511221e9443187fd0a1e1b3c1b9938f182244fc17081230cb20e241834069807204c408882f90919019e454803d040a00e4098923310d2221c43288910a7e008401181a903020b2405281df04b20e240c5888905560764204843f0e0d00f601c81310a4a10d40cb80210dae008c0d4860d0a42031c3c4818105f22f0a011c023040a14940cb80210dae00e40988521018e1e240c0811109960e5c0db82b109c20964286836f208d008e01e819726b6082c3058067007204c4034806b077e04441ba8db70b6e16fc0ef8c71004501ae01e819726b6082c01c813103020d444468817246a0efc0884069807a065c9ad820b0c16019c3a48069030201ac0ca806d00eb19ec1ce86cf06b60d3c4178849059901ae0c0803d032e00e409882b1098a0efc0888345140637ec0c44069807a065c9ad851b0ec2007401184d50aaa119c0e581cd198e3a242b485c32aa250ca011c03d032e0efc088839b0ec24d6c105860b0a36019c3a482ad032a17ac1e68069004616dca0681890d0601ac1a786cf00db06dc12c406b829a1a0c1e6884910624804249842f095611641fd80750aa9008e01e819726b6082c30580670e92008c31640698c16138c01c81311116220c41887fd085e0fec3f191c7244e0962011c0390262008c28882b0804700f40cb935b04160f341df811107361d8428d905d0b82170c19382b1079a182c3a484af20b203dc0c8906100461ba4934818924021a0c3854067888e4724105403d8a7e119401c83e7026206dc30782588073213c1cc8205072a02ec158803900ca149c92e803d01ca1dcc2828fb9202a012e17c804b068901960108a52807b00f412c80390222065405d8d6f03021974032806d01c90196282820f1169012e6fd8300807b0e140648d6105f200e408881970a1611948d8403982221d241b88259007200840cb84370a1600f405d80650096529c105854910c6448c0aa8281051244940d44065a4560be2025c0bb0072065c2858437004204441b88259073625cc8cb80e50352183423282c10b9e2f2c5e18e451156218c0c085bf2246077c1c0815503120a0418a82b6807b02ec0e680bd086e065c088837104b20db41cd8749256a251c0a0813d03520be406b860d294e15248cd88bb10c61bac891834d0576089418a899f031100e60888371007100de3a48111006e04c447b81790073358412c403786ea05d447b402b8cfa22aa008c011024a0bda008d12f10ca1e940fc80110256304200dc36d015900661c880ac8027004c1c480868027004ca6540018032000ca6c8019083a108c01e8425244a00040158309296e2dd423b94cf0ad2471c99b801b04fe0b7c20f401b806602a400d80de8057000412a819b1b56028200cd4d900ce0064a6c841d056a434408e80ec80333834a6c80470176108c3e58525083a1094a5b804b0ad201ac2318019006e01a200cd4d900ca108c212803907c60fc400c83d7272a086200cd4d9008e019421184250056006406e862920bd01ae21194d9083a06d4868843d01d90196a6c841d00ca01ac08e82b48097012c868841080cb10fc2128423083a0a6405d8e0d008e14943e5827f006608a4087811f0c5618a4156850920e21f8c7cd4039904a010c37986f5214500ae5fc84bd0dde38a2012d38f18220b84a644007800e0e64001845500c9001e1cc80071ade009410b8160804b00ac6b7838b000e0e640128101112e208422a8b4916ee02542a28dfb190a19d41748bc0804b01dc1cc8757000e00ac0f98341076e204444d820100fa32bc6328009227a040c0b184130e56055c01c802480fb1d4c015407787321d5c0158007009607cc1a083b709a227ca015c0070732085c1024007877e0e642088229000e283401f813b06c64ee49874007873200ac2088229141a01f401f813b06c61ce403b83950f2a34a42b68737000e067a03ec0f708d5017e05d8d5e805700ac1cc8411045201f458d805e80fb080401f813b06c61cac8d0405f80be0e641fb82dd040a0d0406a405f872a176c1d6826080570e64208822900562ddc05d94ad19ee3112015c399020200ac5d9844f018a182c6b08113073a02ec53381f108220ab41148249031e051c02f806d178e05e421881c7075e0ff41ff8805106610cc2e9822b0f9a47ac404837680db0e5492e405f8202031405d818f00be2f1c560925c80bf299c0a38d6102260e74293810103e208040bc81c7071e1fcc423831f07ee30343b98bbb0956123c5e0402b87323584089839d0a4e299c2088229190a4a2c89e935b16ee08949be8d6f0e8a2f1c25583f70da202d452b40138e520bba004c0090006026c26f800900ce000c04d805f07e239e4074810b0b0e01f47d984b71d9230140ae84608013000c004858f005654ac099887b0396463428d8013002e01b498a83e1171901b61298ad51549019622881068057002400193230059002600480f72646000c04d858f01d6017ca9584d529b246340098017262a37c40158091187e0192015c00901d6163ca9584d5231a004c98a932300060f940158ebe80cb36e47028dd30166366a004c0032646046408a83231a0e045c03280f7095613bc24a94d900da00242fe4119823203dc70593231b7212ac001809b022e341c348805f049253646e98d9b0012) (ReplayFast.packedGroup 6 0xc3a00fc74b003e2aa402284cb0b764b74028804d1431014632e80aa809b219c44d874b0a7e008400b92c9153a011e02480b90025011622b8aa10e2223e450c40318736115c0fc874b0982197438e850b183a240c047953710c61a6c375861d069900b62dd94352a6d007e00f84570005007e00f81f908a6005c175850f0a7e00842fb813706fe0aac01d830f00a60be200fc453002e0e241dc81c929961ca429f8021010e012405c82ef01261c9c28781f90e960b9c2fb88670fe200b452488eb147a28ec1b3867d05c2132c2dd80770cb20c34091801d0346432437881bd037605bc0b88f5101de007c190402d802e0e241dc81cd29961ca429f8021010e012405c82ef0126027c0fc84cd005a30dc0308b9501de0f2c0628441165100b600b838929961ca429f8021010e012405c82ef165e051c03082cb0155009e22b806a804b07e40fa801a802f00cc036401581fa002e00e8260800b48d440a880b0f560dd428886cd00de300423f81c2800300042c793072a5609dc01e40018b1e0014188800b0792005498380fb264603dc18480010a7a09242d4802718fa009447988e28017001493583110b1e16a40168aa503a603e400b9323061a0014935802d21da163c1888aa5072a015c0a885a90f32361c0418253004223143b1868905664c1caa8853d049213fc295808b001605fc03a805a805b005c99183090242195439f858f0b524c8c00b83092266533c2c7853d045e00149358311002e094c01088c50ec61a242d4879905664c8c186836d06120b849839551082a0c4c1e78031005a05da018c30b08220be41de82f1026e210ca314017800a49acaa8858f0a7a0c443b8819321da192c22f94cf03a21afa002c58f0a7a092418885a92646001407b8309061a005c013c001054a0084292808d0842026c06c841b008a17ec6b780e7226635e41a583c0802f03dc2d48359011200949cd88e2800b163c29e800504e60c442d48a2b29b20a92002c3110f324c8c18493070b1e14f400288a51a860c94013817725ce014415a84dd270e021414b400586221e6499183090b52001435d8016800b4c1c991858f00620c34184853d0492000c1e981b900362f9ca6c837f26ca086c00293370f86039c3c98dc318b238d200bc311056a026c8c6876129b2005c250403181fa0594026401d803a22a4240401d821a0074991827e803b011c018802100fa00dc16e801d074e40f203ec055008d00c6023805500e64e2401b80470066015429282dd003a01a418c922b072a0ea40184047a6464c7c023400f806e132c22888f9027251f4451833f001e0dd41b78d5d04f628b203bc4cb1a7500c6018804280eb01841af4069806e02bc08780a3045251ec1a2405f80d200dc1ca805f11460e9c16e803100ea43ec87680ff299d01d62e68a751fcd017e034839500be1382034c0bb190e52b2032c53f00c9018e096804a8073130492688d4806f00e401b806301e500e6034803880db01cc004403980da042422a8cdf0b9a00e2036c07300da00dc1a1804c80db337c2e6801b08aa38ea034c073007b0074004403784e2115401b869719be1734134803980e638ea01bc14b006e35bc5828b0b006e00f40c78039161e1d241388a2f03e2028c485890f0aba21a48608269001a34cc0c680e3025e049c033c0bf0ed900de138845504e228bc01b8af900722c3c5498a9102e6028c582812d044e1e9c3d4879b2182012e0f8824b019900460b9874908ae143c00840398162052a01bc27108aa02740db8a2f014609c4582803916161d5426182691a4a00dc581403980723584549403d88aa09c201ccb09160a28bc2928b0f0d9a052c051826900e6131c12d8b0709aa380a01bc03704e20f2c22b8755145e09a426693e110ce207c1fa403784e2115c3aa8039014628bc69980c3006d00e613884cb00561f7c01bd2a915c500ae34b8030804b0cb42f48327129d008e4108b2c8037012c00d8525040a00ac0888039020a00f401180e5026205d41588375006e45d42f78853109a1eb440b8807114e068491a92b301260be432c87a3004a0962025c01b0562012c01180e508b2116c213819480371194015801b05f2065c010804b0072041401e813101624aac10285f704b1006e0cb804b0056044401e80390262119424691b100360812025c1810056044401180e5007204c402582050a4a00840cb82b111aa13044338863108e1ff41cb806700d209640ca848f04f60622034c525032e00e4098839711aa21bc40b88630ffa008401180e500ce0964a128387031230a40d4406786de47ac14082a28097060408887570072041401180e502620dd40258099246a22c417c8345031232146fd926d04160654144860b04b2111c03a404b807204c40888375004603943668181020a00f432e8bb500de13ec0258194805700ac1df81968057008c07282b1256e081401c83e700ce09643b7807b035206241d0860d11520604260802a80cf4adc102802301ca1b3401c813107ce0e241b991631132060201ec02301ca00e409885030a12065c29282048047008c232802326b6111c1054023807a08143a4802303521834271803902620a741538067032e0efc088810505f20dd491a91f30b8e205440685f30be220c489187fd26b6082c065912524920a040408931247e096436483930c82)) (q (ReplayFast.packedGroup 6 0x1a2426a8773007e2a0a008c0030442004c51f81f1000a1d8422a80070a4a00445a440138006131c51f400b8006088422a8007000a14940058b47286a16ec12888f11ded002e001822108aa001c002852516921d8451f81f1098e002c26a8b41002305240668797109a004459e935b227a2d0c8cf8aa08023031438f400b9de6001e0018a3f0156048c0018005025a28345504005800a002c008837f000d004600e800480170014005801f1132004405d8003000a002c3738007003e005c00884d7164e088422b80931542143c91988650f4a28fc104814701560674165816d0051004601082aa80170014001800b003a2d22005c899000a00e4005400580062d14009837b1132002c523821d00f6008a001c00300360eac17c82168007000c00280110a4a08b43a98b648023000c016400580060014008802f05ba07cc0558049015600bc013875300062aa40688b5c804f00bc16e80030eae00d45548031004e2cba018c00305ba005c01d8b59008a00c4006404589ce071201dc2dd284a43ec00682e106e21de417140358ea600be0f98003034e0d04055947b0cba091c068824f0d9a141427d83711ac20aba016c0050023002c3a9821c80172d84002c00b0059000e0018065000614fc01080050db200440178aab0a1602aa017c00300a20046001853f0042001400b8011005e093c0c5837f05220aac92d8329006900be00181fb08a20b9c4378817000a005c24884d7005e2a741998a18805f001400b84d7000614fc01086d92aaa01fa008c00303f61144173886511221e94431884d000a14fc01080170db2135c055802f045a091c008821123dd00be00180ab097e1d5c16e802f153a498450c402f85ba000c05588692182219c3cd84512aaa018c5254011845a340c123400580060074003400380761154001803b05ba00443ab8017000a24cc4978a47005e0034055802709ae2cb2017c18f05ba0b8c05588150f1620443cd82dd03ee131c025802f040d00166b7800380062a9c523803b0022101440a878b10221e6c22a82dd0089000e023800500760b740088757002e12ac055804f24c22a7426b8002809f00ec16e81f700220126202812d03ae20440dd879b0199001601d82dd03ee00440558a19000a0dd437e80491489011e00b80470ec2034c221804f039204ca023c03b05ba000c008403b802208746b7801b03e6091c1ba80170eae02ac0968ee70666091426b800d0d9e05cca2e943705c219640df8308805301645314027898e4982008c0b100220eac116841116c607dc8e0845510222054525879b0f1635bc0228aaa80231d5c1d5801706da02b4116841116c6292c6b78aab06de003426b8b310022498200ec3970051004626380aa8007000c22a8003001a111c106935b049e0044123852701761c5c00e8b1e80231b3c4768a770719001e0098755001a00442088b49004e001c5554027819e20544358e51149500460328013001a00ec0138923124e2a841b98011147d009eaaa8027099a286201dc01328d2003412384510c1d009e22b837105ba51f2009c00d0026009a016c03b0059009e0298a4b004e011ca3f402780360efc88b9131148e079c0138a1880a714945238019008d01269ad8a408027004c02492b7077e2d8a024c8a9008f00e4005802c8027213c1df83a300262a9c454801e80270efc454801f16c2134400f83bf001a2d841b981730e921b3c00b80210712012415180b90502004c1ab8b2d186e2002006ca3d055e011c599800d0ea62ce2023c00d1672011c01d83bf166d011e006852500162cda006c0b11676011c0068a3c808f22a409b400d855e011c59b800d153e55544548b32801b011c59b82af12422474898800d166500be0ae8127025e03d407880e300cd00360c7875508ae00343ac8d33005e02fc060876d024e02aa023c525077e1d8459d8047227a2a7a026c2010a4e02dc0d84047826e2ccc1579235102220543cd878b08aa28f4022c063015500b600f8b64805302b4005c047008a00a40238039147e133c1cc80fd154202ac096800a8053011c016852500420e6401492b7154228fc2a08a652a76471413d886501262ccc3d28173009a014628680aa809b06740554029808e00a4022d2b7168d00a646680ab0732011c022802d0ea200e45508a3f0a821434096827b030e00a4599815b01c20e7487040478756011c5248399155201342a0827b167245fc055404d8756011c1758045119a3072023c399005a011c50c802d008a23341d5804705f251f418e836f184a09ec51e4047899e0d0418e404588a600b201dc039005a007c5a4841108ae23e45254039803e4adc5258017005a007c95b84570a7e008465e8b31008e005a016c1a7003e08b426592b704420e64123874f0a7e008400b91c5012600b4157803b048a19f419a80ab0b7600e2016c36f02e601e4055401f803e069c016822100360d04267941300ca091a016c01b0e9601941238017004a14fc010817b099e219ca658389009230dc043872901720bbc122401f803e213c466802d168e007c00b831d120615041b88b3900630bb43f28c1302a60972016c04d006228fc26780450dce00b2018c045006202aa026c84f003d01160268867113616ec022404d899654ea022c4cb003e1d2c373853f109e09ac00b884f00421a9433c867d08d2) (ReplayFast.packedGroup 4 0x14000805d096e000a002c0010081000e00383bf001201cc003800500060b94200809700661dbc005806108da05f40f0806b04bd002e02a8021293d0026427800780e600f4002814b000e005c03985cd005600340058008801b0e5406483a90085002e0028068800f052c0018753006d00161cc8003000a02c40a584cf00160a14a9d886f102e30d4003400b800a02c400592b7000602c40a584cf006e0c740f18c7722fe00cc1c380da8017000c0a58341000f4adc01b40058a4a000c54b80b1162a04b400292b71515001629280b129e20052001c0070036001451a8457004a239c472800b003228e40068a17246601ac516876f06f62a1c001400d800e44c4005c007000a53c4053800b109e285a005c007000a01c43b78a2d146a006c22b802500d64adc51c4007800a28d400d8037068a001ca78814b04da017c0074007806e001451a8021003602c451c955514a6285a002c3bf00e60d140044003800a0efc05580070006001429282210026002c5a39435001a2d043f7889f0f3e28fc0f8806128590036001800b168e00141108017001a02ec51f8821164e4f0c1ca823500990036005800304422a840f58b47000a14940038b49147e2084593942521f634b4006400b8016000c00280111682))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28786 : (runProg 6 (evenMask 217) (s28786,get4 s28786 0) p28786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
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
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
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
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h56 h76 h82 h86 h88 h90 h92 h98 h100 h102 h104 h106
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u34 := (R u98 Z1712 98)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s28786 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3593,Z7611,(R u1 Z3 1)⟩,⟨(R u79 Z788 79),(R Z4888 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1892 u38 38),Z5855,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z6800 u88 88),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3823,(R Z7825 u104 104),(R u1 Z213 1)⟩,⟨Z1023,(R Z5043 u76 76),Z1023,Z1023⟩,⟨Z2148,Z6152,Z2148,Z2148⟩,⟨(R u63 Z3036 63),Z6970,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4170,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1333 90),Z5257,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2351,(R Z6475 u92 92),Z2351,Z2351⟩,⟨Z3214,Z7163,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z648 79),(R Z4736 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1532 90),(R Z5636 u106 106),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2543 49),Z6691,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3376,(R Z7379 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3656,(R Z7662 u92 92),(R u65 Z28 65)⟩,⟨(R Z888 u26 26),(R Z4916 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 (R u98 Z1967 98) 102),Z5970,(R u102 (R u98 Z1967 98) 102),(R u102 (R u98 Z1967 98) 102)⟩,⟨(R u56 Z2866 56),Z6834,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z275,Z3864,Z7850,Z275⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5091,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2236,(R Z6222 u82 82),Z2236,Z2236⟩,⟨Z3087,Z7028,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z452 65),Z4323,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1367,Z5308,Z1367,Z1367⟩,⟨(R u102 Z2382 102),Z6590,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3242 63),(R (R Z7210 u82 82) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z695,(R Z4761 u106 106),Z695,Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5694,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),Z6720,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3439,(R Z7490 u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,(R Z7714 u104 104),(R u1 Z91 1)⟩,⟨Z965,(R Z4958 u76 76),Z965,Z965⟩,⟨(R Z2028 u104 104),Z6019,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2927 49),Z6870,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3915,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1176 u88 88),Z5147,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2254,Z6286,Z2254,Z2254⟩,⟨(R Z3121 u92 92),(R (R Z7088 u88 88) u104 104),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z512,Z4450,Z512,Z512⟩,⟨Z1413,Z5458,Z1413,Z1413⟩,⟨Z2465,(R Z6632 u104 104),Z2465,Z2465⟩,⟨(R u127 Z3261 127),(R (R Z7273 u82 82) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4805,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5742,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2682,Z6740,Z2682,Z2682⟩,⟨Z3493,(R Z7533 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3756,Z7793,(R u36 Z159 36)⟩,⟨Z982,(R Z5007 u76 76),Z982,Z982⟩,⟨Z2107,Z6095,Z2107,Z2107⟩,⟨(R Z2988 u26 26),Z6897,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z354,Z4034,Z354,Z354⟩,⟨Z1235,Z5210,Z1235,Z1235⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R Z6375 u88 88) u104 104),(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨(R u127 Z3165 127),Z7119,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z581,Z4630,Z581,Z581⟩,⟨Z1491,Z5504,Z1491,Z1491⟩,⟨(R u49 Z2514 49),Z6655,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3296 127),(R (R Z7308 u88 88) u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4848,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1823 36),Z5828,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2733 113),(R Z6759 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3546,(R Z7554 u88 88),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3602,(R Z7616 u104 104),(R u1 Z7 1)⟩,⟨(R Z810 u76 76),Z4893,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1897,Z5864,Z1897,Z1897⟩,⟨(R u63 (R u56 Z2811 56) 63),(R Z6804 u88 88),(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R Z7829 u104 104),(R u65 Z232 65)⟩,⟨(R u86 Z1051 86),(R Z5050 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2158 u34 34),Z6162,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u127 Z3050 127),(R Z6979 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z406,Z4206,Z406,Z406⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z5263,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2358,(R Z6484 u92 92),Z2358,Z2358⟩,⟨Z3224,Z7171,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z659 79),(R Z4743 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5645,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u49 Z2550 49),Z6702,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3395,Z7393,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3668,(R (R Z7670 u92 92) u104 104),(R u1 Z36 1)⟩,⟨Z939,(R Z4922 u76 76),Z939,Z939⟩,⟨(R (R u102 Z1974 102) u104 104),Z5995,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u56 Z2875 56),Z6852,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3874,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z5100,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2241,Z6234,Z2241,Z2241⟩,⟨Z3094,(R Z7042 u82 82),Z3094,Z3094⟩⟩,⟨⟨Z466,Z4338,Z466,Z466⟩,⟨(R Z1389 u92 92),Z5435,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2390,Z6595,Z2390,Z2390⟩,⟨(R u127 Z3249 127),(R (R Z7220 u82 82) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z714,Z4769,Z714,Z714⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5725 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2624 113),Z6725,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3455,(R (R Z7504 u88 88) u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,Z7727,(R u65 Z116 65)⟩,⟨Z970,(R Z4964 u76 76),Z970,Z970⟩,⟨(R u36 Z2037 36),Z6031,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2946 113),Z6876,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z3975 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1181,Z5170,Z1181,Z1181⟩,⟨Z2258,Z6330,Z2258,Z2258⟩,⟨(R u63 Z3125 63),(R Z7092 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4482,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1420 u26 26),Z5463,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2478,(R Z6638 u104 104),Z2478,Z2478⟩,⟨(R u63 (R u56 Z3266 56) 63),(R (R Z7277 u82 82) u104 104),(R u63 (R u56 Z3266 56) 63),(R u63 (R u56 Z3266 56) 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4809,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R u98 (R Z1762 u97 97) 98) u100 100) u106 106),Z5748,(R (R (R u98 (R Z1762 u97 97) 98) u100 100) u106 106),(R (R (R u98 (R Z1762 u97 97) 98) u100 100) u106 106)⟩,⟨(R (R Z2696 u100 100) u120 120),Z6744,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,⟨Z3500,(R (R Z7539 u88 88) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z173,Z3761,(R Z7800 u104 104),Z173⟩,⟨Z986,(R (R Z5029 u76 76) u106 106),Z986,Z986⟩,⟨Z2122,(R Z6114 u88 88),Z2122,Z2122⟩,⟨Z2992,(R Z6913 u82 82),Z2992,Z2992⟩⟩,⟨⟨Z366,(R Z4062 u76 76),Z366,Z366⟩,⟨(R Z1259 u26 26),Z5218,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2319,(R Z6386 u88 88),Z2319,Z2319⟩,⟨Z3182,Z7125,Z3182,Z3182⟩⟩,⟨⟨Z588,(R Z4650 u106 106),Z588,Z588⟩,⟨Z1497,(R Z5591 u106 106),Z1497,Z1497⟩,⟨(R u113 Z2525 113),Z6664,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3317,(R Z7317 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z759 15),Z4854,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1827 36),Z5834,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2744 113),(R Z6763 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3559,(R Z7559 u88 88),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R (R Z7636 u92 92) u104 104),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4899,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1905 102),(R Z5907 u92 92),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2846 127),(R Z6820 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z244,Z3847,Z7833,Z244⟩,⟨(R u86 Z1058 86),Z5061,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2214,(R Z6170 u82 82),Z2214,Z2214⟩,⟨(R u127 Z3061 127),(R Z7016 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4234,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1343,Z5288,Z1343,Z1343⟩,⟨Z2367,Z6519,Z2367,Z2367⟩,⟨Z3229,(R (R Z7181 u82 82) u104 104),Z3229,Z3229⟩⟩,⟨⟨Z676,(R Z4747 u76 76),Z676,Z676⟩,⟨(R u86 Z1541 86),Z5659,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2572 113),Z6708,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3417,(R Z7429 u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3686,(R Z7678 u92 92),(R u1 Z41 1)⟩,⟨Z949,(R (R Z4930 u76 76) u106 106),Z949,Z949⟩,⟨Z2001,(R Z6003 u104 104),Z2001,Z2001⟩,⟨(R u56 Z2882 56),Z6859,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u102 Z288 102),Z3879,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1132,Z5123,Z1132,Z1132⟩,⟨Z2245,Z6250,Z2245,Z2245⟩,⟨Z3105,(R Z7049 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R Z480 u26 26),Z4354,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1399,Z5442,Z1399,Z1399⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6610,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),(R (R Z7234 u82 82) u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z721,(R Z4777 u106 106),Z721,Z721⟩,⟨Z1628,Z5730,Z1628,Z1628⟩,⟨(R u113 Z2635 113),Z6729,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3462,(R (R Z7508 u88 88) u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,(R Z7778 u104 104),(R u65 Z127 65)⟩,⟨Z974,(R (R Z4984 u76 76) u106 106),Z974,Z974⟩,⟨(R u56 (R u36 Z2047 36) 56),(R Z6074 u104 104),(R u56 (R u36 Z2047 36) 56),(R u56 (R u36 Z2047 36) 56)⟩,⟨(R u113 Z2955 113),Z6882,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3990,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1190,(R Z5177 u106 106),Z1190,Z1190⟩,⟨(R u36 Z2262 36),(R Z6350 u88 88),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u63 Z3140 63),(R Z7107 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4498,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1465,(R Z5490 u106 106),Z1465,Z1465⟩,⟨(R Z2501 u104 104),(R Z6643 u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3270 63),(R Z7285 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4830,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1791,(R Z5818 u106 106),Z1791,Z1791⟩,⟨Z2700,(R Z6748 u82 82),Z2700,Z2700⟩,⟨Z3510,(R Z7544 u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3765,Z7815,(R Z190 u100 100)⟩,⟨Z990,(R Z5034 u76 76),Z990,Z990⟩,⟨(R (R Z2133 u97 97) u106 106),Z6139,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u90 Z3004 90),(R (R Z6947 u88 88) u92 92),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z376,Z4122,Z376,Z376⟩,⟨(R u90 Z1265 90),(R Z5240 u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2338,(R Z6399 u88 88),Z2338,Z2338⟩,⟨Z3195,(R Z7152 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z620 15),(R Z4659 u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1504,Z5603,Z1504,Z1504⟩,⟨(R u113 Z2530 113),Z6674,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,(R Z7340 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z763 15),(R Z4876 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1837 36),(R Z5841 u106 106),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u56 Z2755 56),Z6774,(R u56 Z2755 56),(R u56 Z2755 56)⟩,⟨Z3575,(R Z7564 u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R Z7655 u92 92),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4906 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 (R u98 Z1955 98) 102),Z5959,(R u102 (R u98 Z1955 98) 102),(R u102 (R u98 Z1955 98) 102)⟩,⟨(R u127 Z2852 127),(R Z6825 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3858,Z7843,(R (R Z270 u22 22) u38 38)⟩,⟨(R u86 Z1110 86),Z5071,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2223,(R (R Z6206 u82 82) u104 104),Z2223,Z2223⟩,⟨Z3075,(R Z7020 u104 104),Z3075,Z3075⟩⟩,⟨⟨(R u65 Z440 65),Z4250,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,(R Z5297 u106 106),Z1356,Z1356⟩,⟨(R Z2373 u38 38),(R Z6576 u104 104),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3237 63),(R (R Z7202 u82 82) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z691,Z4753,Z691,Z691⟩,⟨(R u86 Z1546 86),Z5683,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2596 49),Z6716,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3433,Z7483,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3703,(R Z7682 u92 92),(R u98 (R u65 Z65 65) 98)⟩,⟨Z960,(R Z4936 u76 76),Z960,Z960⟩,⟨Z2022,Z6011,Z2022,Z2022⟩,⟨Z2912,(R Z6865 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3884,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1153,(R Z5141 u106 106),Z1153,Z1153⟩,⟨(R u36 Z2250 36),(R Z6267 u104 104),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3114,Z7081,Z3114,Z3114⟩⟩,⟨⟨(R Z485 u26 26),Z4422,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1403,Z5452,Z1403,Z1403⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6623,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),(R Z7260 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4783,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5736 u106 106),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u56 Z2658 56),(R Z6734 u88 88),(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3467,(R Z7518 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z141,Z3745,Z7787,Z141⟩,⟨Z978,(R (R Z4995 u76 76) u106 106),Z978,Z978⟩,⟨Z2083,Z6090,Z2083,Z2083⟩,⟨Z2965,Z6890,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z343 79),Z4018,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u56 Z1200 56),Z5185,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z6366 u88 88),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨(R u127 Z3154 127),(R Z7114 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4538,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1478,Z5497,Z1478,Z1478⟩,⟨(R Z2505 u104 104),(R Z6650 u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3274 63),(R Z7290 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4837,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1813 u97 97) u100 100),Z5823,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u49 Z2707 49),(R Z6755 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3524,(R (R Z7549 u88 88) u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z194,Z3774,(R Z7821 u104 104),Z194⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R Z5038 u76 76) u106 106),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2140,Z6147,Z2140,Z2140⟩,⟨Z3018,(R Z6956 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z380,Z4146,Z380,Z380⟩,⟨Z1287,Z5247,Z1287,Z1287⟩,⟨Z2345,Z6431,Z2345,Z2345⟩,⟨Z3199,(R Z7156 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z634 15),Z4706,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1527 90),Z5626,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2538 113),Z6682,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3352,Z7365,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z767 15),Z4881,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1843 36),(R Z5848 u106 106),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u86 Z2788 86),(R (R Z6794 u88 88) u92 92),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3582,(R Z7577 u92 92),Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3594,(R Z7612 u104 104),(R u1 Z4 1)⟩,⟨(R u79 Z792 79),Z4889,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1893 u38 38),Z5856,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6801 u88 88),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3826,(R Z7826 u104 104),(R u65 Z221 65)⟩,⟨(R Z1046 u22 22),(R Z5045 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2149,Z6155,Z2149,Z2149⟩,⟨(R u63 Z3037 63),(R Z6971 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4186,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z5260,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2352,(R Z6476 u92 92),Z2352,Z2352⟩,⟨Z3215,Z7164,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z656 79),(R Z4738 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1533 90),(R Z5637 u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2545 49),Z6692,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3378,(R Z7380 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,(R (R Z7667 u92 92) u104 104),(R u65 Z31 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4917 u76 76),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u102 (R u98 Z1968 98) 102),(R Z5974 u88 88),(R u102 (R u98 Z1968 98) 102),(R u102 (R u98 Z1968 98) 102)⟩,⟨(R u56 Z2871 56),Z6835,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u86 Z276 86),Z3866,Z7852,(R u86 Z276 86)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z5095 u106 106),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2237,(R Z6223 u82 82),Z2237,Z2237⟩,⟨Z3091,Z7033,Z3091,Z3091⟩⟩,⟨⟨Z459,Z4325,Z459,Z459⟩,⟨Z1381,Z5309,Z1381,Z1381⟩,⟨(R u102 Z2383 102),Z6591,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3244 63),(R (R Z7211 u82 82) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z697,Z4763,Z697,Z697⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5698,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2621 113),Z6722,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3451,(R (R Z7494 u88 88) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R Z7715 u104 104),(R u1 Z92 1)⟩,⟨Z966,(R (R Z4959 u76 76) u106 106),Z966,Z966⟩,⟨Z2029,Z6020,Z2029,Z2029⟩,⟨(R u49 Z2932 49),Z6873,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3951,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1177 u88 88),Z5166,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2255,Z6290,Z2255,Z2255⟩,⟨(R Z3122 u92 92),(R Z7089 u88 88),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u15 Z513 15),Z4454,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1414,Z5459,Z1414,Z1414⟩,⟨Z2475,(R Z6634 u104 104),Z2475,Z2475⟩,⟨(R u127 Z3263 127),(R (R Z7274 u82 82) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4806 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5743,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2688,(R Z6741 u104 104),Z2688,Z2688⟩,⟨Z3495,(R Z7534 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3758,Z7794,(R u36 Z160 36)⟩,⟨Z983,(R Z5008 u76 76),Z983,Z983⟩,⟨Z2108,Z6099,Z2108,Z2108⟩,⟨(R Z2989 u26 26),Z6900,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z356,Z4046,Z356,Z356⟩,⟨Z1247,Z5211,Z1247,Z1247⟩,⟨Z2295,(R Z6378 u88 88),Z2295,Z2295⟩,⟨(R u127 Z3166 127),Z7120,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z585,Z4634,Z585,Z585⟩,⟨Z1494,Z5505,Z1494,Z1494⟩,⟨(R u49 Z2515 49),Z6656,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3297 127),(R Z7309 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4851,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1824 36),Z5830,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2738 113),(R Z6760 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3553,(R Z7555 u88 88),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3613,(R Z7617 u104 104),(R u1 Z8 1)⟩,⟨Z811,Z4894,Z811,Z811⟩,⟨(R u102 Z1899 102),Z5865,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 (R u56 Z2814 56) 63),(R Z6805 u88 88),(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3831,(R Z7830 u104 104),(R u65 Z237 65)⟩,⟨(R u86 Z1052 86),(R Z5052 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2189,Z6166,Z2189,Z2189⟩,⟨(R u127 Z3051 127),(R Z6985 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4209,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5264,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2360,(R Z6487 u92 92),Z2360,Z2360⟩,⟨Z3225,Z7172,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4744 u76 76) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1538 90),Z5648,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2568 113),Z6703,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3397,(R Z7400 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,(R (R Z7671 u92 92) u104 104),(R u1 Z37 1)⟩,⟨Z940,(R Z4924 u76 76),Z940,Z940⟩,⟨Z1977,Z5996,Z1977,Z1977⟩,⟨(R u56 Z2878 56),Z6854,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u86 Z285 86),Z3875,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z5101,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2242,(R Z6238 u88 88),Z2242,Z2242⟩,⟨Z3096,(R (R Z7046 u82 82) u104 104),Z3096,Z3096⟩⟩,⟨⟨Z470,(R Z4342 u106 106),Z470,Z470⟩,⟨(R Z1390 u92 92),(R Z5436 u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2397 u106 106),Z6599,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3250 127),(R Z7226 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z716,Z4771,Z716,Z716⟩,⟨Z1606,Z5726,Z1606,Z1606⟩,⟨(R u113 Z2632 113),Z6726,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3456,(R (R (R Z7505 u88 88) u92 92) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3726,Z7730,(R u65 Z117 65)⟩,⟨Z971,(R Z4965 u76 76),Z971,Z971⟩,⟨(R u56 Z2038 56),Z6038,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u113 Z2947 113),Z6878,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3978,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1187,(R Z5173 u106 106),Z1187,Z1187⟩,⟨(R u36 Z2259 36),Z6331,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u63 Z3126 63),(R Z7093 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4486 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1447,(R Z5481 u106 106),Z1447,Z1447⟩,⟨Z2479,(R Z6639 u104 104),Z2479,Z2479⟩,⟨(R u63 Z3267 63),(R Z7279 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4811,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,Z5749,Z1765,Z1765⟩,⟨(R Z2697 u100 100),Z6745,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3501,(R Z7541 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z179,Z3762,(R Z7801 u104 104),Z179⟩,⟨Z987,(R Z5030 u76 76),Z987,Z987⟩,⟨Z2125,Z6127,Z2125,Z2125⟩,⟨(R u90 Z2995 90),(R Z6914 u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z369,(R Z4063 u76 76),Z369,Z369⟩,⟨(R Z1260 u26 26),Z5220,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2326,(R Z6390 u88 88),Z2326,Z2326⟩,⟨Z3186,Z7126,Z3186,Z3186⟩⟩,⟨⟨Z590,(R Z4654 u106 106),Z590,Z590⟩,⟨Z1499,Z5597,Z1499,Z1499⟩,⟨(R u113 Z2526 113),Z6666,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3318,(R Z7325 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z760 15),Z4855,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1828 36),Z5837,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2745 113),(R Z6765 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3560,(R Z7561 u88 88),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3617,(R Z7638 u92 92),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4900,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1906 102),Z5931,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2847 127),(R Z6821 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z247,Z3848,Z7836,Z247⟩,⟨(R u86 Z1059 86),Z5062,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2215,(R (R Z6178 u82 82) u88 88),Z2215,Z2215⟩,⟨(R u127 Z3062 127),(R Z7017 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4238,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1344,(R Z5292 u106 106),Z1344,Z1344⟩,⟨(R Z2369 u38 38),Z6570,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3233 63),(R Z7183 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z688,(R Z4749 u76 76),Z688,Z688⟩,⟨Z1542,Z5662,Z1542,Z1542⟩,⟨(R u113 (R u98 Z2573 98) 113),Z6711,(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,⟨Z3418,(R Z7437 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3688,(R Z7679 u92 92),(R u1 Z43 1)⟩,⟨Z950,(R Z4931 u76 76),Z950,Z950⟩,⟨Z2002,(R Z6004 u104 104),Z2002,Z2002⟩,⟨(R u56 Z2883 56),Z6862,(R u56 Z2883 56),(R u56 Z2883 56)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3880,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1141,(R Z5131 u106 106),Z1141,Z1141⟩,⟨Z2246,Z6262,Z2246,Z2246⟩,⟨Z3108,(R Z7052 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R Z482 u26 26),Z4355,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1400,Z5443,Z1400,Z1400⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6611,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),(R (R Z7235 u82 82) u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z722,Z4779,Z722,Z722⟩,⟨Z1629,Z5731,Z1629,Z1629⟩,⟨(R u113 Z2636 113),Z6730,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3463,(R (R Z7509 u88 88) u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,(R Z7779 u104 104),(R u65 Z128 65)⟩,⟨Z975,(R Z4986 u76 76),Z975,Z975⟩,⟨(R u36 Z2048 36),(R Z6075 u104 104),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2956 113),Z6883,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3998,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u56 Z1191 56),Z5178,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2265,(R (R Z6354 u88 88) u92 92),Z2265,Z2265⟩,⟨(R u127 Z3151 127),(R Z7109 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4510,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1469,(R Z5492 u106 106),Z1469,Z1469⟩,⟨(R Z2502 u104 104),(R Z6644 u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3271 63),(R Z7287 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4831 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1808,(R Z5819 u106 106),Z1808,Z1808⟩,⟨(R u49 Z2701 49),(R (R Z6750 u82 82) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3517,(R (R Z7546 u88 88) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3769,(R Z7818 u104 104),(R (R Z191 u76 76) u100 100)⟩,⟨Z995,(R Z5035 u76 76),Z995,Z995⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z6142 u104 104),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u90 Z3006 90),(R (R Z6952 u88 88) u104 104),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z377,Z4130,Z377,Z377⟩,⟨(R u90 Z1267 90),Z5241,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2342,Z6414,Z2342,Z2342⟩,⟨Z3196,(R Z7153 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z621 15),Z4678,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,Z5604,Z1510,Z1510⟩,⟨(R u113 Z2531 113),Z6675,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,(R Z7346 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z764 15),Z4877,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1838 36),(R Z5843 u106 106),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u56 Z2764 56),Z6776,(R u56 Z2764 56),(R u56 Z2764 56)⟩,⟨Z3578,(R Z7565 u88 88),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R Z7656 u92 92),(R u65 Z24 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4910 u76 76),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u102 (R u98 Z1956 98) 102),Z5960,(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,⟨(R Z2855 u120 120),(R Z6826 u92 92),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3860,Z7845,(R (R Z271 u22 22) u38 38)⟩,⟨(R u86 Z1111 86),Z5072,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2224,(R (R Z6207 u82 82) u104 104),Z2224,Z2224⟩,⟨Z3080,(R Z7021 u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z441 65),Z4318,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1357,Z5299,Z1357,Z1357⟩,⟨(R u102 Z2376 102),Z6583,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3238 63),(R (R (R Z7203 u82 82) u88 88) u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z692,Z4756,Z692,Z692⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5689 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6717 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3434,Z7486,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3704,(R Z7684 u92 92),(R u65 Z66 65)⟩,⟨Z961,(R Z4953 u76 76),Z961,Z961⟩,⟨(R Z2024 u104 104),Z6012,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2914 49),(R Z6866 u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3885,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1154,Z5143,Z1154,Z1154⟩,⟨(R u36 Z2251 36),Z6270,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3118,(R (R Z7083 u88 88) u92 92),Z3118,Z3118⟩⟩,⟨⟨(R u90 Z491 90),Z4426,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1404,Z5453,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6627,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3258 127),(R Z7262 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4800,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5737 u106 106),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u56 (R u36 Z2664 36) 56),(R Z6736 u92 92),(R u56 (R u36 Z2664 36) 56),(R u56 (R u36 Z2664 36) 56)⟩,⟨Z3488,(R Z7519 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3746,Z7788,(R u36 Z150 36)⟩,⟨Z979,(R Z4997 u76 76),Z979,Z979⟩,⟨Z2084,Z6091,Z2084,Z2084⟩,⟨Z2971,(R Z6894 u104 104),Z2971,Z2971⟩⟩,⟨⟨(R u79 Z344 79),(R Z4022 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u56 Z1201 56),Z5186,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6370 u88 88),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u127 Z3162 127),(R Z7115 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z573,Z4550,Z573,Z573⟩,⟨Z1480,Z5499,Z1480,Z1480⟩,⟨(R u49 Z2509 49),(R Z6651 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),(R Z7293 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4838,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1814 u97 97) u100 100),Z5824,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u49 Z2719 49),(R Z6756 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3525,(R (R Z7550 u88 88) u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3810,(R Z7822 u104 104),(R u1 Z195 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5040 u76 76) u106 106),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2142,Z6148,Z2142,Z2142⟩,⟨(R u63 Z3024 63),(R Z6957 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z390,Z4158,Z390,Z390⟩,⟨(R u90 Z1320 90),(R Z5251 u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2347,Z6439,Z2347,Z2347⟩,⟨Z3200,(R Z7157 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z645 79),Z4718,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u86 Z1528 86),Z5628,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6683,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3357,(R Z7370 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z768 15),Z4882,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1871,(R Z5849 u106 106),Z1871,Z1871⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z6795 u88 88),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3585,(R Z7581 u104 104),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,(R Z7614 u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z793 79),Z4890,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1894 u38 38),Z5858,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2806,(R Z6802 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z225 65),Z3828,(R Z7827 u104 104),(R u65 Z225 65)⟩,⟨(R Z1048 u22 22),(R Z5047 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2152,Z6159,Z2152,Z2152⟩,⟨(R u127 Z3045 127),(R (R Z6975 u92 92) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4194,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R Z5261 u106 106),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2354,(R Z6479 u92 92),Z2354,Z2354⟩,⟨Z3221,Z7166,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z657 79),(R Z4739 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u86 Z1534 86),Z5639,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2546 49),Z6695,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3380,(R Z7381 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3665,(R (R Z7668 u92 92) u104 104),(R (R u65 Z34 65) u97 97)⟩,⟨Z917,(R Z4919 u76 76),Z917,Z917⟩,⟨(R u102 (R u98 Z1969 98) 102),Z5978,(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,⟨(R u56 Z2872 56),(R Z6849 u104 104),(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R u102 Z277 102),Z3868,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z5097,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2238,(R Z6227 u82 82),Z2238,Z2238⟩,⟨Z3092,Z7034,Z3092,Z3092⟩⟩,⟨⟨Z460,Z4326,Z460,Z460⟩,⟨Z1382,Z5312,Z1382,Z1382⟩,⟨(R u102 Z2388 102),Z6592,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3247 63),(R (R Z7212 u82 82) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z704,Z4764,Z704,Z704⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5700,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2622 113),Z6723,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3452,(R Z7500 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3718,(R Z7716 u104 104),(R u1 Z104 1)⟩,⟨Z967,(R Z4961 u76 76),Z967,Z967⟩,⟨(R u36 Z2035 36),Z6023,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2940 113),Z6874,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3955,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1179 u88 88),Z5167,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u36 Z2256 36),Z6314,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R Z3123 u92 92),(R Z7090 u88 88),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u15 Z517 15),Z4466,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1416 u26 26),Z5460,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2476,(R Z6635 u104 104),Z2476,Z2476⟩,⟨Z3264,(R (R Z7275 u82 82) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z739 15),Z4807,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5745,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6742,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3496,(R Z7537 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3759,Z7795,(R u36 Z161 36)⟩,⟨Z984,(R Z5010 u76 76),Z984,Z984⟩,⟨Z2109,(R Z6103 u82 82),Z2109,Z2109⟩,⟨(R Z2990 u26 26),(R (R Z6910 u82 82) u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z364,(R Z4053 u76 76),Z364,Z364⟩,⟨(R Z1256 u26 26),Z5214,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2300,(R Z6382 u88 88),Z2300,Z2300⟩,⟨Z3175,(R Z7121 u104 104),Z3175,Z3175⟩⟩,⟨⟨Z586,Z4642,Z586,Z586⟩,⟨Z1495,Z5508,Z1495,Z1495⟩,⟨(R u49 Z2518 49),Z6659,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3300 127),(R (R Z7313 u88 88) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4852 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1825 36),Z5831,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2739 113),(R Z6761 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3555,(R Z7556 u88 88),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3614,Z7631,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4896,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1900 102),Z5868,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 (R u56 Z2815 56) 63),Z6817,(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3832,(R Z7831 u104 104),(R u65 Z238 65)⟩,⟨(R u86 Z1053 86),(R Z5053 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2209,Z6167,Z2209,Z2209⟩,⟨(R u127 Z3056 127),(R Z7002 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4210,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z5266,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2361,(R Z6506 u104 104),Z2361,Z2361⟩,⟨Z3227,(R (R Z7174 u82 82) u88 88),Z3227,Z3227⟩⟩,⟨⟨Z669,(R Z4745 u76 76),Z669,Z669⟩,⟨(R u90 Z1539 90),Z5655,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2569 113),Z6704,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3399,(R (R Z7404 u88 88) u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3680,(R (R Z7672 u92 92) u104 104),(R u1 Z38 1)⟩,⟨Z941,(R Z4925 u76 76),Z941,Z941⟩,⟨Z1978,Z5999,Z1978,Z1978⟩,⟨(R u56 Z2880 56),Z6855,(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨(R u102 Z286 102),Z3876,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1129,Z5115,Z1129,Z1129⟩,⟨Z2243,Z6242,Z2243,Z2243⟩,⟨Z3099,(R Z7047 u82 82),Z3099,Z3099⟩⟩,⟨⟨Z472,Z4350,Z472,Z472⟩,⟨(R Z1392 u92 92),Z5439,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2401,(R Z6602 u104 104),Z2401,Z2401⟩,⟨(R u127 Z3251 127),(R (R (R Z7231 u82 82) u92 92) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z718,Z4772,Z718,Z718⟩,⟨Z1617,Z5727,Z1617,Z1617⟩,⟨(R u113 Z2633 113),Z6727,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3458,(R (R Z7506 u88 88) u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,(R Z7776 u104 104),(R u65 Z118 65)⟩,⟨Z972,(R Z4980 u76 76),Z972,Z972⟩,⟨Z2039,(R Z6046 u88 88),Z2039,Z2039⟩,⟨(R u113 Z2952 113),Z6880,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3982,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1188,(R Z5174 u106 106),Z1188,Z1188⟩,⟨(R u36 Z2260 36),Z6338,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u63 Z3127 63),(R Z7094 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4490,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1452,(R Z5488 u106 106),Z1452,Z1452⟩,⟨Z2492,(R Z6640 u104 104),Z2492,Z2492⟩,⟨(R u63 Z3268 63),(R Z7282 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4812,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1770 36),Z5752,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2698 u100 100) u120 120),Z6746,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,⟨Z3503,(R Z7542 u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3763,(R Z7802 u104 104),(R Z188 u76 76)⟩,⟨Z988,(R Z5031 u76 76),Z988,Z988⟩,⟨(R (R Z2130 u97 97) u106 106),Z6135,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u90 Z2998 90),(R Z6925 u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z372,(R (R Z4093 u76 76) u106 106),Z372,Z372⟩,⟨(R u90 Z1262 90),Z5221,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2327,(R Z6395 u88 88),Z2327,Z2327⟩,⟨Z3188,Z7144,Z3188,Z3188⟩⟩,⟨⟨Z618,(R Z4657 u106 106),Z618,Z618⟩,⟨Z1500,Z5600,Z1500,Z1500⟩,⟨(R u113 Z2527 113),Z6667,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3321,(R (R Z7336 u92 92) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z761 15),Z4857,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1835 36),(R Z5838 u106 106),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2750,(R Z6767 u92 92),Z2750,Z2750⟩,⟨Z3561,(R Z7562 u88 88),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R Z7639 u92 92),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4903,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1911,Z5939,Z1911,Z1911⟩,⟨(R u127 Z2849 127),(R (R Z6822 u92 92) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z249,Z3849,Z7839,Z249⟩,⟨Z1063,(R Z5066 u106 106),Z1063,Z1063⟩,⟨Z2217,(R (R Z6186 u82 82) u92 92),Z2217,Z2217⟩,⟨(R u127 Z3063 127),(R Z7018 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4245,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1350,(R Z5294 u106 106),Z1350,Z1350⟩,⟨(R Z2370 u38 38),(R Z6574 u104 104),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3234 63),(R Z7185 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z689,(R Z4750 u76 76),Z689,Z689⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5680 u106 106),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 (R u98 Z2575 98) 113),Z6713,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨Z3420,(R Z7470 u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3697,(R Z7680 u92 92),(R u65 Z62 65)⟩,⟨Z951,(R Z4933 u76 76),Z951,Z951⟩,⟨Z2015,Z6007,Z2015,Z2015⟩,⟨(R u56 Z2884 56),(R Z6863 u104 104),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u86 Z290 86),Z3881,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1142,Z5134,Z1142,Z1142⟩,⟨Z2248,(R Z6265 u104 104),Z2248,Z2248⟩,⟨Z3109,Z7067,Z3109,Z3109⟩⟩,⟨⟨(R Z483 u26 26),Z4362,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1401,(R Z5447 u106 106),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6619,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3255 127),(R (R Z7241 u82 82) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z723,Z4780,Z723,Z723⟩,⟨Z1630,(R Z5733 u106 106),Z1630,Z1630⟩,⟨Z2645,(R Z6731 u82 82),Z2645,Z2645⟩,⟨Z3464,(R (R Z7510 u88 88) u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3742,(R Z7780 u104 104),(R u65 Z129 65)⟩,⟨Z976,(R Z4987 u76 76),Z976,Z976⟩,⟨(R u56 (R u36 Z2049 36) 56),Z6082,(R u56 (R u36 Z2049 36) 56),(R u56 (R u36 Z2049 36) 56)⟩,⟨(R u113 Z2958 113),(R Z6884 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4002,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u56 Z1192 56),Z5179,(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2274,(R Z6358 u88 88),Z2274,Z2274⟩,⟨(R u127 Z3152 127),(R Z7110 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4530,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1470,(R Z5493 u106 106),Z1470,Z1470⟩,⟨Z2503,(R Z6646 u104 104),Z2503,Z2503⟩,⟨(R u63 (R u56 Z3272 56) 63),(R Z7288 u82 82),(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4834,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1809,(R Z5821 u106 106),Z1809,Z1809⟩,⟨(R u49 Z2705 49),(R Z6751 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3519,(R (R Z7547 u88 88) u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3771,(R Z7819 u104 104),(R (R Z192 u76 76) u100 100)⟩,⟨Z1006,(R (R Z5036 u76 76) u106 106),Z1006,Z1006⟩,⟨Z2137,(R Z6143 u104 104),Z2137,Z2137⟩,⟨(R u90 Z3009 90),(R Z6954 u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z378,Z4138,Z378,Z378⟩,⟨(R u90 Z1268 90),Z5243,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2343,(R Z6422 u104 104),Z2343,Z2343⟩,⟨Z3197,(R Z7154 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z622 15),Z4690,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1516,Z5606,Z1516,Z1516⟩,⟨(R u113 Z2533 113),Z6679,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3326,Z7349,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z765 15),Z4878,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u36 (R Z1840 u34 34) 36),(R Z5845 u106 106),(R u36 (R Z1840 u34 34) 36),(R u36 (R Z1840 u34 34) 36)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6779 u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3579,(R Z7566 u88 88),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R Z7657 u92 92),(R u65 Z25 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4913 u76 76),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u102 (R u98 Z1957 98) 102),(R Z5963 u82 82),(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,⟨(R u56 Z2860 56),(R Z6827 u92 92),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3861,Z7846,(R (R Z272 u22 22) u38 38)⟩,⟨(R u86 Z1112 86),Z5089,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2229,(R Z6214 u82 82),Z2229,Z2229⟩,⟨Z3085,Z7023,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z446 65),Z4321,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1364,Z5303,Z1364,Z1364⟩,⟨Z2377,Z6584,Z2377,Z2377⟩,⟨(R u63 Z3239 63),(R (R Z7204 u82 82) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z693,Z4757,Z693,Z693⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5692 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2598 49),Z6718,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3436,Z7487,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3706,(R Z7685 u92 92),(R u98 (R u65 Z68 65) 98)⟩,⟨Z962,(R Z4954 u76 76),Z962,Z962⟩,⟨(R Z2025 u104 104),Z6015,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2920 49),(R Z6867 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z300,Z3886,Z300,Z300⟩,⟨Z1167,Z5144,Z1167,Z1167⟩,⟨Z2252,Z6278,Z2252,Z2252⟩,⟨(R Z3119 u92 92),(R Z7084 u88 88),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u90 Z502 90),Z4438,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1411,Z5456,Z1411,Z1411⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6630 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3259 127),(R (R Z7265 u82 82) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4801,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1656 u88 88),Z5738,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u56 Z2665 56),Z6737,(R u56 Z2665 56),(R u56 Z2665 56)⟩,⟨Z3489,(R Z7520 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3747,Z7791,(R u36 Z154 36)⟩,⟨Z980,(R Z5004 u76 76),Z980,Z980⟩,⟨Z2104,Z6092,Z2104,Z2104⟩,⟨Z2977,Z6895,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z346 79),Z4026,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u56 Z1202 56),Z5189,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R Z6373 u88 88) u104 104),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨(R u127 Z3163 127),(R Z7116 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z579,(R Z4622 u106 106),Z579,Z579⟩,⟨Z1482,Z5501,Z1482,Z1482⟩,⟨(R u49 Z2510 49),(R Z6652 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3293 127),Z7296,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4842 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1815 u97 97) u100 100),Z5826,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u113 Z2727 113),(R (R Z6757 u82 82) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3536,(R (R Z7551 u88 88) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3813,(R Z7823 u104 104),(R u1 Z200 1)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z5041 u76 76) u106 106),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2143,Z6150,Z2143,Z2143⟩,⟨(R u63 Z3025 63),(R Z6958 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4162 u106 106),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1321 90),Z5254,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2348,(R (R Z6467 u92 92) u104 104),Z2348,Z2348⟩,⟨Z3201,Z7158,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z646 79),(R Z4733 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1529,Z5630,Z1529,Z1529⟩,⟨Z2541,Z6686,Z2541,Z2541⟩,⟨Z3372,(R Z7377 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z786 79),(R Z4884 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1885,(R Z5852 u106 106),Z1885,Z1885⟩,⟨(R u102 Z2796 102),(R Z6797 u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3589,Z7604,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3596,(R Z7615 u104 104),(R u1 Z6 1)⟩,⟨(R u79 Z794 79),Z4892,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1896 u38 38),Z5859,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 (R u56 Z2808 56) 63),(R Z6803 u88 88),(R u63 (R u56 Z2808 56) 63),(R u63 (R u56 Z2808 56) 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3829,(R Z7828 u104 104),(R u65 Z226 65)⟩,⟨Z1049,(R Z5049 u76 76),Z1049,Z1049⟩,⟨Z2155,Z6160,Z2155,Z2155⟩,⟨(R u127 Z3049 127),(R Z6977 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4202,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5262,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2355,(R Z6483 u92 92),Z2355,Z2355⟩,⟨Z3222,Z7170,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z658 79),(R Z4740 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u86 Z1535 86),Z5643,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2548 49),Z6699,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3392,Z7389,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z35,Z3666,(R (R Z7669 u92 92) u104 104),Z35⟩,⟨Z922,(R Z4920 u76 76),Z922,Z922⟩,⟨(R u102 Z1970 102),Z5994,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u56 Z2874 56),Z6851,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R u86 Z281 86),Z3873,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R (R u86 Z1126 86) u88 88),Z5098,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2240,(R Z6231 u82 82),Z2240,Z2240⟩,⟨Z3093,(R (R Z7041 u82 82) u92 92),Z3093,Z3093⟩⟩,⟨⟨Z463,Z4327,Z463,Z463⟩,⟨(R Z1388 u92 92),Z5432,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u102 Z2389 102),Z6594,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3248 127),(R (R Z7213 u82 82) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z710,Z4767,Z710,Z710⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5704,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2623 113),(R Z6724 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3454,(R (R Z7503 u88 88) u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,Z7723,(R u65 Z115 65)⟩,⟨Z969,(R Z4962 u76 76),Z969,Z969⟩,⟨(R u56 (R u36 Z2036 36) 56),Z6027,(R u56 (R u36 Z2036 36) 56),(R u56 (R u36 Z2036 36) 56)⟩,⟨(R u113 Z2943 113),Z6875,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z3973 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1180 u88 88),Z5168,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u36 Z2257 36),(R Z6322 u104 104),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3124,(R Z7091 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z518 15),Z4470,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1418 u26 26),Z5462,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2477,(R Z6636 u104 104),Z2477,Z2477⟩,⟨(R u63 Z3265 63),(R (R Z7276 u82 82) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4808,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 (R u98 Z1757 98) 102),Z5746,(R u102 (R u98 Z1757 98) 102),(R u102 (R u98 Z1757 98) 102)⟩,⟨(R Z2695 u120 120),Z6743,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3498,(R Z7538 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z162,Z3760,(R Z7799 u104 104),Z162⟩,⟨Z985,(R Z5011 u76 76),Z985,Z985⟩,⟨Z2121,Z6106,Z2121,Z2121⟩,⟨(R Z2991 u26 26),(R Z6912 u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z365,(R Z4055 u76 76),Z365,Z365⟩,⟨(R Z1257 u26 26),(R Z5215 u106 106),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2318,(R Z6383 u88 88),Z2318,Z2318⟩,⟨Z3177,Z7123,Z3177,Z3177⟩⟩,⟨⟨Z587,Z4646,Z587,Z587⟩,⟨Z1496,Z5587,Z1496,Z1496⟩,⟨(R u49 Z2524 49),Z6663,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3316 u120 120),(R Z7316 u88 88),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z758,Z4853,Z758,Z758⟩,⟨(R u36 Z1826 36),Z5833,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2743 113),(R Z6762 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3557,(R Z7558 u88 88),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,Z7632,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4897,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1901 102),Z5903,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2826 63),(R Z6818 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3842,(R Z7832 u104 104),(R u65 Z239 65)⟩,⟨(R u86 Z1057 86),Z5058,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2212,Z6168,Z2212,Z2212⟩,⟨(R u127 Z3057 127),(R Z7009 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4211,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,Z5267,Z1341,Z1341⟩,⟨Z2364,Z6514,Z2364,Z2364⟩,⟨Z3228,(R (R Z7176 u82 82) u92 92),Z3228,Z3228⟩⟩,⟨⟨Z671,(R Z4746 u76 76),Z671,Z671⟩,⟨(R u86 Z1540 86),(R Z5656 u106 106),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 (R u98 Z2570 98) 113),Z6707,(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩,⟨Z3412,(R Z7407 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3684,(R Z7674 u92 92),(R u1 Z40 1)⟩,⟨Z948,(R Z4926 u76 76),Z948,Z948⟩,⟨Z1998,(R Z6002 u104 104),Z1998,Z1998⟩,⟨(R u56 Z2881 56),Z6858,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u86 Z287 86),Z3878,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1130,(R Z5120 u106 106),Z1130,Z1130⟩,⟨(R u36 Z2244 36),(R Z6246 u92 92),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3100,(R Z7048 u82 82),Z3100,Z3100⟩⟩,⟨⟨Z474,Z4353,Z474,Z474⟩,⟨Z1393,Z5441,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6603 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3252 127),(R (R Z7233 u82 82) u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z719,Z4773,Z719,Z719⟩,⟨Z1627,Z5728,Z1627,Z1627⟩,⟨(R u113 Z2634 113),Z6728,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3460,(R (R Z7507 u88 88) u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,(R Z7777 u104 104),(R u65 Z126 65)⟩,⟨Z973,(R Z4983 u76 76),Z973,Z973⟩,⟨(R u56 Z2040 56),Z6066,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u113 Z2953 113),Z6881,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3983,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u56 Z1189 56),(R Z5176 u106 106),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2261,Z6339,Z2261,Z2261⟩,⟨(R u63 Z3128 63),Z7106,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4494,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1464,(R Z5489 u106 106),Z1464,Z1464⟩,⟨Z2493,(R Z6642 u104 104),Z2493,Z2493⟩,⟨(R u63 (R u56 Z3269 56) 63),(R Z7284 u82 82),(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4827,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1773 36),(R Z5817 u106 106),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2699 u100 100) u120 120),Z6747,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,⟨Z3506,(R Z7543 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3764,Z7809,(R (R Z189 u76 76) u100 100)⟩,⟨Z989,(R Z5032 u76 76),Z989,Z989⟩,⟨(R (R Z2131 u97 97) u106 106),Z6136,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨Z3002,(R Z6939 u104 104),Z3002,Z3002⟩⟩,⟨⟨Z375,(R (R Z4095 u76 76) u106 106),Z375,Z375⟩,⟨(R u90 Z1264 90),Z5236,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2329,(R Z6398 u88 88),Z2329,Z2329⟩,⟨Z3194,Z7151,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z619 15),(R Z4658 u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1503,(R Z5601 u106 106),Z1503,Z1503⟩,⟨(R u113 Z2529 113),Z6671,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3323,(R Z7338 u92 92),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z762 15),Z4858,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1836 36),(R Z5839 u106 106),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2753,(R Z6772 u104 104),Z2753,Z2753⟩,⟨Z3572,(R Z7563 u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R (R Z7653 u92 92) u104 104),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4904 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1923 u97 97),Z5955,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u127 Z2850 127),(R Z6824 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3854,Z7840,(R Z269 u38 38)⟩,⟨Z1075,Z5069,Z1075,Z1075⟩,⟨Z2218,(R Z6198 u82 82),Z2218,Z2218⟩,⟨Z3071,(R Z7019 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z437 65),Z4247,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1355,(R Z5296 u106 106),Z1355,Z1355⟩,⟨(R Z2372 u38 38),(R Z6575 u104 104),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3235 63),(R (R Z7188 u82 82) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z690,Z4751,Z690,Z690⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5681,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2594,(R Z6714 u82 82),Z2594,Z2594⟩,⟨Z3432,(R Z7473 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3701,(R Z7681 u92 92),(R u65 Z63 65)⟩,⟨Z952,(R Z4935 u76 76),Z952,Z952⟩,⟨Z2016,Z6009,Z2016,Z2016⟩,⟨(R u56 Z2885 56),(R Z6864 u104 104),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u102 Z291 102),Z3882,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1151,Z5140,Z1151,Z1151⟩,⟨Z2249,(R Z6266 u104 104),Z2249,Z2249⟩,⟨Z3111,Z7079,Z3111,Z3111⟩⟩,⟨⟨(R Z484 u26 26),Z4366,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1402,Z5450,Z1402,Z1402⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6620,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3256 127),(R (R Z7258 u82 82) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4782,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1631,(R Z5734 u106 106),Z1631,Z1631⟩,⟨Z2647,Z6733,Z2647,Z2647⟩,⟨Z3465,(R (R Z7515 u88 88) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3743,(R Z7781 u104 104),(R u65 Z130 65)⟩,⟨Z977,(R Z4989 u76 76),Z977,Z977⟩,⟨(R u56 Z2050 56),Z6083,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2961,(R Z6889 u92 92),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z341 79),Z4006,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1199,Z5183,Z1199,Z1199⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z6359 u88 88),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u127 Z3153 127),(R (R Z7111 u92 92) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4534,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1471,Z5494,Z1471,Z1471⟩,⟨(R Z2504 u104 104),(R Z6647 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 (R u56 Z3273 56) 63),(R Z7289 u82 82),(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4836,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z5822 u106 106),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u49 Z2706 49),(R (R Z6752 u82 82) u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3521,(R (R Z7548 u88 88) u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3773,(R Z7820 u104 104),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R Z5037 u76 76) u106 106),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2139,(R Z6144 u104 104),Z2139,Z2139⟩,⟨(R Z3012 u106 106),(R Z6955 u88 88),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z379,Z4142,Z379,Z379⟩,⟨Z1277,Z5245,Z1277,Z1277⟩,⟨Z2344,Z6430,Z2344,Z2344⟩,⟨Z3198,(R Z7155 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z632 15),Z4694,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5607,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2534 113),Z6680,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3328,Z7351,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z766 15),Z4879,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 (R Z1842 u34 34) 36),(R Z5846 u106 106),(R u36 (R Z1842 u34 34) 36),(R u36 (R Z1842 u34 34) 36)⟩,⟨(R u102 Z2787 102),(R Z6793 u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3581,(R (R Z7571 u92 92) u104 104),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3654,(R (R Z7660 u92 92) u104 104),(R u65 Z26 65)⟩,⟨(R Z887 u22 22),(R (R Z4914 u76 76) u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u102 Z1958 102),Z5966,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u56 Z2863 56),(R Z6828 u92 92),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3863,Z7849,(R (R Z273 u22 22) u38 38)⟩,⟨(R u86 Z1122 86),Z5090,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2230,(R Z6215 u82 82),Z2230,Z2230⟩,⟨Z3086,Z7026,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z449 65),Z4322,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1366,Z5305,Z1366,Z1366⟩,⟨Z2378,Z6587,Z2378,Z2378⟩,⟨(R u63 Z3241 63),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z694,Z4760,Z694,Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5693,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2608 49),(R Z6719 u92 92),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3437,(R (R Z7489 u88 88) u92 92),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3710,(R Z7705 u104 104),(R u98 (R u65 Z70 65) 98)⟩,⟨Z964,(R Z4955 u76 76),Z964,Z964⟩,⟨(R Z2027 u104 104),Z6018,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2921 49),(R Z6868 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3907,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1168,Z5146,Z1168,Z1168⟩,⟨(R u36 Z2253 36),Z6282,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R Z3120 u92 92),(R Z7086 u88 88),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4442 u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1412,(R Z5457 u106 106),Z1412,Z1412⟩,⟨Z2454,(R Z6631 u104 104),Z2454,Z2454⟩,⟨(R u127 Z3260 127),(R (R Z7272 u82 82) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4802,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5739,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u56 (R u36 Z2666 36) 56),Z6739,(R u56 (R u36 Z2666 36) 56),(R u56 (R u36 Z2666 36) 56)⟩,⟨Z3491,(R (R Z7532 u88 88) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z158,Z3749,Z7792,Z158⟩,⟨Z981,(R (R Z5005 u76 76) u106 106),Z981,Z981⟩,⟨Z2105,Z6094,Z2105,Z2105⟩,⟨(R Z2987 u26 26),Z6896,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z353,Z4030,Z353,Z353⟩,⟨(R Z1203 u22 22),Z5209,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R (R Z2293 u76 76) u100 100),(R (R Z6374 u88 88) u104 104),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u127 Z3164 127),(R Z7117 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z580,Z4626,Z580,Z580⟩,⟨Z1490,Z5502,Z1490,Z1490⟩,⟨(R u49 Z2511 49),Z6654,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3294 127),(R Z7307 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4845,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1817 u97 97),Z5827,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2731 113),(R Z6758 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3540,(R Z7553 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3814,(R Z7824 u104 104),(R u1 Z201 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R Z5042 u76 76),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2146,Z6151,Z2146,Z2146⟩,⟨(R u63 Z3031 63),(R Z6964 u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z401 u104 104),Z4166,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u90 Z1324 90),Z5256,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2349,(R Z6474 u92 92),Z2349,Z2349⟩,⟨Z3209,Z7159,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z647 79),(R Z4734 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5634 u106 106),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2542 49),Z6687,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3375,(R Z7378 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z787 79),(R Z4885 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1886,Z5853,Z1886,Z1886⟩,⟨(R u86 Z2797 86),(R (R Z6799 u88 88) u104 104),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3591,(R Z7605 u104 104),Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28786 ok28786)
