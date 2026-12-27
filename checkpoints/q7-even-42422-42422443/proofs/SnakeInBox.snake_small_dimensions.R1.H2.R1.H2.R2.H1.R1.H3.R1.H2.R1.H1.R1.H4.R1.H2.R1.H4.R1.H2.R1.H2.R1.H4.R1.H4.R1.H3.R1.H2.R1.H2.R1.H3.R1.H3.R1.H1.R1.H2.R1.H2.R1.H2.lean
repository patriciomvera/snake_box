import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s23455 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 704536) (lf 57349) (lf 57349)) (node (lf 8486322024707295297670) (lf 105014366863396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1585337444088922144) (lf 9002749779680795328532) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3522833)) (node (node (lf 11476770955) (lf 1376342) (lf 11476770955) (lf 11476770955)) (node (lf 1387141673934684180) (lf 122607492726834) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 109412288176133265261412394) (lf 8707664933691781955620) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3342661)) (node (node (lf 10537312403) (lf 837765194645454894) (lf 10537312403) (lf 10537312403)) (node (lf 516151) (lf 76969035268104) (lf 516151) (lf 516151)) (node (lf 8389566565) (lf 1098971775352242218) (lf 8389566565) (lf 8389566565)) (lf 3187075)) (node (node (lf 8117414155484147122316) (lf 122608163454984) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12470512451469747699730) (lf 1098999263142838280) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104664395965) (lf 129754720993348) (lf 139104664395965) (lf 139104664395965)) (lf 1135026965952036954))) (node (node (node (lf 1597575) (lf 7516897304) (lf 1597575) (lf 1597575)) (node (lf 1053944579064422562) (lf 122606686961702) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1876131) (lf 801722102230433812) (lf 1876131) (lf 1876131)) (lf 3490079)) (node (node (lf 1206980094371930116) (lf 100067235512366) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 7010591510958326464662) (lf 105015977476156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1639371844329750628) (lf 1062939679261229092) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3342675)) (node (node (lf 1261025489527685128) (lf 102262098362426) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1153027620231151776) (lf 90163174998024) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13872528070710259515496) (lf 129754720993328) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 107212852920344)) (node (node (lf 1826967) (lf 738667311078342668) (lf 1826967) (lf 1826967)) (node (lf 47834326425623) (lf 738667311682322444) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105583) (lf 909830485801779260) (lf 2105583) (lf 2105583)) (lf 85768349646864))) (node (node (node (lf 10000375941) (lf 105563585773596) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260750) (lf 122606955561002) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7852564549) (lf 1098959680724058132) (lf 7852564549) (lf 7852564549)) (lf 3359023)) (node (node (lf 26939175854089) (lf 105565599039546) (lf 26939175854089) (lf 26939175854089)) (node (lf 94905178124558541550600218) (lf 12818645060) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 62129856946225) (lf 1062940778772693030) (lf 62129856946225) (lf 62129856946225)) (lf 3539297)) (node (node (lf 12550627467) (lf 8053981280) (lf 12550627467) (lf 12550627467)) (node (lf 12027736550504384708614) (lf 990885382684229640) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980599019) (lf 1098989367538040880) (lf 16980599019) (lf 16980599019)) (lf 13087752250)) (node (node (lf 12886220956) (lf 105012756545548) (lf 12886220956) (lf 12886220956)) (node (lf 9224371956933029675210) (lf 990868890009862156) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658067553) (lf 1098989367538286666) (lf 8658067553) (lf 8658067553)) (lf 95663283355664))) (node (node (node (lf 13745036271621) (lf 864776897878818844) (lf 13745036271621) (lf 13745036271621)) (node (lf 133603213631667) (lf 122609640030256) (lf 133603213631667) (lf 133603213631667)) (node (lf 66528037642343) (lf 101166076002340) (lf 66528037642343) (lf 66528037642343)) (lf 3359035)) (node (node (lf 10403094675) (lf 786518) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860061) (lf 1099000918181838922) (lf 68723570860061) (lf 68723570860061)) (node (lf 7718199347) (lf 801734195516145706) (lf 7718199347) (lf 7718199347)) (lf 3285391)) (node (node (lf 85837127663781805736280076) (lf 14966128703) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14832722061) (lf 12348882952) (lf 14832722061) (lf 14832722061)) (node (lf 68727329366077) (lf 990889780730953778) (lf 68727329366077) (lf 68727329366077)) (lf 1597560)) (node (node (lf 125355399856260) (lf 1004413777510744084) (lf 125355399856260) (lf 125355399856260)) (node (lf 14832853149) (lf 990868890010025996) (lf 14832853149) (lf 14832853149)) (lf 3293443) (lf 92369445945368)))) (node (node (node (node (lf 90119) (lf 983064) (lf 90119) (lf 90119)) (node (lf 101166412513444) (lf 1004413778584485924) (lf 101166412513444) (lf 101166412513444)) (node (lf 876647) (lf 801722100888240148) (lf 876647) (lf 876647)) (lf 3408153)) (node (node (lf 11476885643) (lf 1376376) (lf 11476885643) (lf 11476885643)) (node (lf 1499191) (lf 12819300420) (lf 1499191) (lf 1499191)) (node (lf 15906726059) (lf 101166076461092) (lf 15906726059) (lf 15906726059)) (lf 3162443)) (node (node (lf 3691192343) (lf 95665028513838) (lf 3691192343) (lf 3691192343)) (node (lf 1564855) (lf 76972793364488) (lf 1564855) (lf 1564855)) (node (lf 138554908754148) (lf 909824986230177840) (lf 138554908754148) (lf 138554908754148)) (lf 3391869)) (node (node (lf 188431) (lf 14965850120) (lf 188431) (lf 188431)) (node (lf 1089990970752647314) (lf 6051198665889813790732) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9445872513900345000124) (lf 120958627938396) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 138551552344184))) (node (node (node (lf 7158066364012550996100) (lf 8053850136) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 122606687125542) (lf 1433647) (lf 1433647)) (node (lf 1990891) (lf 101165002424340) (lf 1990891) (lf 1990891)) (lf 3227941)) (node (node (lf 1171471) (lf 11677728814) (lf 1171471) (lf 1171471)) (node (lf 9076653868811560468630) (lf 1004418178241675324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980484331) (lf 8117477209723059650596) (lf 16980484331) (lf 16980484331)) (lf 3490135)) (node (node (lf 1946378251) (lf 105560633245760) (lf 1946378251) (lf 1946378251)) (node (lf 614467) (lf 990882084149297160) (lf 614467) (lf 614467)) (node (lf 1693423836756623464) (lf 990895278289027120) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 92369446002716)) (node (node (lf 1318945) (lf 105012756086796) (lf 1318945) (lf 1318945)) (node (lf 1794139) (lf 6936723446222775697420) (lf 1794139) (lf 1794139)) (node (lf 2056431) (lf 990895279094595644) (lf 2056431) (lf 2056431)) (lf 11275075600))) (node (node (node (lf 1105927) (lf 10469965852) (lf 1105927) (lf 1105927)) (node (lf 62126769446959) (lf 1062972119015325738) (lf 62126769446959) (lf 62126769446959)) (node (lf 15906676901) (lf 1098959680724336660) (lf 15906676901) (lf 15906676901)) (lf 3178801)) (node (node (lf 10035172900632860393480) (lf 138550948364346) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 103916399583387) (lf 134153237332036) (lf 103916399583387) (lf 103916399583387)) (node (lf 70926084186161) (lf 846767993974652966) (lf 70926084186161) (lf 70926084186161)) (lf 3342691)) (node (node (lf 1286173) (lf 14965792776) (lf 1286173) (lf 1286173)) (node (lf 58829979607051) (lf 12348424200) (lf 58829979607051) (lf 58829979607051)) (node (lf 16846315707) (lf 120953259130928) (lf 16846315707) (lf 16846315707)) (lf 14631329882)) (node (node (lf 417827) (lf 1098983321835044876) (lf 417827) (lf 417827)) (node (lf 9224371956382669815962) (lf 6936777489418304241676) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658034753) (lf 105558888153104))) (node (node (node (lf 1138699) (lf 1134992876326535196) (lf 1138699) (lf 1138699)) (node (lf 1089973376418857106) (lf 129749620351024) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1621361843598311524) (lf 909817289648767012) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3350935)) (node (node (lf 14161207443) (lf 14630518874) (lf 14161207443) (lf 14161207443)) (node (lf 8389107741) (lf 1099000918718709842) (lf 8389107741) (lf 8389107741)) (node (lf 16443662515) (lf 909820588183650346) (lf 16443662515) (lf 16443662515)) (lf 3506545)) (node (node (lf 103914386186381) (lf 105013292728328) (lf 103914386186381) (lf 103914386186381)) (node (lf 1941645) (lf 990895278289027080) (lf 1941645) (lf 1941645)) (node (lf 114852675792889672658419772) (lf 1098976173398474802) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 107214061436974)) (node (node (lf 10847144912192639614982) (lf 1062972117538930708) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1810589) (lf 9003001976861882023948) (lf 1810589) (lf 1810589)) (lf 3178761) (lf 85767141687320)))) (node (node (node (node (lf 77978150488493595035746308) (lf 95665028186136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736881380318601250) (lf 105014367158308) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 942187) (lf 81368558469140) (lf 942187) (lf 942187)) (lf 3244315)) (node (node (lf 1155085) (lf 11275075670) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503480342) (lf 122609103994954) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16846250155) (lf 7453331372673524531236) (lf 16846250155) (lf 16846250155)) (lf 3359055)) (node (node (lf 5838921751) (lf 837769594302578742) (lf 5838921751) (lf 5838921751)) (node (lf 11806492703664705601568) (lf 801722100888010760) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8121147447) (lf 1098976173398310960) (lf 8121147447) (lf 8121147447)) (lf 3441023)) (node (node (lf 1319055) (lf 122610311200776) (lf 1319055) (lf 1319055)) (node (lf 16443482323) (lf 666609717644263436) (lf 16443482323) (lf 16443482323)) (node (lf 1056887) (lf 1099008063799459948) (lf 1056887) (lf 1056887)) (lf 119852807421968))) (node (node (node (lf 2483101701) (lf 11275567132) (lf 2483101701) (lf 2483101701)) (node (lf 91277957943850287122169870) (lf 1004423674323501094) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1876069) (lf 846758098370002964) (lf 1876069) (lf 1876069)) (lf 3211559)) (node (node (lf 5301723147) (lf 102266795671606) (lf 5301723147) (lf 5301723147)) (node (lf 12416630952) (lf 1099000917242314812) (lf 12416630952) (lf 12416630952)) (node (lf 7584211023) (lf 990882084955062308) (lf 7584211023) (lf 7584211023)) (lf 3277149)) (node (node (lf 6107389979) (lf 119853210615886) (lf 6107389979) (lf 6107389979)) (node (lf 178127595151426) (lf 846767993437601800) (lf 178127595151426) (lf 178127595151426)) (node (lf 8389615707) (lf 4698177584) (lf 8389615707) (lf 8389615707)) (lf 107212853477404)) (node (node (lf 6509830173) (lf 122607895674892) (lf 6509830173) (lf 6509830173)) (node (lf 67626206978123) (lf 9002758782482003574796) (lf 67626206978123) (lf 67626206978123)) (node (lf 2023647) (lf 1098981670956892220) (lf 2023647) (lf 2023647)) (lf 12885426192))) (node (node (node (lf 4764803079) (lf 783712104586002460) (lf 4764803079) (lf 4764803079)) (node (lf 1369155863667154990) (lf 12348547120) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 7449944167) (lf 8707610890496253411364) (lf 7449944167) (lf 7449944167)) (lf 3375413)) (node (node (lf 1812111379) (lf 12885819456) (lf 1812111379) (lf 1812111379)) (node (lf 9224227824150620029082) (lf 122610311200838) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13577380161132323209264) (lf 1062940778772856870) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3309929)) (node (node (lf 51129505521685) (lf 14965792816) (lf 51129505521685) (lf 51129505521685)) (node (lf 12175328519691862294538) (lf 6979715080) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9298289549712696230074) (lf 134148204068912) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1597536)) (node (node (lf 1466531) (lf 1004396185324437524) (lf 1466531) (lf 1466531)) (node (lf 68725718605853) (lf 101164465848332) (lf 68725718605853) (lf 68725718605853)) (lf 17249050817) (lf 138546787303440))) (node (node (node (lf 5033271307) (lf 1134992876326617116) (lf 5033271307) (lf 5033271307)) (node (lf 7852236851) (lf 134155384815664) (lf 7852236851) (lf 7852236851)) (node (lf 8255283307) (lf 1098968476816900132) (lf 8255283307) (lf 8255283307)) (lf 3506497)) (node (node (lf 7748434236364146507923) (lf 917600) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139101174472861) (lf 129755190755432) (lf 139101174472861) (lf 139101174472861)) (node (lf 16846315699) (lf 846770192997908522) (lf 16846315699) (lf 16846315699)) (lf 3309941)) (node (node (lf 103914386137229) (lf 122606552645640) (lf 103914386137229) (lf 103914386137229)) (node (lf 43435743043599) (lf 120952453627912) (lf 43435743043599) (lf 43435743043599)) (node (lf 139105067245805) (lf 1062947375842918450) (lf 139105067245805) (lf 139105067245805)) (lf 981891933633462330)) (node (node (lf 100616656707719) (lf 90164181729316) (lf 100616656707719) (lf 100616656707719)) (node (lf 794719) (lf 738671705970737172) (lf 794719) (lf 794719)) (lf 3178765) (lf 1376280)))) (node (node (node (node (lf 1597573) (lf 105559559241752) (lf 1597573) (lf 1597573)) (node (lf 102816082649227) (lf 1062972118612672548) (lf 102816082649227) (lf 102816082649227)) (node (lf 1892581) (lf 1098959680723877908) (lf 1892581) (lf 1892581)) (lf 3490077)) (node (node (lf 9887580933094851559428) (lf 138549740404832) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 101717107859607) (lf 14966784104) (lf 101717107859607) (lf 101717107859607)) (node (lf 68727060930667) (lf 8707709969688055742500) (lf 68727060930667) (lf 68727060930667)) (lf 3539279)) (node (node (lf 13745439023113) (lf 100063075106870) (lf 13745439023113) (lf 13745439023113)) (node (lf 141300197728441) (lf 990873288056143880) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577781943) (lf 111063023042608) (lf 16577781943) (lf 16577781943)) (lf 286736)) (node (node (lf 1269903) (lf 129757338238984) (lf 1269903) (lf 1269903)) (node (lf 2007189) (lf 6936714439023520940044) (lf 2007189) (lf 2007189)) (node (lf 974959) (lf 103361072889916) (lf 974959) (lf 974959)) (lf 10469212176))) (node (node (node (lf 4630618117) (lf 92369446633500) (lf 4630618117) (lf 4630618117)) (node (lf 131403384971407) (lf 122606955397162) (lf 131403384971407) (lf 131403384971407)) (node (lf 7047258149) (lf 81368558632980) (lf 7047258149) (lf 7047258149)) (lf 3162411)) (node (node (lf 11745222791) (lf 12214599734) (lf 11745222791) (lf 11745222791)) (node (lf 33539064487979) (lf 122609103093828) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040943791) (lf 1098968476817358884) (lf 16040943791) (lf 16040943791)) (lf 3440993)) (node (node (lf 12550643867) (lf 138546787385430) (lf 12550643867) (lf 12550643867)) (node (lf 1459221259480481796) (lf 1062940778772611080) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255266875) (lf 129749620391984) (lf 8255266875) (lf 8255266875)) (lf 1376323)) (node (node (lf 4362346513) (lf 122604942311436) (lf 4362346513) (lf 4362346513)) (node (lf 67626072629275) (lf 801717702841729036) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445859000902036996286) (lf 1098999263142838340) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 786448))) (node (node (node (lf 11208351879) (lf 837755299040804892) (lf 11208351879) (lf 11208351879)) (node (lf 3959873587) (lf 12818350128) (lf 3959873587) (lf 3959873587)) (node (lf 6912794663) (lf 7453250307880231714852) (lf 6912794663) (lf 6912794663)) (lf 3408183)) (node (node (lf 3422773267) (lf 917582) (lf 3422773267) (lf 3422773267)) (node (lf 4362575931) (lf 1004418179181199434) (lf 4362575931) (lf 4362575931)) (node (lf 7852679219) (lf 9003001991155533185062) (lf 7852679219) (lf 7852679219)) (lf 3195245)) (node (node (lf 51131384569877) (lf 14965850175) (lf 51131384569877) (lf 51131384569877)) (node (lf 1810635) (lf 990889780730806280) (lf 1810635) (lf 1810635)) (node (lf 70926889558125) (lf 1098979476094484530) (lf 70926889558125) (lf 70926889558125)) (lf 1597552)) (node (node (lf 92370051022980) (lf 1004406080929234964) (lf 92370051022980) (lf 92370051022980)) (node (lf 1567320846287716380) (lf 8117414146134136815628) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3195139) (lf 8053850128))) (node (node (node (lf 5033385995) (lf 12215189558) (lf 5033385995) (lf 5033385995)) (node (lf 4093943829) (lf 122607492431922) (lf 4093943829) (lf 4093943829)) (node (lf 7449960491) (lf 801730898323456036) (lf 7449960491) (lf 7449960491)) (lf 3195205)) (node (node (lf 1946361877) (lf 16912449648) (lf 1946361877) (lf 1946361877)) (node (lf 138551351550108) (lf 1099008064269221996) (lf 138551351550108) (lf 138551351550108)) (node (lf 8121131123) (lf 909820588183814186) (lf 8121131123) (lf 8121131123)) (lf 3424633)) (node (node (lf 6936696433977169445004) (lf 14965669896) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 63228026216531) (lf 111057654333448) (lf 63228026216531) (lf 63228026216531)) (node (lf 141304224719037) (lf 103366441893948) (lf 141304224719037) (lf 141304224719037)) (lf 13087014990)) (node (node (lf 6715398561535624495238) (lf 105015709827108) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1827035) (lf 738671707312914452) (lf 1827035) (lf 1827035)) (lf 3326221) (lf 12214255640))))) (node (node (node (node (node (lf 90117) (lf 14630469656) (lf 90117) (lf 90117)) (node (lf 101716168335525) (lf 122606552907812) (lf 101716168335525) (lf 101716168335525)) (node (lf 843877) (lf 747678905225494548) (lf 843877) (lf 843877)) (lf 3277077)) (node (node (lf 13624254603) (lf 14631108698) (lf 13624254603) (lf 13624254603)) (node (lf 1387172460931465252) (lf 1062972119552196658) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 16040960235) (lf 9002812838871671652388) (lf 16040960235) (lf 16040960235)) (lf 3162439)) (node (node (lf 10537312389) (lf 837765196256067630) (lf 10537312389) (lf 10537312389)) (node (lf 516143) (lf 846753699786227720) (lf 516143) (lf 516143)) (node (lf 13724936103172250681444) (lf 101167015542832) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3219847)) (node (node (lf 8117414157133615890572) (lf 12818350088) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12470512453668770955282) (lf 129749620686856) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 139104127525053) (lf 134152767569988) (lf 139104127525053) (lf 139104127525053)) (lf 13087146080))) (node (node (node (lf 1204363) (lf 119853210615832) (lf 1204363) (lf 1204363)) (node (lf 1053937981793255562) (lf 1004400584578973734) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1925351) (lf 801722104512135188) (lf 1925351) (lf 1925351)) (lf 3522847)) (node (node (lf 10537246859) (lf 102266258800686) (lf 10537246859) (lf 10537246859)) (node (lf 9076653869361651925158) (lf 122608163520572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1639378441600868458) (lf 1098968476817063972) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3359063)) (node (node (lf 1261025489527668744) (lf 1135009369001033786) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1153027620231119008) (lf 801730896981164040) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13872528070710259515496) (lf 134152767569968) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 1335320)) (node (node (lf 1564815) (lf 1004392886252634124) (lf 1564815) (lf 1564815)) (node (lf 12618104422856248672326) (lf 8707601870102859120652) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2105567) (lf 9002920938456868274236) (lf 2105567) (lf 2105567)) (lf 85769960259600))) (node (node (node (lf 11074117765) (lf 119857237147676) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176664227982) (lf 122606955577386) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852564517) (lf 990873288862040084) (lf 7852564517) (lf 7852564517)) (lf 3440943)) (node (node (lf 18143082815497) (lf 12483035194) (lf 18143082815497) (lf 18143082815497)) (node (lf 103916399648939) (lf 14966128708) (lf 103916399648939) (lf 103916399648939)) (node (lf 62129856913457) (lf 1098969576328527910) (lf 62129856913457) (lf 62129856913457)) (lf 3162467)) (node (node (lf 14698111115) (lf 138546787516512) (lf 14698111115) (lf 14698111115)) (node (lf 1663051) (lf 93465468026888) (lf 1663051) (lf 1663051)) (node (lf 16980599003) (lf 115455700910128) (lf 16980599003) (lf 16980599003)) (lf 13087801408)) (node (node (lf 303139) (lf 122604942589964) (lf 303139) (lf 303139)) (node (lf 8191345281055680184474) (lf 76972793659404) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658067521) (lf 1098999263142936668) (lf 8658067521) (lf 8658067521)) (lf 95663954444304))) (node (node (node (lf 1188959098322862084) (lf 85767678967836) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 837769598262853778) (lf 122610311200816) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66528037642341) (lf 846766893926055972) (lf 66528037642341) (lf 66528037642341)) (lf 3391803)) (node (node (lf 12013707411) (lf 917590) (lf 12013707411) (lf 12013707411)) (node (lf 4362575901) (lf 1004423677276291154) (lf 4362575901) (lf 4362575901)) (node (lf 16577896691) (lf 101166478655530) (lf 16577896691) (lf 16577896691)) (lf 3441009)) (node (node (lf 85837127663781805736230924) (lf 129757338239039) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15906463885) (lf 129754720993288) (lf 15906463885) (lf 15906463885)) (node (lf 68727329235005) (lf 97863514751026) (lf 68727329235005) (lf 68727329235005)) (lf 16912449571)) (node (node (lf 1368103) (lf 1004418175557320724) (lf 1368103) (lf 1368103)) (node (lf 16980353243) (lf 76972793823244) (lf 16980353243) (lf 16980353243)) (lf 3318163) (lf 10469212184)))) (node (node (node (node (lf 155655) (lf 16912449560) (lf 155655) (lf 155655)) (node (lf 12349415590) (lf 1004418176631062564) (lf 12349415590) (lf 12349415590)) (node (lf 942183) (lf 101165002260500) (lf 942183) (lf 942183)) (lf 3424537)) (node (node (lf 13624369291) (lf 16912810108) (lf 13624369291) (lf 13624369291)) (node (lf 11437260579116744491030) (lf 14966784068) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16040943819) (lf 1062950678135930916) (lf 16040943819) (lf 16040943819)) (lf 3244363)) (node (node (lf 5838675991) (lf 95665565466670) (lf 5838675991) (lf 5838675991)) (node (lf 1564847) (lf 1062926485121237000) (lf 1564847) (lf 1564847)) (node (lf 8121147507) (lf 990889780730806320) (lf 8121147507) (lf 8121147507)) (lf 3416479)) (node (node (lf 86441664369572614215221262) (lf 111063492804616) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1810643) (lf 666609713886167052) (lf 1810643) (lf 1810643)) (node (lf 9445872513899808129212) (lf 1062970470687408220) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 85763786211344))) (node (node (node (lf 1089541) (lf 138546787385368) (lf 1089541) (lf 1089541)) (node (lf 26941189349415) (lf 122606687141926) (lf 26941189349415) (lf 26941189349415)) (node (lf 1925315) (lf 101165002719252) (lf 1925315) (lf 1925315)) (lf 3309861)) (node (node (lf 1140973579) (lf 11677859886) (lf 1140973579) (lf 1140973579)) (node (lf 106115288719529) (lf 1004423675799896124) (lf 106115288719529) (lf 106115288719529)) (node (lf 16980484325) (lf 909817291662245924) (lf 16980484325) (lf 16980484325)) (lf 3539287)) (node (node (lf 3959660571) (lf 105561170247744) (lf 3959660571) (lf 3959660571)) (node (lf 680003) (lf 90166933094408) (lf 680003) (lf 680003)) (node (lf 1693423836756607080) (lf 103361072824368) (lf 1693423836756607080) (lf 1693423836756607080)) (lf 13087506460)) (node (node (lf 2214830105) (lf 122604942131212) (lf 2214830105) (lf 2214830105)) (node (lf 51133398278219) (lf 747674508521160716) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056415) (lf 8707854098070271393852) (lf 2056415) (lf 2056415)) (lf 11677319184))) (node (node (node (lf 1006706695) (lf 138548935098396) (lf 1006706695) (lf 1006706695)) (node (lf 62125695688721) (lf 1099000916034355242) (lf 62125695688721) (lf 62125695688721)) (node (lf 16443547813) (lf 9003074038853966594068) (lf 16443547813) (lf 16443547813)) (lf 3211569)) (node (node (lf 10035244966473436872716) (lf 12885606464) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 138001394393259) (lf 134155384815684) (lf 138001394393259) (lf 138001394393259)) (node (lf 70926084153393) (lf 8117414160427787976742) (lf 70926084153393) (lf 70926084153393)) (lf 3178857)) (node (node (lf 51129237069845) (lf 122605479125012) (lf 51129237069845) (lf 51129237069845)) (node (lf 12175328519692063694914) (lf 103358119936008) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846250203) (lf 1062970465587003440) (lf 16846250203) (lf 16846250203)) (lf 786467)) (node (node (lf 1351843) (lf 1099000914021089292) (lf 1351843) (lf 1351843)) (node (lf 1810525) (lf 8117369110137863028748) (lf 1810525) (lf 1810525)) (lf 8657969249) (lf 105559559241744))) (node (node (node (lf 1006739467) (lf 981870488727535644) (lf 1006739467) (lf 1006739467)) (node (lf 8929061901273685835922) (lf 129757338239024) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1621361844068098148) (lf 990882084149395492) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3375425)) (node (node (lf 12013756563) (lf 14630649946) (lf 12013756563) (lf 12013756563)) (node (lf 106115557187741) (lf 122610311299164) (lf 106115557187741) (lf 106115557187741)) (node (lf 16577880275) (lf 1062942977795948586) (lf 16577880275) (lf 16577880275)) (lf 3539313)) (node (node (lf 88521223348365) (lf 122605478772744) (lf 88521223348365) (lf 88521223348365)) (node (lf 15906611341) (lf 103361072824328) (lf 15906611341) (lf 15906611341)) (node (lf 114852675792889672658288700) (lf 990889781536456754) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 878304194132918326)) (node (node (lf 100617059377319) (lf 1099000914557960212) (lf 100617059377319) (lf 100617059377319)) (node (lf 16980353181) (lf 1062926485121990668) (lf 16980353181) (lf 16980353181)) (lf 3211529) (lf 981870486713761816)))) (node (node (node (node (lf 1106053) (lf 1135007169977434136) (lf 1106053) (lf 1106053)) (node (lf 10994736874783047434250) (lf 90166933577764) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 876579) (lf 990873288056373268) (lf 876579) (lf 876579)) (lf 3375389)) (node (node (lf 15944059559947) (lf 138549740404822) (lf 15944059559947) (lf 15944059559947)) (node (lf 101717107957927) (lf 122609640865874) (lf 101717107957927) (lf 101717107957927)) (node (lf 15772246187) (lf 7748479277853414228004) (lf 15772246187) (lf 15772246187)) (lf 3440975)) (node (node (lf 12282159251) (lf 100062001283126) (lf 12282159251) (lf 12282159251)) (node (lf 96718788228421268288176160) (lf 101165002031112) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7986798647) (lf 103366441533488) (lf 7986798647) (lf 7986798647)) (lf 3473791)) (node (node (lf 1564833) (lf 12818645000) (lf 1564833) (lf 1564833)) (node (lf 16443400341) (lf 6272631652368769122316) (lf 16443400341) (lf 16443400341)) (node (lf 1007735) (lf 103358791188540) (lf 1007735) (lf 1007735)) (lf 6442647568))) (node (node (node (lf 4630585349) (lf 92369446354972) (lf 4630585349) (lf 4630585349)) (node (lf 91277957943850287122137102) (lf 122606687420454) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7315726437) (lf 846758100785922068) (lf 7315726437) (lf 7315726437)) (lf 3227943)) (node (node (lf 5301723143) (lf 105565330604086) (lf 5301723143) (lf 5301723143)) (node (lf 105565532897448) (lf 12818366532) (lf 105565532897448) (lf 105565532897448)) (node (lf 7584210991) (lf 8707854084876131860516) (lf 7584210991) (lf 7584210991)) (lf 3318163)) (node (node (lf 85232590957988797898440714) (lf 119854821228622) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 178125514752004) (lf 91264028819464) (lf 178125514752004) (lf 178125514752004)) (node (lf 8389615675) (lf 111055641018416) (lf 8389615675) (lf 8389615675)) (lf 1134992876326117404)) (node (node (lf 2214797329) (lf 1004406080392364044) (lf 2214797329) (lf 2214797329)) (node (lf 67626072694859) (lf 8117333081340843999244) (lf 67626072694859) (lf 67626072694859)) (node (lf 2023615) (lf 111057654333508) (lf 2023615) (lf 2023615)) (lf 638992))) (node (node (node (lf 4764852231) (lf 783712105122873372) (lf 4764852231) (lf 4764852231)) (node (lf 1369155862660497424) (lf 12819300400) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 7986815079) (lf 765702099828031524) (lf 7986815079) (lf 7986815079)) (lf 3391797)) (node (node (lf 3422724115) (lf 12885884992) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150619963546) (lf 14966128710) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990771) (lf 8117477210822571278374) (lf 1990771) (lf 1990771)) (lf 3342697)) (node (node (lf 51129505521677) (lf 14966784063) (lf 51129505521677) (lf 51129505521677)) (node (lf 15772377291) (lf 129749620228104) (lf 15772377291) (lf 15772377291)) (node (lf 2072701) (lf 1099008059235991600) (lf 2072701) (lf 2072701)) (lf 917539)) (node (node (lf 1351717) (lf 81368088707092) (lf 1351717) (lf 1351717)) (node (lf 68725987057693) (lf 1062950676525318156) (lf 68725987057693) (lf 68725987057693)) (lf 17249042624) (lf 119853210615824))) (node (node (node (lf 2885804043) (lf 85769960947740) (lf 2885804043) (lf 2885804043)) (node (lf 3422855189) (lf 122607895986226) (lf 3422855189) (lf 3422855189)) (node (lf 7315742795) (lf 828760198977306660) (lf 7315742795) (lf 7315742795)) (lf 3522881)) (node (node (lf 1220629) (lf 983136) (lf 1220629) (lf 1220629)) (node (lf 105565801365660) (lf 129757338239080) (lf 105565801365660) (lf 105565801365660)) (node (lf 16309182643) (lf 7453331375972059414570) (lf 16309182643) (lf 16309182643)) (lf 3252619)) (node (node (lf 121506572181645) (lf 105014769303560) (lf 121506572181645) (lf 121506572181645)) (node (lf 12322920488879339945998) (lf 6979878920) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139105067245757) (lf 1098976173398753330) (lf 139105067245757) (lf 139105067245757)) (lf 102262634922019)) (node (node (lf 127005875314855) (lf 105014366699556) (lf 127005875314855) (lf 127005875314855)) (node (lf 778331) (lf 6567779561946705330196) (lf 778331) (lf 778331)) (lf 3195149) (lf 11275075608)))) (node (node (node (node (lf 1138823) (lf 119852807864344) (lf 1138823) (lf 1138823)) (node (lf 129205167055019) (lf 1098983323445657636) (lf 129205167055019) (lf 129205167055019)) (node (lf 1925349) (lf 828760197903564820) (lf 1925349) (lf 1925349)) (lf 3359007)) (node (node (lf 1206973497100812292) (lf 11275272304) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 135802102669479) (lf 129755191378028) (lf 135802102669479) (lf 135802102669479)) (node (lf 68727060930661) (lf 9002857874867945439268) (lf 68727060930661) (lf 68727060930661)) (lf 3162451)) (node (node (lf 18143619751945) (lf 864793390553235514) (lf 18143619751945) (lf 18143619751945)) (node (lf 869299194305118368) (lf 81370839941128) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 135805928259766) (lf 115461069619248) (lf 135805928259766) (lf 135805928259766)) (lf 548880)) (node (node (lf 1564827) (lf 134155384815624) (lf 1564827) (lf 1564827)) (node (lf 16443482261) (lf 7453223273088327909388) (lf 16443482261) (lf 16443482261)) (node (lf 115457138689183988937637950) (lf 1062952873400762428) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 819740897712504848))) (node (node (node (lf 2483200005) (lf 95667980976156) (lf 2483200005) (lf 2483200005)) (node (lf 131403384938639) (lf 122607895920682) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852630117) (lf 81370840334356) (lf 7852630117) (lf 7852630117)) (lf 3195179)) (node (node (lf 95667109314694) (lf 12214730806) (lf 95667109314694) (lf 95667109314694)) (node (lf 67623924949035) (lf 122609640030276) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040911023) (lf 801731996492890150) (lf 16040911023) (lf 16040911023)) (lf 3473761)) (node (node (lf 14698127515) (lf 138546787516502) (lf 14698127515) (lf 14698127515)) (node (lf 56630687948871) (lf 1098969576328445960) (lf 56630687948871) (lf 56630687948871)) (node (lf 8255135803) (lf 134148203774000) (lf 8255135803) (lf 8255135803)) (lf 1597608)) (node (node (lf 6509830161) (lf 1004413776973873164) (lf 6509830161) (lf 6509830161)) (node (lf 104576584825608357357961242) (lf 101164465389580) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105473) (lf 129749620686916) (lf 2105473) (lf 2105473)) (lf 917520))) (node (node (node (lf 11208417415) (lf 837755300114546716) (lf 11208417415) (lf 11208417415)) (node (lf 7717969971) (lf 14965833776) (lf 7717969971) (lf 7717969971)) (node (lf 16040911015) (lf 765702103586127908) (lf 16040911015) (lf 16040911015)) (lf 3424567)) (node (node (lf 5570256915) (lf 983118) (lf 5570256915) (lf 5570256915)) (node (lf 68723839311931) (lf 1004423676739420234) (lf 68723839311931) (lf 68723839311931)) (node (lf 7986896979) (lf 1062940778773151782) (lf 7986896979) (lf 7986896979)) (lf 3244397)) (node (node (lf 51131384569869) (lf 122609103093823) (lf 51131384569869) (lf 51131384569869)) (node (lf 1941707) (lf 97863514603528) (lf 1941707) (lf 1941707)) (node (lf 70926889558109) (lf 846774591044419634) (lf 70926889558109) (lf 70926889558109)) (lf 983075)) (node (node (lf 125355601207458) (lf 105013293121556) (lf 125355601207458) (lf 125355601207458)) (node (lf 1567320846489067548) (lf 846753702739410956) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 3219847) (lf 138546787385360))) (node (node (node (lf 5033517067) (lf 12483625018) (lf 5033517067) (lf 5033517067)) (node (lf 7852236837) (lf 122607492448306) (lf 7852236837) (lf 7852236837)) (node (lf 8255266891) (lf 7453286336677250744356) (lf 8255266891) (lf 8255266891)) (lf 3227973)) (node (node (lf 1677893637) (lf 16912449656) (lf 1677893637) (lf 1677893637)) (node (lf 1564735) (lf 1099008066416705644) (lf 1564735) (lf 1564735)) (node (lf 8389566579) (lf 93465468239914) (lf 8389566579) (lf 8389566579)) (lf 3449251)) (node (node (lf 8117288054694580748428) (lf 122607492284424) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 50033618214931) (lf 1062960569982205960) (lf 50033618214931) (lf 50033618214931)) (node (lf 141304224653501) (lf 1062952878501363772) (lf 141304224653501) (lf 141304224653501)) (lf 138551552344142)) (node (node (lf 8486322024707362447522) (lf 122607895871524) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 70925010313249) (lf 738671707447132180) (lf 70925010313249) (lf 70925010313249)) (lf 3375377) (lf 12482723864))))) (node (node (node (node (node (lf 155653) (lf 786456) (lf 155653) (lf 155653)) (node (lf 101166412513444) (lf 105014366879780) (lf 101166412513444) (lf 101166412513444)) (node (lf 876645) (lf 8707610881700160389140) (lf 876645) (lf 876645)) (lf 3326229)) (node (node (lf 11476787339) (lf 1376352) (lf 11476787339) (lf 11476787339)) (node (lf 1387172460931465236) (lf 1099000916571226162) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 16846266603) (lf 846777896021753892) (lf 16846266603) (lf 16846266603)) (lf 3293511)) (node (node (lf 85771907383428) (lf 864786791738638382) (lf 85771907383428) (lf 85771907383428)) (node (lf 1581247) (lf 76970377445384) (lf 1581247) (lf 1581247)) (node (lf 16980549875) (lf 846774590507466800) (lf 16980549875) (lf 16980549875)) (lf 3244411)) (node (node (lf 221207) (lf 14965833736) (lf 221207) (lf 221207)) (node (lf 16309248211) (lf 134148204068872) (lf 16309248211) (lf 16309248211)) (node (lf 9445872513900345131228) (lf 111063023288394) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 13087211632))) (node (node (node (lf 1597579) (lf 119854821228568) (lf 1597579) (lf 1597579)) (node (lf 1053944578863022218) (lf 105015709843494) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1990887) (lf 9002812830075578630164) (lf 1990887) (lf 1990887)) (lf 3178789)) (node (node (lf 10537246853) (lf 105564793733166) (lf 10537246853) (lf 10537246853)) (node (lf 9076653869361651925142) (lf 122608163536956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1639378441399517284) (lf 90166933372964) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3424599)) (node (node (lf 1269787) (lf 1135009369001230394) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 846766893925957640) (lf 565315) (lf 565315)) (node (lf 1693423836756623476) (lf 103358656905264) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 1597464)) (node (node (lf 1826959) (lf 1004393985764278284) (lf 1826959) (lf 1826959)) (node (lf 12618104422856248672278) (lf 9002749775282748817420) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105535) (lf 8117513251714218213436) (lf 2105535) (lf 2105535)) (lf 1134992876326060048))) (node (node (node (lf 11074183301) (lf 10469769244) (lf 11074183301) (lf 11074183301)) (node (lf 8781505959233624260750) (lf 1004423674591936554) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6778560549) (lf 8707854076080038838292) (lf 6778560549) (lf 6778560549)) (lf 3506479)) (node (node (lf 26939175837705) (lf 12483166266) (lf 26939175837705) (lf 26939175837705)) (node (lf 103916399648923) (lf 129755190755396) (lf 103916399648923) (lf 103916399648923)) (node (lf 70926084186217) (lf 8707664934791293583398) (lf 70926084186217) (lf 70926084186217)) (lf 3228003)) (node (node (lf 14698373275) (lf 138546787582048) (lf 14698373275) (lf 14698373275)) (node (lf 58829979639883) (lf 1062942977795899400) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980598971) (lf 1062964968028782640) (lf 16980598971) (lf 16980598971)) (lf 1597518)) (node (node (lf 319523) (lf 1062954524816015372) (lf 319523) (lf 319523)) (node (lf 9224371956933029675162) (lf 1062926485121531916) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034801) (lf 1099008059235991656) (lf 8658034801) (lf 8658034801)) (lf 100062001020944))) (node (node (node (lf 1188963496369373188) (lf 85768350056476) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1089973376620322978) (lf 6979838000) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 13282196226605860044900) (lf 90164517273636) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3440955)) (node (node (lf 14161191059) (lf 983126) (lf 14161191059) (lf 14161191059)) (node (lf 8389140541) (lf 122609640210514) (lf 8389140541) (lf 8389140541)) (node (lf 16846332147) (lf 846770192460939306) (lf 16846332147) (lf 16846332147)) (lf 3457393)) (node (node (lf 86322065875085) (lf 105012755791880) (lf 86322065875085) (lf 86322065875085)) (node (lf 1941725) (lf 103358656905224) (lf 1941725) (lf 1941725)) (node (lf 68726792364093) (lf 1062947375842623538) (lf 68726792364093) (lf 68726792364093)) (lf 16912449603)) (node (node (lf 10847144912193109418018) (lf 1004423673115541524) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 139103053766813) (lf 1062926485121695756) (lf 139103053766813) (lf 139103053766813)) (lf 3326211) (lf 837755296490422296)))) (node (node (node (node (lf 155659) (lf 864786790262095896) (lf 155659) (lf 155659)) (node (lf 12349415588) (lf 1004423674189283364) (lf 12349415588) (lf 12349415588)) (node (lf 843843) (lf 846758097833033748) (lf 843843) (lf 843843)) (lf 3473689)) (node (node (lf 13624500363) (lf 102265856655418) (lf 13624500363) (lf 13624500363)) (node (lf 11437512784544503578662) (lf 12819300422) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16040943787) (lf 1098979475154960420) (lf 16040943787) (lf 16040943787)) (lf 3260747)) (node (node (lf 5838659603) (lf 1135002771931267118) (lf 5838659603) (lf 5838659603)) (node (lf 1581121) (lf 738671705165299720) (lf 1581121) (lf 1581121)) (node (lf 8121147495) (lf 97863514603568) (lf 8121147495) (lf 8121147495)) (lf 3359103)) (node (node (lf 1319067) (lf 122609103093768) (lf 1319067) (lf 1319067)) (node (lf 2007251) (lf 828743704692031500) (lf 2007251) (lf 2007251)) (node (lf 9335178535360133824700) (lf 129754720993384) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 196624))) (node (node (node (lf 872488965) (lf 138546787516440) (lf 872488965) (lf 872488965)) (node (lf 61026184060971) (lf 1004413778718703654) (lf 61026184060971) (lf 61026184060971)) (node (lf 1990851) (lf 1062950677062189076) (lf 1990851) (lf 1990851)) (lf 3326245)) (node (node (lf 3154255887) (lf 11677925422) (lf 3154255887) (lf 3154255887)) (node (lf 105565532897448) (lf 122608163815484) (lf 105565532897448) (lf 105565532897448)) (node (lf 138554371817700) (lf 8707773020082839044132) (lf 138554371817700) (lf 138554371817700)) (lf 3359067)) (node (node (lf 6107144219) (lf 6443155534) (lf 6107144219) (lf 6107144219)) (node (lf 1663171) (lf 1062939679260966920) (lf 1663171) (lf 1663171)) (node (lf 8389615731) (lf 1062952873400696880) (lf 8389615731) (lf 8389615731)) (lf 878297595318222876)) (node (node (lf 2214830097) (lf 1004400582834143244) (lf 2214830097) (lf 2214830097)) (node (lf 67626206978131) (lf 8117315066942334484492) (lf 67626206978131) (lf 67626206978131)) (node (lf 2056383) (lf 9003002003250161090620) (lf 2056383) (lf 2056383)) (lf 12214255632))) (node (node (node (lf 1543577607) (lf 7084333436405832597532) (lf 1543577607) (lf 1543577607)) (node (lf 62126769446929) (lf 105015306240048) (lf 62126769446929) (lf 62126769446929)) (node (lf 134156258156708) (lf 747687701318516772) (lf 134156258156708) (lf 134156258156708)) (lf 3244337)) (node (node (lf 10035244966473436872712) (lf 119859653066816) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 7010609527555859234970) (lf 122609103093830) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 13577380161132323242088) (lf 8707709970787567370278) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3211625)) (node (node (lf 51129237069837) (lf 122606552866852) (lf 51129237069837) (lf 51129237069837)) (node (lf 12175256455500754599946) (lf 4563795976) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846250171) (lf 1098999263142838320) (lf 16846250171) (lf 16846250171)) (lf 1335392)) (node (node (lf 1368227) (lf 860277698713649172) (lf 1368227) (lf 1368227)) (node (lf 68725987057755) (lf 801717706465624076) (lf 68725987057755) (lf 68725987057755)) (lf 8657969217) (lf 6443155472))) (node (node (node (lf 1812045835) (lf 85769423945756) (lf 1812045835) (lf 1812045835)) (node (lf 4094058533) (lf 134148203733040) (lf 4094058533) (lf 4094058533)) (node (lf 1925227) (lf 90166933192740) (lf 1925227) (lf 1925227)) (lf 3440961)) (node (node (lf 14161240211) (lf 14630715482) (lf 14161240211) (lf 14161240211)) (node (lf 139101174472891) (lf 1062972122370768988) (lf 139101174472891) (lf 139101174472891)) (node (lf 16577880243) (lf 1098971775351783466) (lf 16577880243) (lf 16577880243)) (lf 3195253)) (node (node (lf 103914654638229) (lf 105014366601224) (lf 103914654638229) (lf 103914654638229)) (node (lf 129757137682572) (lf 1062952873400696840) (lf 129757137682572) (lf 129757137682572)) (node (lf 114852675792889672121417788) (lf 8707854092572713254962) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 107214598307894)) (node (node (lf 96218610196615) (lf 1004393987374891044) (lf 96218610196615) (lf 96218610196615)) (node (lf 16980353181) (lf 1098955282677825548) (lf 16980353181) (lf 16980353181)) (lf 3293449) (lf 85768349646872)))) (node (node (node (node (lf 1138821) (lf 102262634922008) (lf 1138821) (lf 1138821)) (node (lf 10994736881380117200906) (lf 122606553202724) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 942115) (lf 81370840170516) (lf 942115) (lf 942115)) (lf 3391773)) (node (node (lf 15944059559941) (lf 119858042634330) (lf 15944059559941) (lf 15944059559941)) (node (lf 101717107957911) (lf 122610311954524) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224444023324234301610) (lf 8117414159328276348964) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457359)) (node (node (lf 12282159239) (lf 100063075024950) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705503264) (lf 846758097832804360) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7986667575) (lf 12348588080) (lf 7986667575) (lf 7986667575)) (lf 3506559)) (node (node (lf 1826977) (lf 14966128648) (lf 1826977) (lf 1826977)) (node (lf 2007261) (lf 738667307924226060) (lf 2007261) (lf 2007261)) (node (lf 1007727) (lf 909830483788464188) (lf 1007727) (lf 1007727)) (lf 8053260304))) (node (node (node (lf 1409392645) (lf 92369446420508) (lf 1409392645) (lf 1409392645)) (node (lf 96218744414351) (lf 1062972118746890278) (lf 96218744414351) (lf 96218744414351)) (node (lf 7852597349) (lf 8707709960891962720276) (lf 7852597349) (lf 7852597349)) (lf 3309863)) (node (node (lf 5301985295) (lf 12214517814) (lf 5301985295) (lf 5301985295)) (node (lf 12886417576) (lf 14965850180) (lf 12886417576) (lf 12886417576)) (node (lf 7449960527) (lf 9003001990056021557284) (lf 7449960527) (lf 7449960527)) (lf 3375457)) (node (node (lf 10537361555) (lf 138546787385422) (lf 10537361555) (lf 10537361555)) (node (lf 1459221259480481796) (lf 990883183660941320) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255332411) (lf 120952453627952) (lf 8255332411) (lf 8255332411)) (lf 1376291)) (node (node (lf 4362346521) (lf 105012756250636) (lf 4362346521) (lf 4362346521)) (node (lf 50033349713947) (lf 765688909446594572) (lf 50033349713947) (lf 50033349713947)) (node (lf 1958111) (lf 1062960569982206020) (lf 1958111) (lf 1958111)) (lf 704528))) (node (node (node (lf 4764917767) (lf 6863008536317934354460) (lf 4764917767) (lf 4764917767)) (node (lf 11216124835161333678096) (lf 14966784048) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7047274567) (lf 6567806592340562624548) (lf 7047274567) (lf 7047274567)) (lf 3424565)) (node (node (lf 5570207763) (lf 138551351017536) (lf 5570207763) (lf 5570207763)) (node (lf 9224227823600260169882) (lf 129757338239046) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8255348851) (lf 8707773021182350671910) (lf 8255348851) (lf 8255348851)) (lf 3506539)) (node (node (lf 33537050976269) (lf 14965833791) (lf 33537050976269) (lf 33537050976269)) (node (lf 14698504331) (lf 134148203610120) (lf 14698504331) (lf 14698504331)) (node (lf 68727732084829) (lf 846777896961278002) (lf 68727732084829) (lf 68727732084829)) (lf 1335408)) (node (node (lf 1315106069256880132) (lf 122605479002132) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1567320846489067610) (lf 846753700323491852) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3162371) (lf 119854284357648))) (node (node (node (lf 5033287691) (lf 1134992876326813724) (lf 5033287691) (lf 5033287691)) (node (lf 7852154917) (lf 1004406082942500914) (lf 7852154917) (lf 7852154917)) (node (lf 7315742763) (lf 6936777502612443775012) (lf 7315742763) (lf 7315742763)) (lf 3547567)) (node (node (lf 1677893651) (lf 16912449632) (lf 1677893651) (lf 1677893651)) (node (lf 138551351550138) (lf 134148204068959) (lf 138551351550138) (lf 138551351550138)) (node (lf 9224480056519836713138) (lf 8117414162626811232298) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3375481)) (node (node (lf 121508719730837) (lf 122606955347976) (lf 121508719730837) (lf 121508719730837)) (node (lf 12322920488879339913230) (lf 129749620391944) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139105067180221) (lf 9003074055346641010738) (lf 139105067180221) (lf 139105067180221)) (lf 102262634995770)) (node (node (lf 100617059360903) (lf 122606552743972) (lf 100617059360903) (lf 100617059360903)) (node (lf 778327) (lf 828752501322055700) (lf 778327) (lf 778327)) (lf 3244301) (lf 138549740404760)))) (node (node (node (node (lf 1204359) (lf 6443089944) (lf 1204359) (lf 1204359)) (node (lf 129204361715851) (lf 1099000915631702052) (lf 129204361715851) (lf 129204361715851)) (node (lf 1990885) (lf 6936777493816350752788) (lf 1990885) (lf 1990885)) (lf 3440927)) (node (node (lf 1206980094371930122) (lf 138549740404848) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 100617327796375) (lf 129757338861676) (lf 100617327796375) (lf 100617327796375)) (node (lf 13429788193594314408036) (lf 990882084149559332) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3227987)) (node (node (lf 10330320810210796666888) (lf 102262635085882) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1153027620231151800) (lf 1062930883167813640) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66528440393833) (lf 120958627840048) (lf 66528440393833) (lf 66528440393833)) (lf 1597456)) (node (node (lf 1826971) (lf 1004384090159480844) (lf 1826971) (lf 1826971)) (node (lf 134155184259220) (lf 7748371178268217606156) (lf 134155184259220) (lf 134155184259220)) (node (lf 2105595) (lf 1098981670956597308) (lf 2105595) (lf 2105595)) (lf 837755296490422288))) (node (node (node (lf 4630683653) (lf 100066027552796) (lf 4630683653) (lf 4630683653)) (node (lf 855780147877691534) (lf 1004406082405629994) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7315693637) (lf 1062930883168206868) (lf 7315693637) (lf 7315693637)) (lf 3244331)) (node (node (lf 9346855575561) (lf 12214796342) (lf 9346855575561) (lf 9346855575561)) (node (lf 67623924949019) (lf 120959097602116) (lf 67623924949019) (lf 67623924949019)) (node (lf 131407344877742) (lf 846767993437683750) (lf 131407344877742) (lf 131407344877742)) (lf 3490145)) (node (node (lf 12550627475) (lf 119854821277786) (lf 12550627475) (lf 12550627475)) (node (lf 47834057990151) (lf 846770192460890120) (lf 47834057990151) (lf 47834057990151)) (node (lf 114248065300118170422165562) (lf 120952453644336) (lf 114248065300118170422165562) (lf 114248065300118170422165562)) (lf 13087653934)) (node (node (lf 6510092321) (lf 1004418175020449804) (lf 6510092321) (lf 6510092321)) (node (lf 104576584825608357357895706) (lf 846753699786522636) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067577) (lf 134148204068932) (lf 8658067577) (lf 8658067577)) (lf 983056))) (node (node (node (lf 91269532598407) (lf 837755300651417628) (lf 91269532598407) (lf 91269532598407)) (node (lf 63225878470707) (lf 14965850160) (lf 63225878470707) (lf 63225878470707)) (node (lf 16577781927) (lf 8707628904894762926116) (lf 16577781927) (lf 16577781927)) (lf 3506487)) (node (node (lf 5570453523) (lf 16912449614) (lf 5570453523) (lf 5570453523)) (node (lf 4094124061) (lf 122609103339594) (lf 4094124061) (lf 4094124061)) (node (lf 8255332435) (lf 1098969576328986662) (lf 8255332435) (lf 8255332435)) (lf 3309933)) (node (node (lf 85835946946058649289785356) (lf 122609640030271) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1663117) (lf 1062947375842476040) (lf 1663117) (lf 1663117)) (node (lf 70926889492573) (lf 8117414167024857743410) (lf 70926889492573) (lf 70926889492573)) (lf 1335416)) (node (node (lf 1026913085091496068) (lf 122605479165972) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1810651) (lf 8707709956493916209164) (lf 1810651) (lf 1810651)) (lf 3227907) (lf 138546787516432))) (node (node (node (lf 9597722763) (lf 12886278208) (lf 9597722763) (lf 9597722763)) (node (lf 7852236821) (lf 1004418177570586674) (lf 7852236821) (lf 7852236821)) (node (lf 8255266859) (lf 8117369123332002562084) (lf 8255266859) (lf 8255266859)) (lf 3260741)) (node (node (lf 1946329093) (lf 819750795464851502) (lf 1946329093) (lf 1946329093)) (node (lf 532543) (lf 666609712007053320) (lf 532543) (lf 532543)) (node (lf 8389599349) (lf 1062942977796112426) (lf 8389599349) (lf 8389599349)) (lf 3506553)) (node (node (lf 8117414157133615939732) (lf 12819300360) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12470512453668972421186) (lf 120953259130888) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 139104664527069) (lf 1098981675520393276) (lf 139104664527069) (lf 139104664527069)) (lf 13087146070)) (node (node (lf 8486285992611741450374) (lf 860290893927120932) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12987084341976450695200) (lf 738671709728833556) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3457297) (lf 12885426200))))) (node (node (node (node (node (lf 286725) (lf 917528) (lf 286725) (lf 286725)) (node (lf 11342758052) (lf 122606552924196) (lf 11342758052) (lf 11342758052)) (node (lf 942181) (lf 765693303735009300) (lf 942181) (lf 942181)) (lf 3375385)) (node (node (lf 13624270987) (lf 1376368) (lf 13624270987) (lf 13624270987)) (node (lf 1387172460931350548) (lf 122608164470844) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 15906726091) (lf 101166076166180) (lf 15906726091) (lf 15906726091)) (lf 3342663)) (node (node (lf 1237015) (lf 95665565319214) (lf 1237015) (lf 1237015)) (node (lf 1564859) (lf 990868890009567240) (lf 1564859) (lf 1564859)) (node (lf 16980549861) (lf 97861098684464) (lf 16980549861) (lf 16980549861)) (lf 3375485)) (node (node (lf 221199) (lf 12818366472) (lf 221199) (lf 221199)) (node (lf 14698569875) (lf 1099008059235991560) (lf 14698569875) (lf 14698569875)) (node (lf 9445872513900345131196) (lf 1062960575082758218) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 138551552344176))) (node (node (node (lf 1597587) (lf 1135026961187029016) (lf 1597587) (lf 1597587)) (node (lf 8633913991695749628042) (lf 1004406082137194534) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1892547) (lf 846777894948012052) (lf 1892547) (lf 1892547)) (lf 3195173)) (node (node (lf 85771370446980) (lf 11677646894) (lf 85771370446980) (lf 85771370446980)) (node (lf 9076653869361651826838) (lf 1004413780195098684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1639378441600868452) (lf 1098968476817080356) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3473751)) (node (node (lf 1946378259) (lf 105560633163840) (lf 1946378259) (lf 1946378259)) (node (lf 581699) (lf 90164517175304) (lf 581699) (lf 581699)) (node (lf 1693419988264583272) (lf 945859281344233520) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 138551552344088)) (node (node (lf 8191210140627507527822) (lf 860280996711710732) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12618104422856248573974) (lf 747674507178983436) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056439) (lf 9002956967253887303740) (lf 2056439) (lf 2056439)) (lf 1376272))) (node (node (node (lf 90169886736517) (lf 10469900316) (lf 90169886736517) (lf 90169886736517)) (node (lf 35737416622097) (lf 122606955855914) (lf 35737416622097) (lf 35737416622097)) (node (lf 16443613413) (lf 1062930883168501780) (lf 16443613413) (lf 16443613413)) (lf 3522863)) (node (node (lf 26940249612297) (lf 12483231802) (lf 26940249612297) (lf 26940249612297)) (node (lf 138001394393267) (lf 129757338239044) (lf 138001394393267) (lf 138001394393267)) (node (lf 62129722695729) (lf 1062950678270148646) (lf 62129722695729) (lf 62129722695729)) (lf 3309923)) (node (node (lf 8043618171440365453450) (lf 138546787582064) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 50033081278475) (lf 97859890708488) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846315739) (lf 1098993765584617520) (lf 16846315739) (lf 16846315739)) (lf 1597526)) (node (node (lf 352291) (lf 1062972117002059788) (lf 352291) (lf 352291)) (node (lf 9224371956933029609626) (lf 1098955282677366796) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8658034785) (lf 102261024309264))) (node (node (node (lf 1188963496839159812) (lf 1134992876326469660) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1089971177395601554) (lf 14966128688) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1621357445551800420) (lf 90164651491364) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3506491)) (node (node (lf 12013723795) (lf 16912449622) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311901) (lf 1062972121699680338) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443662547) (lf 93463052156970) (lf 16443662547) (lf 16443662547)) (lf 3482023)) (node (node (lf 103914386186389) (lf 122604941836296) (lf 103914386186389) (lf 103914386186389)) (node (lf 1810573) (lf 909830483788398600) (lf 1810573) (lf 1810573)) (node (lf 114852675792889672658419804) (lf 1098976173398458418) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 16913031292)) (node (node (lf 10847144907794593103878) (lf 122605479460884) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 2072797) (lf 990868890815528972) (lf 2072797) (lf 2072797)) (lf 3350935) (lf 864776894657298456)))) (node (node (node (node (lf 286739) (lf 95663283355672) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 90166933315620) (lf 1400875) (lf 1400875)) (node (lf 843811) (lf 81368424251412) (lf 843811) (lf 843811)) (lf 3490073)) (node (node (lf 7453250302387237781643) (lf 119858042454102) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11437512784544503578646) (lf 14966784070) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16846250187) (lf 846766894463025188) (lf 16846250187) (lf 16846250187)) (lf 3293515)) (node (node (lf 3691175943) (lf 95665565597742) (lf 3691175943) (lf 3691175943)) (node (lf 11806208975238779502624) (lf 81367081844744) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 8121147479) (lf 1062947375842476080) (lf 8121147479) (lf 8121147479)) (lf 3383707)) (node (node (lf 1319063) (lf 122609640030216) (lf 1319063) (lf 1319063)) (node (lf 1728661) (lf 8117234002149041668108) (lf 1728661) (lf 1728661)) (node (lf 9445872510601273245884) (lf 134152767570024) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 105557411430416))) (node (node (node (lf 1409359877) (lf 138546787581976) (lf 1409359877) (lf 1409359877)) (node (lf 61026049810471) (lf 1004418176765280294) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929278100447367282850) (lf 1098979474081218580) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162407)) (node (node (lf 5301739535) (lf 138550143057966) (lf 5301739535) (lf 5301739535)) (node (lf 12886417590) (lf 1062972120223285308) (lf 12886417590) (lf 12886417590)) (node (lf 1957999) (lf 945846088681275428) (lf 1957999) (lf 1957999)) (lf 3244381)) (node (node (lf 3959644171) (lf 138546787303502) (lf 3959644171) (lf 3959644171)) (node (lf 1728707) (lf 1098968476816801800) (lf 1728707) (lf 1728707)) (node (lf 8389615723) (lf 1098981670956531760) (lf 8389615723) (lf 8389615723)) (lf 878301993364799516)) (node (node (lf 4362346525) (lf 105015709630476) (lf 4362346525) (lf 4362346525)) (node (lf 51133398278171) (lf 8707610877302113878028) (lf 51133398278171) (lf 51133398278171)) (node (lf 2023663) (lf 1062952873401057340) (lf 2023663) (lf 2023663)) (lf 12482723856))) (node (node (node (lf 2617319431) (lf 783712102304301084) (lf 2617319431) (lf 2617319431)) (node (lf 1369129474381430800) (lf 122607492284464) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1892455) (lf 6936723459416915230756) (lf 1892455) (lf 1892455)) (lf 3326257)) (node (node (lf 1204243) (lf 12885688384) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029098) (lf 122609640030278) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13577380161132323242032) (lf 9002857875967457067046) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3228009)) (node (node (lf 18143888187405) (lf 122606687084582) (lf 18143888187405) (lf 18143888187405)) (node (lf 12175328513094792527882) (lf 120952453464072) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846119099) (lf 129749620686896) (lf 16846119099) (lf 16846119099)) (lf 786499)) (node (node (lf 1400995) (lf 1004392886789505044) (lf 1400995) (lf 1400995)) (node (lf 53332555816989) (lf 8707664920497642422284) (lf 53332555816989) (lf 53332555816989)) (lf 8657838145) (lf 7516897296))) (node (node (node (lf 2885787659) (lf 85769960816668) (lf 2885787659) (lf 2885787659)) (node (lf 4094058517) (lf 134153237332016) (lf 4094058517) (lf 4094058517)) (node (lf 7449976939) (lf 1062939679261065252) (lf 7449976939) (lf 7449976939)) (lf 3473729)) (node (node (lf 14161436819) (lf 138553095848026) (lf 14161436819) (lf 14161436819)) (node (lf 139100906021021) (lf 1099000919389798492) (lf 139100906021021) (lf 139100906021021)) (node (lf 16846315731) (lf 1062950678538584106) (lf 16846315731) (lf 16846315731)) (lf 3277173)) (node (node (lf 103914654638221) (lf 90166329114632) (lf 103914654638221) (lf 103914654638221)) (node (lf 61028197556295) (lf 1098981670956531720) (lf 61028197556295) (lf 61028197556295)) (node (lf 114852675792886373586534460) (lf 9003001997752602951730) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 1135014320695902262)) (node (node (lf 127005338443943) (lf 1004396186398179364) (lf 127005338443943) (lf 127005338443943)) (node (lf 1826911) (lf 9003074034455920082956) (lf 1826911) (lf 1826911)) (lf 3326217) (lf 1134992876326060056)))) (node (node (node (node (lf 1204357) (lf 1135009369000722456) (lf 1204357) (lf 1204357)) (node (lf 90068884532267569981440010) (lf 1062954526426628132) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 106994141370981130044981282) (lf 1062930883168043028) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440925)) (node (node (lf 9887580933094851559428) (lf 11275206752) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 135802102669491) (lf 12819300456) (lf 135802102669491) (lf 135802102669491)) (node (lf 1941613) (lf 846766896878944292) (lf 1941613) (lf 1941613)) (lf 3490127)) (node (node (lf 100065692762246) (lf 100063611895862) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115557171361) (lf 81368424022024) (lf 106115557171361) (lf 106115557171361)) (node (lf 16577880247) (lf 12348604464) (lf 16577880247) (lf 16577880247)) (lf 3539327)) (node (node (lf 1269911) (lf 129755190755336) (lf 1269911) (lf 1269911)) (node (lf 1810581) (lf 6567779557548658819084) (lf 1810581) (lf 1810581)) (node (lf 1007711) (lf 990895278289092668) (lf 1007711) (lf 1007711)) (lf 138546786795536))) (node (node (node (lf 2483134469) (lf 92369446502428) (lf 2483134469) (lf 2483134469)) (node (lf 131403384971431) (lf 1099000915765919782) (lf 131403384971431) (lf 131403384971431)) (node (lf 7047258181) (lf 9002857866071852417044) (lf 7047258181) (lf 7047258181)) (lf 3326247)) (node (node (lf 11745222795) (lf 119858981978166) (lf 11745222795) (lf 11745222795)) (node (lf 1531963) (lf 111063492804676) (lf 1531963) (lf 1531963)) (node (lf 7449731119) (lf 1062939679261524004) (lf 7449731119) (lf 7449731119)) (lf 3408225)) (node (node (lf 10537361547) (lf 138546787516494) (lf 10537361547) (lf 10537361547)) (node (lf 1459221259480481796) (lf 91266444738568) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255266907) (lf 6979878960) (lf 8255266907) (lf 8255266907)) (lf 1376419)) (node (node (lf 6509830169) (lf 122604942295052) (lf 6509830169) (lf 6509830169)) (node (lf 67626072694811) (lf 8707628891700623392780) (lf 67626072694811) (lf 67626072694811)) (node (lf 1958079) (lf 1062970465587003460) (lf 1958079) (lf 1958079)) (lf 14630469648))) (node (node (node (lf 4765048839) (lf 9297978754052024352796) (lf 4765048839) (lf 4765048839)) (node (lf 1466419) (lf 105015977410608) (lf 1466419) (lf 1466419)) (node (lf 7047274535) (lf 6936741473815424745508) (lf 7047274535) (lf 7047274535)) (lf 3359031)) (node (node (lf 5570224147) (lf 786510) (lf 5570224147) (lf 5570224147)) (node (lf 1548349) (lf 134155384815686) (lf 1548349) (lf 1548349)) (node (lf 7852679251) (lf 8707854085975643488294) (lf 7852679251) (lf 7852679251)) (lf 3178861)) (node (node (lf 51129237020685) (lf 12818571332) (lf 51129237020685) (lf 51129237020685)) (node (lf 1053962173196812426) (lf 97861098684424) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727732019293) (lf 1062950679075455026) (lf 68727732019293) (lf 68727732019293)) (lf 917571)) (node (node (lf 125905424130181) (lf 1004400583371014164) (lf 125905424130181) (lf 125905424130181)) (node (lf 1567305453124927516) (lf 7453331359479384997900) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 3187075) (lf 7516979216))) (node (node (node (lf 2885902347) (lf 11678318638) (lf 2885902347) (lf 2885902347)) (node (lf 7852154901) (lf 105015306387506) (lf 7852154901) (lf 7852154901)) (node (lf 7449960523) (lf 801730898189238308) (lf 7449960523) (lf 7449960523)) (lf 3178821)) (node (node (lf 1946329107) (lf 983152) (lf 1946329107) (lf 1946329107)) (node (lf 138551150198940) (lf 134155384815720) (lf 138551150198940) (lf 138551150198940)) (node (lf 2007157) (lf 9002857878166480322602) (lf 2007157) (lf 2007157)) (lf 3408249)) (node (node (lf 121508719730829) (lf 12818186248) (lf 121508719730829) (lf 121508719730829)) (node (lf 1728595) (lf 134148203773960) (lf 1728595) (lf 1728595)) (node (lf 141304224719085) (lf 103366441599036) (lf 141304224719085) (lf 141304224719085)) (lf 1135014320964337722)) (node (node (lf 127005875364007) (lf 1004400584444756004) (lf 127005875364007) (lf 127005875364007)) (node (lf 778319) (lf 6936714443421567451156) (lf 778319) (lf 778319)) (lf 3293453) (lf 11677319192)))) (node (node (node (node (lf 1335431) (lf 138546787237912) (lf 1335431) (lf 1335431)) (node (lf 837765199679471754) (lf 1004396186532397094) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1876163) (lf 801722102096216084) (lf 1876163) (lf 1876163)) (lf 3473695)) (node (node (lf 1206980094170578948) (lf 138549740404856) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 135801968418983) (lf 134155385372788) (lf 135801968418983) (lf 135801968418983)) (node (lf 13429788193594314408036) (lf 90166933356580) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277139)) (node (node (lf 1261025489527685140) (lf 981886981401952314) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9445602264933595545760) (lf 1098959680723648520) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 70926621122665) (lf 12348882992) (lf 70926621122665) (lf 70926621122665)) (lf 85764256006168)) (node (node (lf 1237135) (lf 860277698176778252) (lf 1237135) (lf 1237135)) (node (lf 65426781003847) (lf 8117306059743079727116) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105591) (lf 8117477222917199183932) (lf 2105591) (lf 2105591)) (lf 981870486713761808))) (node (node (node (lf 4630814725) (lf 102265050841116) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664260774) (lf 105014769516586) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7315693605) (lf 1098959680724041748) (lf 7315693605) (lf 7315693605)) (lf 3326251)) (node (node (lf 26939175854093) (lf 138550679928886) (lf 26939175854093) (lf 26939175854093)) (node (lf 94905178124558541550665754) (lf 122610311200836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 62129856946281) (lf 990883183661023270) (lf 62129856946281) (lf 62129856946281)) (lf 3514795)) (node (node (lf 14698111123) (lf 1135026961187274842) (lf 14698111123) (lf 14698111123)) (node (lf 12027736546106338197510) (lf 93463052107784) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16980599027) (lf 134148203790384) (lf 16980599027) (lf 16980599027)) (lf 13087719478)) (node (node (lf 12953329821) (lf 1004423672578670604) (lf 12953329821) (lf 12953329821)) (node (lf 120410684874907) (lf 76970377740300) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658067569) (lf 1099008059235991620) (lf 8658067569) (lf 8658067569)) (lf 16912449552))) (node (node (node (lf 13745036271623) (lf 864776896805077020) (lf 13745036271623) (lf 13745036271623)) (node (lf 102816619585683) (lf 122609103093808) (lf 102816619585683) (lf 102816619585683)) (node (lf 135255904018598) (lf 801730896981262372) (lf 135255904018598) (lf 135255904018598)) (lf 3522871)) (node (node (lf 10134659219) (lf 14630469718) (lf 10134659219) (lf 10134659219)) (node (lf 8389107771) (lf 1062972121162809418) (lf 8389107771) (lf 8389107771)) (node (lf 8255332403) (lf 9003074048749571244070) (lf 8255332403) (lf 8255332403)) (lf 3342701)) (node (node (lf 85837127663781805736280084) (lf 122610311200831) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15906611403) (lf 1098976173398310920) (lf 15906611403) (lf 15906611403)) (node (lf 68727329366109) (lf 9002857882564526833714) (lf 68727329366109) (lf 68727329366109)) (lf 983107)) (node (node (lf 1026913085091496068) (lf 122605479182356) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 16980353243) (lf 9002857861673805905932) (lf 16980353243) (lf 16980353243)) (lf 3285391) (lf 138546787581968))) (node (node (node (lf 10403029131) (lf 1376334) (lf 10403029131) (lf 10403029131)) (node (lf 7852040213) (lf 1004423675128807474) (lf 7852040213) (lf 7852040213)) (node (lf 7181262891) (lf 801730900605157412) (lf 7181262891) (lf 7181262891)) (lf 3293509)) (node (node (lf 10182728842672787832836) (lf 819750796135940142) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 516155) (lf 765688905285599240) (lf 516155) (lf 516155)) (node (lf 8121131109) (lf 1062942977796407338) (lf 8121131109) (lf 8121131109)) (lf 3539321)) (node (node (lf 8117414157133615939724) (lf 14966784008) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12470404365078690807826) (lf 1062970465587003400) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 139104664527037) (lf 12348883012) (lf 139104664527037) (lf 139104664527037)) (lf 119859854442586)) (node (node (lf 8486322021408760414342) (lf 1004406082002976804) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12987084341976450695200) (lf 8707601874500905631764) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3490065) (lf 639000))))))
set_option maxRecDepth 524288 in
private def p23455 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c3c35146918e1e1a42330c70f0cc1195e38786568d931b8437746b18dc21ac229ec6f30a7904ce37981328d5f1bcc357468b8de61a2a326c6f30c9917d637985f48c971c0c32546218e0218822eac7010ba91a6e380869a8b371c4c2cd46c78e2e166a362c7150b351b0e388859a8c471c342cd453d8e0a14f2240c6d50901105e36284168c431b0c20b461f8d92105a30ec6c7082d062e310818a8c37187c0c546158c46062a308c61d0315179630d818a8267184409940118bca00422f0c5e1002117762ee80108bb3176400845d58baa00421ffc1b107e20ffc35b870b0c2a04ac0af87090a6615ac35a870f0cc209dc15fc2ff057d0b0617f82c087770fcc1dd43a387ea0e8a1d2c3f507490e9e1fa83a686eb0fdc1ba434d86520d321a8c32906a10d2e194834a87070cac1c143fd87e20ff2749c1bd1d253a3e1838e8e9bfb0fe46fe4e81860a3a02745c1cf1d153a161838e849cc3072c7304e4f8376393a71ac5cf1c69399623f8e649c8f13cc7234e0d864a3832705c1d11c1538c617f8e309c5f0c9c7174e3987f238e26f0c3e51bc137de0228df6847f0c2c11f4245861609120ecc1cb03b1076e0e581da843f073c10f4223839e088a110c1cf04410f061fc83c086af0cb41ab4ddb83a2376a151c30905450a9e18482a685530c2415442d5860e0b52167c307059d0b3618382cc83ff07340ff4201839a0802112c1cf0449098e0e8826284cf07441334389865e0e22150c30905410a9618482a49bbf0c1c6ef426b83a209aa132c1d104c909a60e88268844f073c113431d860a0c7218fc305063d0c6e182831a87930fe41e443c587f20f121e1c3f907850f1e1fc83c69cef073c73b4e53837e394a0c1c1d10305182e35c82418df6182a0fcc1f903fe116c1204ea198e2157c6354e9f807a0ce274ec4250a111aa632e865b8d7e1aa20fdc6fb0cb5077e0fc81fb002610640ef4e9b8cfe1bc274cc1bf06413a5e2dc823b034d3a5605c80b700510086213802103f93a4e1f885cf07f92f066098d2902aa2f02748c7a7049a221a747c545059d10061f88400960f1ae437cc6fb0df12bf67478b0702b2056c57e4b07963205545834e8f962a2c0c0ab8b689d1b167c2d385849d170cb4249842e85a30c1c1684e8988ea01bc20b82130d9218fe334863e9d0f117422d85b89d0b15141684e8388ea071c7114e818ba20c7a73fc6d10bdb1acc2f64e7d815a08ca169c30705a539ee183854505a539e609c817e9cef124c04682249ceb16f427e856a84870c2c1214e73860a06fc18d41e18396112c0f04e71886e11a2737c4bb097210ba10ac1c700de085219bc437066d39b66fa85f09cd701140824e698b7e15aa19ac0390669399e18384e509d20b3a732c1c700f6085272fc1cb1cbd175e21e8475064a071c03780390bad19fe359867e9cc7112c2844e618086076272fc04303c13976223857f0a11396e34086058cd2181272cc41b083a15420fbc5ad0b52169c0fb82a9033e091272bc5d10b1539562598303049602b41184e5385e217441904e518b860c42727c3f10b960ffa726c325066b10f419a4e4b80f6084a724c1cb008a077a723c0ef07110a3e180828e9c8b17ac33c4e3585fa38d2721c0330669390633586418e1e190271fc70b0c2914fe2a0853f085d07760e581dc83fb07340fe4323860a0c8a71ec187019538ee09683bc9c73151c1c283c49c6f19c435ec6bf0d7938d60de83149c6701046fc80289c6314ec09882be830713cc0778266830306040c681829c47105c71184a49c5f116402b83408bd71c0c2f54e2d8db618a2715c55f0949178e198867f0bc638a631581d486630c941984e2783a61132712c4171c471b5c38086c29c43131c2504e1f88e6128219cc3250671387623a84a09c37131c2334e19814e05940b581a69c2f18bc36b4e15866a1294709c67b0db71bcc36d463982d2069a2ebc2150c72175c33b83389c23108420e82c304d11a2634487010ced383e34487010c493836220803d0671382e278854f04d138260d8818b07fa186c38786b48c071b843014e078d121c042f84e058c1e1afc37e4e038322063c12185af054d380618081090a220a442948dff8cae1c3c37a4dfd8a860f12253c081014d128e2538405094537ee23984a4999b35ec1018ccc9bf3038406f81a69bef072c10181d88b1f0c2c120458d8b1a16742c74dd983a2376231bc44b1b79179e2f386368d0b1acc3424def9bde18e2341c7010d11001e2eb86828003001c000845703cd37d6380863899f3001c001847504251a7e23a847319f1177e2ef869e8d9b11a42edc5db0d9937ce234840b0a0537c634586f30d3937be38086d68c631c0c3184ded889236ea11ec30b04791a3e2f1868e9bd718c4381863a8c5f1c04317463d8de618f26f4c1cb03c1379e2e085cb0939379635d85fd8dce17f26f1c115022600a2190c305064137862a1813b0789377e17581bf06413776330870f0e0d0c4e17e83129bb7038c1334dd981c613a41334dd7831e065c0bf4dd5832206640bf4dd385260aba0eac1c303a92f7e0e6842504c208025e4cbc9173209d45ef4dd18b4a167409c82d09b9f318c13a8d049b97372c6e7827104f631ca6e7cc8d04da35626e6cc6104f6348a6e5cc851aaa09d46be4dc980b2016c0d34333864a0cca6e3c1bd0621) (q (ReplayFast.packedGroup 6 0xa640a185a90485140646382ff03760fc41558809117a38f412c81091a0e236c05784b10cce032c28085fa8ccf0bfc01c83330d0217e43af809f0cce04bc0c5469987d204ec766875d0ec20c141258889115a0aac71e869902020e1c1e183c501e239dc2d4819f0b1d1a661fc8e95034e1a642d484b9028600a4112805b04791a6612181ed022d13ee09488f306460c6c17583cd07d21d843ae88ed02761c3c7668ecf0d3222b4323824b1dfe2222094c8f307d206ec72786b9048207ec09488090eb6222415588bd021213ec08f88c701e604e40be475b9c9e1ae40fd82eb118e13ec3ad88bc89f7042412c84fb051d1d6e15588888253393c35a86910cc206ec1f883e906360c8c175859f0b42231c299870f11da04c471882591a3a22f412581291d6622b2387c75d0ec216741f4813b078e3b3476788db068622b40578ee8819b062406643558a2a0a3a07bc0f711e5050e1aa8143078d1c1600e81048c3f3a8c0ae456d82163b14349452f8c2a1a62289c2ab0646167c2d0810e87ff09043084187849622b20b1c041014d05861e983fe82530bfc33085e5057e041c12b82a481ef21243de88f70eb603dc46940fd83d608fc11e85af01f903de1e98187049606c438a86b71c7e04a435c824101ee22244568163055620240b088bc82c70c8c2cf85a1021e22f42ce81b10e2a1ad43488163060206c438a86b50b820fc4280c62309f7145447241878b2a13042b641638a6223b40a283dd078e3b2c46d40f783621c5435b8e3f0d7209042e083d307fe223407b82ab102a24440b0c0f90212058c062811c81ef17041e983ff111a06c438a86b71c7e04a407b83228253061c05f816081ef17041e983ff0496240c2cf85a1021e24443b9877503621c5435b86d509f61aec37085fd1c7e1ad434880f70b2a14bc29881290ade1334280891d06e60a2c03c809302c10a2e1ba837308aa3b741a841298a62247c2ca8497025203140b180f9102904a61ee80c901223ab448e40f787a606c438a86b70daa13ec35d85fd1c7e1ae40fd86b50b820ffc2b68e690e1e130424c80f6821f07ac12180fd833e0a9a07bc7730eea06c407b869107e20c043118513082e187c345810f018a058c0b080fd04ee06140948011009e0a2a087c3010ee61dd40d880c901260254008810f0e0a04b448e835106e51d6e3ad88489c7b099413180eb1c711d7e04f812f00de0b023adc5c103620f4c38a86b50d6e1aec3488e3f0daa17f437080f70eb61ef43af88f71c7a024c04a84fb11b602bc258837306ea033426784d108e61154028849b1be513ee27d852d1cd13c2619c8f0781363c162fc8680824f1a0419c40f781ee049a781c4691e03176c33c4eff89663bf677786f29df7112c0ed4ec38446087c2498ec29df311246f44ef7815e032a763cec706713bd60c883209de71a8c35a84009de304d409b80289ddf078c105429d853a099a30dc5fd0c3539ee09c8e7a8c1704d4080817c8247100430581229ddb167c2d3858a9dd717e436f4ee9896e0dca276c4ed0b713b9e0df8e789dcb01140f04ee3808a37a2770c6711dbf1af42004edd8d1e1872300c0ad0966180276dc5c107f93b662d482d29daf12241104ed58cd21b12769c6c30d4a0e9a759c0a9030e3aca74bce97099d3b46200860b02413b3e2ce85a1078e0f1473b83871d2a163a766c0a5020605ea2b6c5cb0ada393a765c34306e53b2611e824309720892763c62d0d013aa62a783c8824f049c0af4ea7849a3aa22ffc4b11d4d0c4e18985ff01953b16120811e9d8705141e34ec184460b5271ece3d02c13afe22481da9d7b04ec1e34ebb89620dca75cc12d07a214c41de4eb79c5a1292756cead06e53ad60a2854f078d3ace160820f0b1d17fe2ff86709d63173c1894eaf81223ab61a1836c9d5712ac28385849d53173c1898e3707f93a9e05783728dd719cc3754ea58baa19da751ce3f0c113a5e73e84009d13183c3384e7d8d7a1ba2728c5df0cf9392e1fe856d8ada390e36a86b69c7719fc30e463f8c7e187a715cd2119c634542eb8bba9c33188c35a4e15815a0332704c5e50d69380e0df83229be7178430e4dc783161b12300c0cb099e1804375471798ca110463847158b820f4c1fe47138dc2133a388c0ef09e609a2387c56b087615b2386c30b1d2d1c2e0208e188e13071c744470587e23822381c3251c291c0621a8df283f307340fc46fb887638aa19bc033066d1bce1818e7c8ddf0bf472846e7864a390a372c47f1c951afe1f98e3a8d67064c70146978872075218ac2fd062908c618182308423071c1084217838e085a109c1c704250d06193834085230c0414841e9838a07a20f2c1c503c9079e0e281e684670c0c119434f86520d3a146c30105190a2e180828a8ceb0bf46e3431185fa0c42187c2fd061d0e061958380867f0c9c19f437d86560df21bfc32b06fd0ef61f983bc86e70fdc1b946158cea1852339c6750ce5197e33a865e8c8f19d432346018cea18020c5c6bf0315186635f86188cd31afc34b45ff8d7e17fa307c6bf0c1d004633480108c9f19a4327462d8cd218b22fcc6690bf117be33485ee8bc31acc2f045f78d6617da370c6e70dc91a5637386948cab1bec32a46a58df61a9236ac70b0e11198e38586628ca71c2c32946238e1e188a2f2c70f0bc91ab638786ac8d47) (ReplayFast.packedGroup 6 0xc244c5843d1e76286c4e48f3915f125ce12b8973088a110c7ad49739e3e25ca4fcc3391c2612824f9c67f1c1926be0278a8c93270c1c1848f3a92e725cc560498b84ae3d6a4c3c68112fb18b434b497392e600fc7b2497384ae0c1c184875f1eb609fc4ed469f8d3e12824b4c4750df50ace5128f5d05650bee03883ab06a10ace17d82b312d210e44b985e314ed25ce17d82b3007e29da4b6ce2d0941255e04f83d11bf50bee4be8987056625a421c81c305f6262c0ea86250c56189c00385ed0cfe176c4b68957156626d44b9832708aa3dac7ba834100c611a40d9810b0baa02f406c80dd0c2a1aac785498b930e0acc4b4843903aa261c1598969087218ac33f8339130525f64c382b312d210e44c58a5903aa18a436d836912f9262e4c382b312d210e40ea82b312d210e47634987856600c401f898292fb0acc4b48439158a261c710496992d20acc0e98f7292d325a457882b303a627e4512496d856600c419c49698566264c018843f12d218ac33f8339158125a6159843f00620752159c2b313160acc4d7896d006600f44b48a251bee25f24b6cac106ba2adc559896d08e611544d782b300560d9c55e8a590866131c23386cf0db612742af81e1159126be1598f771401265e368867f066125b6159896d142e0da4159896d133e00e4500496d92da262e4c58033005a26d24c5c983007225924b6ca2512da00cc01e899712d21124724897c92db0da456242b3944a0acc4b68a891401261e23a84731ea517ce038809b0bd717cc2f5806292ef1154233497393060144559496d856625b450041df839a077a4b6ca25039a0c2c18481de856728944b68a970566264c4bb8987067219dc34086791bea17e42ed8467098e265c7a0835b06d225cc4c5896508fe01ec04d824b04250ace4b68a25152e1b9c33c85db0d0217bc4f98a2506120c1415989ae93e7289454b81cd06120c2c1b489f31e96077a4f9c309060a2a6c159c203056525b67b98a11140a27cc4b6845500a21b9c34086790bde176c03184671eae131c1b48a169ef7157c6fd4f7982e2058a7bbc03f006625b27bac06f00e23d4e51f8f53156d3d5e4f980c5133d2a3601983391c8a018a4d7ca8d14a626bc0288f6895372a6c54684551ead3d261838309061608847a4821e952f2a5c0e683090616080c0ef4a97952e0734184830b086e077c544c20315113dce7b98439086e28027b9cac1088a28427b8c1fb0c211a9e34a86a69edf042c7688f6d9c0a047a7b5c05100c93da606280629ec710a428449f9860e0c147ae89f9140229dc7b1826d15923c8c55049f99e3e17c679889f8812f03142ea85f1012d3d9e7828f349ecb3b1c34b4f6394023d8613a8a769ebf176c7944f5d860e0c24185842584ca098c212801d04013d6e183830915923cec53b4f5980de026a7abce1b14a5261e22a89869eab18b40ea4f53860e0c2c249808d044d3d4632d86c49e9f11d43104f4d88fe0d3a724c2031c913b7e76f865c9e9728441018a969e93108c00d82008d8f01c43634f4780f611fc1a84f4580e2027a7a1c65d0c1e047a363c62b0bee027a077c307061203bc279826a8c8f191c3634f2f860e0c2c7974f41860e0c2c76b4f3f82e20bca79ec4331c413cee27482649e73112472f4f379dd6027a79ac06f013d3cce15c821588ea0852798c309060a0aba797c081043d097612e86209e5b1154795c05106813ca622a8e709e4f138406e8380944b0c2418282af14493c961328263083a005c0ee4f238afe0bd2094c4b302513c8617f85330c450c4e2e681b9049a0c4a78fc03f0bc5073e0e781cd047d13b627884ec9e3b14142838e6e8ad70f3429885c103621c54174856a902b06ec057881508013c6e027803300ca39141994f198216171c78bc1b71e2b047c12086b908013c4e0a2854f07891d6e2e0875a9e2304ac29982be9def06ec77b42918a2a04441484f0f84863b242d08dde9e1b0b844624f0b8216143c1d2466583f619922b7ce430add166635c86bb0df21b8429485990999197e2008eff0cbe1b02719c081039e38ca291c5110a453c0e45d8eff821214441484843879a0f4c4214edd879a1fba280c5310a013b4628785249d9f042408588b49d97042476240e981da03a40d34ec58b8e3b0e0db8ed09d6706d4377c2e50ddd2f7e09c82d2853b2f7c14e424583d6091274dc44106723a6c281435582220d526fcc16d1bf13ac60408e7a9d473c0c19c4e7b8912088a73cc2ef1cf5392e0de8eb09c7304e47424e318836112400a835706d9186e05781ad0e2a185e6f280ca8c27186c06540c187e2042c7048400817f04ac17f81ad0182057405f80c50c22090408e40c18c2e184c12085e50182047248fc4470a11247602781e89223124411241298496133a07bc0f70252234a481c23d0432378a446c25f1d2920561b987758d2a1aea09ac135020205ea3b9c2591c611c3e088870e8ebf038c131475b87fa15ae721856a8e1f0fd417f851504b20a3c34cc65f0d8d04a609487bc8a03170472544fb848607b40fa82b0825323dc09484fb0a0223ca333ce95048514061e685008bf70cbc19683c28a030fa4182850105d604e46ef8e791ba205f4766859d0146074408082d30ec223b47618e390bf6376a280c5bf07d2052447688c70a661a6428088888bf73a541fc81a71bc6))) (q (ReplayFast.packedGroup 6 0x33e0598af71f26135c22083390cee1a6c02980d50702042c079837712661a042fc832512c20e7427e80f9019e2b741da83cb07de0f9c1f4887110ce1ccc0db85c707fa02c470440cf904a0d845238f351385014e55689e715ee3e4c26b893308820ce433e86b10cee1a6c0038325016625842d585a307de0fe427e839715d60eac1d78add104a291c7ca83db029206ac02983811272033c2c284a91dba0412029c1c70216143c1bd811f0c0e1a8c2f283a700e6014c2ea4f9581663c6405985c7036e0e0400580d7023e183c37e85290a1a0d045694aad93ce2bdc7c984d71266110419c867d0d921a042fc8503155a0fe41d583d10abe2b745798363090e0d5c4e18069013d3e4e57b83f91f2524ce57b83f912663e4e572832f1c8e2a041c7827713cd1846352861092672bdc22083390cee1a6c26b838301aa279c4998aad872e2baa499caf708820ce433b869b09ae0e0c06a89e701b60034059837d021619f434085f912c20fbc1fc8f930ac613f4556893d126606dc1e9811f10d6181c0b885e5138602bc04c4f938d621b2422083d51e32140a7c6c6f90c213e2e06a80fe9cb710a41c44e29887a1c0a417c6dd0cfe0cd2414c15b109517de2fb8e28904b0fe4411c08d09260d5a3f5c0e30e3f13a413446bf8cfa0cca059c71f07961fac2a9839707160e5405989e715862b9457b80d509ae383433b869b070614c44118add0d7e0d7c1b086ad15e6270c35a8559029e0ff441448238e3e02cc1c58ae5072a2bdc26b839713ce03545618e0d0cee1a6c1c1812d0fd614c4341880112c20fbc1b3836513862bcc0a7855915f22b4c40ec3a1073e0dc41b78dc69037006c05340b3872e0e2c1ca89e715862b9457b803d1c1a035472d40b1816202cc2ea47eb8e3e0f9c41583e90fde06c4415871f07962004417850f0b8e0ff435c86f90a511fa62258e5e8e3f2bac38f83f910060f34402471f8e3e202a390cf9707391c7e57585ab0b4606540ce8f8b13ce206c50a871f0b0a3ce44e1817b14ce26540ab80c50f151c7e40d8a151f16279c3908aeb100206540ce83f90afe112c5798e5f138605ec0ab80350fd61fa438f838d15ca2b0c1b680d506f210f47ca481b9f16279c390803b10360524177881d0afe2bcc139843f150213a413480cf01fe180c33e8f8c903b3e2c40e89e690373e2c4f3881b103b09fc57b481b9f16279c01d81c30e422bac400896107de0fe427b857f15e609cc21f8a811f2e2b9419580d515a60e8456183390cee1a0430280ff02a2052c40e88231036209419e85c70a56175437e80b1031520767c589e704e62a047cb8ae515d620747c94f9787f23dfa40ecaeb103a3e2c4f3827315021c842bf8af3087e00ec0e1880107f20cb47238ae501aa0de47cacad306560fe419e833b15860ce433b86210baa11b40348356903b1fa41e7881c9f270eac56e4f8b9f162bac3f18f93079e20127c9c3f910053e4615482ae9f1716ac2d18f8b142a3df47c7cee50b093e2e7c58a8104ea0e6457b4f8b8e420bbc0718269083a13a47718f8b14293e3619c8ac29f172bdc2218f1f15851c8639085ab0b460e642c44f8986420aba390c5ab0b4616242c58aad15d606540ce83f913ce05f40ac827904de1fac3908a151502391c57284a90756078456e8edd802a0d5a414c82b09fa20a2413cedd1f12208c1e988269f130f3c1e8882a9cb7396c07f4f879cf608ac5234e7d9cfa13427c2c36915e53e0607283889377270c21b85a3032a26ec4d98f81133a00f419c86770c5e09bc4d689b106420abc6e98289134a2af44b34f819f02270a7c1c0e31cd53dfe1978e4693773dfc21b83390cee1a0433c862f0d3617bc2ed8f81136226744dd89cb1f0609fc4d14f838892076c10189ab12ce269422b804f139b119c4e68062937739741ca84e709d226fc4de89ad01ba0eac1ad89ba9f033dfc21b83390d0218b47be81d513453dfe01f803d134626747bec4491dc53dde21b8f1e9eeb153c0a282d29ee711cc7b2c43d13f13d7658385249dbb1fac76e87ec9eb73c042334f5780ae079a331c663057d2c46588827504ee2c32588cb1104fe2c8a7a9c41107053d2e14982429e470b0c73b4ec78702002c1a04e498656036c036c06d0ba938b622b804f03cd2be60388af8960b1154028833e95f311cc1a74af1852607fa55ec45712392ace22a8468953718c42ec4a978526099a544c03700622c12129c1e704a6289632686329437394419c45f193fa17c24edc5f113fa276a50bc9b50a49276e2f880ef13b5284618383051e45276e53b827313b527ce2f2866a81bb03744f949fd888a3c7a4f9c4e10705273612581e6939311144e2c03f067127062e48525062a26d633986fe932f265c73849a98ce60c524d3c5c90629267e02785e692e711d4252496587560e0a2f3c3391c8a0192113c5e70d0103be4b98227133e03bc18383090ebe09942748965060e0c1417981770739262e4f986dd0949259650d89cd04fa27f2113c3070612098c132841d08520c2c011822709a626a44c589651cbe26d24b2ce5f064a0acc0e289a708ea25944e0833708ae38ea4d4c9c913522714183830904ca107472f49a9864a0acc7a08f39134e25944e089a9009e0cdc22b822b0cee281631781e6931725cc4c58441087628044e4c9b51e722b124c5c973060e) (q (ReplayFast.packedGroup 6 0x27944ee843500720ce433b868300e202440ca819d02f6003c1a8847b08ee104c1a680d7000e0ca41b88153021a0d04028896a821b10d401c83390cee0cf408685d482a70ddc1ce410d821a035c21a8039067219e42ed867d0d62252c1f783f913c60cbc72389d701b2054c2878e7082a70e9435586a50c2a1b0c0a983fb07ad003e06b843500720ce433e86c90cee001c194894b07de0fe41d583b113c60cbc72389d703921364007851d0a3e188423b83450d8a196c12a83a3074a015419f4255925a0f3c43140d788aa277a007c4d90a060f341e8886e80171834029809100220e3c0078325086e00e400580d715b22b8426b83390cee036c31081c30aaa282206dc4551599035e01c8011086e0c941c783ef00e209544ae8ae901ae0cdc33b86810cf2001c34185ef0bb60d441a783b1159e1154028836f01b60d0212ac03905f61a2419c40d7871e263a005c60d00a6003c008838f0812002c56c8ae900e211dc23d898f071e035c0628a6081b711a4032851d0a3e3d4478540d781ae00e421b83390d0217e42ef86790bb625741f78099029a39c4546851d0a3e01346e340d7886e012c2f5400b88221834029800f0072004421b83ef067219dc34080070d3617e41be895b131a09541c1800d0016035c06d8537096a177c29785eb817a2a32297c52f06e5177e01c81530186026212ac039086e0ce433b800704aa14de5828acc84ab14dc01c8437067219dc34d800708260c942ef837b0bd602c403782548bbf177c56645eb8ab62b3212ac091096a0db424b82548bbf10442048ec68ab70dec19e85d486fb1834029800f0072004421b83390cee1a6c208840900e20eac1be83830016177c4cd86790bb61a042f78039086e39c4233855b00ca17147b745df8822014c306800f0072004421b83390cee1a6c1d5838301b60df4086800b0d0601c41a686790bb610247388437067219f435886810bde147c2ef84fd07a9177e1f783f91e321e4405781bb0802019435a89490bc915567be836c801f0e3c0088ab915962aec21a84d70aaa1a2c00784730bd61c4a007c3ab06520bec346868f0bbe187400783828d17115455a45eb92aa004428e851f006e135c21a89850bd63d5435045eb88ee0fbc23d86c50cb61af41d5807107f20df41c1800b021a036c1d3855b08022074498455b82a6030c2f580988aab2b2c1c78abb09ae004421a807112aa0fbc3998a7901c61a2c50181c30aaa1024236847f1482156c36686ec8ab716d40d285030ac62a8c54582c304c63d2c11045558756135c21a832905f61a3434786c90bbe1874281837d0706114422984550aaa156c0868ed28d1701c421a83ab09ae0ca44aa83ef0d160df41c1800f021a219c17d868d0d1e1b2430e850308a2114c22a85550ab63b4a345c69d0d160d44433c4731efa2b1a399c3ab077a1a74345835108e609d4389cac71efa280a327c3f91f011836306838f15c51836029801115de193c55f8435067219e42ed87330a3e00440298aef086a120456d8abf067219e42ed846713221a042f78677000e02445688051160a0d041b783a1151a019406180c5023e0db430684970e251cce0088481086a11a2327c039157d120622a8ad0824f00e404f85f9024d101e24484ac84ab0dcc334848080a702440088195033a0e644f289e102f601c402989e913ba10dc01c83390cee1a042fc809f02b609544ec43bd8756037212ac57f0d361a0c17b825513c60eac17d80dd08fe275c16189d084ab139c72e405380e20044219847313ba00e419c86770d0219ec34185f90db6014a067c0e304d1014e1a8807112ad0046561801113fa2852008c053072a09545618011138600e41998011080e2bac4f38ac3138600e434085f9077a027c5238071019d101e1cc805284ab09545618011138600e40298149080e279c1c98e6b15ca038c5408333082b394406e44078022270c0298157082909560298415080e014c1fc83ab15ca0cbc723839309ce2a044f38389002e0952203cadd00a6101c20ac39515d5101e00889c3104a291c0378ac300720ccc34085f9077a279c2038af3087a11d404f83d10e05101e00889c3104a291c0378ac300720fe42438357013e0054011814902090ef600889c3158600e40ab8f3481673cd47828e4c8023014c1ca8aeb071a2b941ae8add07560d7456e8ad300a60e345728ac30732279c01e839515d60ccc33b869b01aa0e0c20a83250d020ef4327833d002213742038411016625841f780791f0a1afe33d86db0cfa1ac435f83d707aa06ac2ae881c8d7f06dc6f3881c8c9f014c1c68ae515860e644f3803d066619dc34d80d507061044341834b0c9d0ef61de864f86ba2b722acc6f90d850ef656180530732279c01e839515d60e3457280d507560dfc2ef86be84ab09cc0f08a14819f209456e407580ae116419f40539586014c019899480a72bdc22080b306721a0433e864f0d9224cc7c9837709ae014c07980d5019e140c13f80f9142a2a641ce80750b6a06942e185bf0ab22bcc79c84491d7e270c6f48203002a26545198a67048603147c3825480eb0ce433b869b07021a041e5853107d20ef403a8367138501d6059810b0bf225841f7807510dd0ef61da813115ba20941af8361148e2bcc2eb89c280eb06dc1fe86b90d6a090435685e502420ef403a80bd0131) (ReplayFast.packedGroup 6 0x36c51a815106ca28c206dc40d145e01cc51480db086e0ce433b815114620e5451b84d7069628b4193804b08e60d3c3108a1f0392288c1f383e904fa289c1bfc2c305ed0d2e0398327009620941af8a1f069e28d20a8c0731452036c21b83390cf61b6c34085f90c0a19dc34d8683081a28bc205894f07de103c2288a2d07560dfc1c1841109ba0d441a5807906d228d435f80ff02a22074262855d093911462068a2f1452036c21b83390cee1a0c34d86810bf20d74207c40b134a055c17d840f14590bee1d58f5305f5103e4128f35143d10361fc832f1c8e288c1c68277146d102e1fc80d501a628bc7bf8a22866f008c00b80a681b700f401f80dd13d901ce0398437156901ce55a832513120cdc33c85db00e6281c0258a2b151e080c06d43b184060ebe14982b081b73afc56a8e1b14b9035e01884391c3625f4369407380e62b3c195898900622ad44c3833680e701cc1c68ad680e70fe41978e4704ea29ea029c2ef0b1101360188696809711544c4845500e62b5c025800b01ba0df44dc8053008209d413d8a7b01c604140b88aa4809711540398ad70d1600cc4ac84530806102c1f78277067219dc340869b0c0a17bc53d8f97159e012c06a838101fe0e0c096804c809711540398ad704ee29ec7cb8acf0d1600cc20183390cee1a6c20580f50706046c22a868b00e62b5c07a804b12b204641f78453081600cc20183390cee1a6c13b8a7b1f2e2b3c1c083a70d56185435286790bb611441d783b5076e120406d86c306be147c1d884c508d5012e0198403067219dc206840f009617540558a8c80e71154345803312b2114c201840b081a103c1f7839901ae0e541c6833909022b3c33b80d50d360e041c183ab075e036c4128611023604641d386ab0c2a012c2ea80731485184622a838d159e0e54240840b0732035c06a868b0066100c19c86770d360e0c1d783810d0217bc302895908a60fbc07f804d80ce01940d6804d009618441d3460d8cf61b6c24e45eb8c5e17a22efc1710209155604082228a6f0e641be452f8526099225ac3f901060d5a1bec0dd139e00447bb89dc81bb0df41b380dc88f30e5c06e437d81ba002c1cb899c869f071c2198f4e81bb16ac2d180dd069e3e3c1a780dd00160df425a85370aaa01142d1819503c214bc19084788aab16d42d581a5033a05c472f8e611bee090c17c82f7083610741558e6b1bb6008c76044b5896a14de4df89c70abe3b944e544b5808a168c0ca81e10a6e168c0ca84b48a6f0c7c23c852f95f62bbc2b28ab0896b05c419182f888f312d42af8563138e11e455744b5937e2bb42b08aab08f305c417c43fb84ce0b521bec34f01ba002c1be438b823e3a24188437d80220df452a88f9098e2a721bec04503c237dc771843108361074327837d15da0e2c531437d86fa0fec538437d86fa06942da824307f626ac5358a5b14422984051832508ae135c1118e8314710fee1fc88ef07f60d5c041838b138d0fee1c58adf07562b9a1a7c9e501ba27a41a789eb0abe16ac2d1858513d200444ea838b898e23e21bec3f906e30df4425434f80161fa44ce434d937626da06ec00b01ba3ce44db40dd9e7226ea005c00b06b6002c4128011069a10cc06e80d713a2071c23a834f07160e544f189eb13ba0cac25a434f81ba0d34005882513a2004406b8433068627944ee803907f63a8a06ec34d06e2002c4128011069e27bc1ac8a0d140611dc50e803908ea01bc21987030672175c33b8681056e1a6c2fc87eb013e27dc1e880dd0726282a1a7c00b069a0e5c1a744139e0239c21a7c011104a104c1a78a41007210cc19c86790bb63ca452143a38abe140a1a7c1c7002210cc412838f08f214dc2978abb06560e8c36b834f14b514be008838f08f214dc219852f09a60e6457484e10bae2a1415b80ce8a6f004422a839915ad14be1928475038e11f223cc475038e10cc23c832508ee120457184b589ae11f671d833488f311d40e3843315761a2c23c8abe882700442198825071e0e642098a4115761a2c55f8acb038e11d423cc32b0abe135c7114413886620941a1803906721a0433d85f90db6104c5228a4b07f21bec236835700d2008c04f81491cd5104e01c847908260fee23a806f007210cc1f783f90e060fec19c855d0aae142c33b86810cf637d42fc86db042a084c79a8f5909420bfc1e883d3015a12fc4988ed51dd1104e2098aee88f300e41c7847715c6135c1fd4477864a20bc4b4441388ea10cc38183fb0aa6134c73143fb88ea071c2198325067219dc33d86210db61184250434d80220d3421b8ac6869b0d3401c8ac687af08ac129434d8022002c1b8834d13d228647728afb158e19e42ed8677071e2b9c1958825149201bc0e383b112c60fbc26b862108f211f423484670b8a14742cd86e11332003c26743b188aa2b521d1c4751bea188410a84e109ae0adc53c87eb15950df647a83cf11dd0dc601b801108720df4340833906e10df601b897d00210dc652d800b06b6002c412801104aa18a436d862b0cfe00dc21c8339069f2b1c52084751c410d3619c8ac6867f038c0824255806e1a5a007c437018a3c22005c00b072e003a0a9c05115a90436244822480a71154503400f801627844ee8039002210dc19c867b0db60d944f484731c422752005c01100a6002c4f089df13d6)))) (q (q (ReplayFast.packedGroup 6 0x92c0f282891bb609c45ae49bb88ae26ea4e1cbaf19aa285459c499d883a106c20c84bd045226744e18be516ea36dc6df80c50ac61efa4e1c45713861ccc1138e2c9387107421889e916162e1c138894b16ba19dc6ed862f051207924ceccdf19ae270c2b188f8930f094c2d485a106ce0d742c5899d098e23e42b08565130e327465484731e7a1b7433f87331651261e22582031b7233644c38b80933b16a42d083670b160d74129899d14333284656820713a3106c20c8b2d0e6619dc6fa84bd045208dc3728c5c933b1074225820312ba0d9c4e18a1913a2287c5c3827d04e22c744ce8b5c943336dc6df856304fa09c461e899d1ac927be46a89e1849a1efa4e8c04f00661ccc33b86810c5e17bc716824b00c5270e66f8cd70ac609f41388c05198a26763df8ddb049a0aac46a425393a226742638253173227345924253898e16a42d0844b0406161c47c825306b2270c5818b6516ce00e47b949c39386273606287ba93872f545eb80331ee5094e263841b083227344e18457009e12f411481e704a618d4062867f0e662f524e8c5a90b420d9c1ae858b133a131c47c89d1191e32442398f3d0dba19fc3998b2493a3106c22582031386273422b804f13c2274404082230452079c31a86330cfe1b6c3998f3d08e636524f0c457045611d40f38e171e7926762188d9b193233345b684570e66013c33b8679151a18bc2ed899d1c5a2db24bec41b083225f24e8ccf50abe33da4acc9e112b2274450c89ee944f11cc71449ef93c227ba511c93111152866510844b110e131c50c89e8944301140ec4a1f970e158c5bf4a19910e131c4f6841b08322f945d7873308ae013c33b862f097a08a40f349d193c2221c2638bdd13da2db24acc95913a12856038800e92b327844ac89ef910e131c5d18b2d13db03143d349598b521684225858712b127a65c3827d163925662d0888b05d2256441849e59d2221f24e8c9e10b5216844e8844b0b0e1c4c6fb888b13ca0fa41ee88851062279e44181b10a01279661a8bdd030236ac0ab883093c316a42d083670b1639843898cb312b2222c41889d587a622124e8c71319312736665855f199d270e5b7855f16d126f62d0895d91f2257417282e911a2377c42349878e66115c4c3495d91f223144ae82db1d3223424ddc03313731ccc4d2c04f0cee1a0433c862f0bde176c4e6499d8496119a4cac6e7130f3c044aa497d846e07f400d822292cb16a416782d1046e02241114963846e08824b0c5a90b4224c24aec8471e1a23e24adc41d08320a4c578801d04d525667488e9910f9003e01c800e89f710dc7514123836e048a060c1b7018102e605c84fa8c03092c300495789160d5a187c1b9061d0e8e21d83a292ab10cc70d4501879a140214ec05b0539058616f8160929f00dc0ea494d886e3a7a4a5c0390671252621e8dfa92670fa4766493187ce3aaa354c1bb1d4d045608a86a890cf00fc544486385c23c4238ac1b10e290cd619283348dcb071c37246758b9e19d223cc0f308f120be1fc8de081b7036c51947eb85ea1e4617c813905a91cce21b86e68e27131c443470380de1bee23a82128da7110419c428f8a220a3a366c08100fa163a35fc13b07891aae0cb818f02f51aa60f882a6861f091c1878e410de51a8e22b81e68d431a8413a827318811a86610827f1ad11a7627682688d1f06d408f468d874a1aa41aa468b835e06e40da878a8d1302bc25883748c9f020411246118b4216a42c2431f837e0c7a2efc24d0f7115761768f248a6f171c76844b595c2209452544818b8e06dc7798f0a88a309fc13b89f6881703544b243b787f2139c1c441518a6e05442058ac7088e0edc5018279154615fc1398a79081b13a4284440b82a20edc501804b130a035c52d43b782a2036c2288a8a82a33ddc0a88073086e036c1db89a313620374101803d12ce0ce433b86810cf2001c2f785db08190ede2058073076e25fc0258437001600d419c86790bb611a423385c50cee1a6c341800701aa13dc0288b0506822a342588ed1015e0e5437e8a950cd20bec1b943b780e6012c21b800b006a0ce433c85db08d2119c2e286810bde19dc34d80070816035427b83ef090225344b88051160a3dac1a08a8d0962046408d839f1da202bc37a86ff0c2a188c1db84dd0705120606d84518896080c0ed440d809611a423385c501e613dc0ca819d00a23dac1a0811b1da21bf41ca86bd02f6100407c8836881705440398437071a13dc02589bd001600d419c86770d0219e400385ef0bb611a423385c5131e01447b5834106973c2c76886a30de905460a88537007a0e341a58437067219e42ed804b1c360da4573434b871a29820a8c537081a054401e8437067219f435886810c5a12041b1844708a20d2c27485090aa615f40ea840a890310dc01e83390d0218b40ea8a1888172824506840b07560f62228c4471cba15fc21484ac881b054406d8043081a3ce454e440d889611420a8c0db02a21034225804308a3080c0ee440d87320df401e8437067219e42ed804b081a119a207c62108da12d2206c437098e3c7c4fa440b941a05644ff434b869627dc13c8a74869709cc13789fe82a310dc025839906fa00f419c86790bb6119c2638a5481b7036c1be800b134a03744f68041073228dc13a827b1446289c07185de81b7) (q (ReplayFast.packedGroup 6 0x19d2477c5cf1dc219d21b8ce7f00c505be47b816f110e080c225841b083216a42d084bd04520dc4473c4fd143223e2414c6bd080223c20b7c8f70896221c10183670c22258c27e88f8828f094c0a3816e87f7115c27d416f82de20a41fd48c980a22a32414c3591b022d8c5e98a151b0d0fee225816f07f6082c41485a1064606fc0c6841d0836106430882f7097a16a40f5823705aa0db4133818300463c4c4ab4829889625740b78a2f046e36045b18cef17a6003e037800e8997234c23dc24d0f790fee2d084cb095e17cc3d38323110a06fc43f8815068620c43f8836d072e03e4616416f8b42112c7308043083a106c20c820b07f60c8c0c6816f014e008c23d82670ecb07ac25e447b8086129c22585a90b420b5450c82f687f716a42d0895d03d608dc23d858502ee029c179802300fe0fea23dc2370b5216d42d085af05ea0be409c816f12b21c320a3c2531052239c0a382ab062e080c265844b086212bc47783cb08f614f43b287ab0f5a1e34181851112c213f43df83df05da1ee43db87af07e206dc1fe853b1c311d9612583710fee13f445788a907d6229c41d876381f23c6229ec1870f7911ee225822906e214bc28e84f909fa11ec1f387be88f7118426584af07ce107421887650ec6237445f880b11920fa41fb80af060204240d982b7109603e408f86070d2217943118373025a105e23d853d082d14be18682d70f7a202445e88db01ee04241fb82f105da212429788c691df051c1558317061a080c22582d70862184407b88ef12c213f4457824b0f7d23be16b830d0896184407b841d0b5212bc114837109fa1efc46e88bf10160fdc0578301021206cc46482eb109603e408f86070d2217941b98125025a0d0c1e388ee919322fc13288c904b22d740628bce81ef03dc47d48e784a620a418b830d028e075c10182d7146a0d9c225861112c627a440588fb073a0ddc47a848111cd28d60b881051467008c053482984a6051c101844b105228be2d485a112ba08a41b88a2d049a289c3de4a2d8b5216844698a2789fa27bc50cc3e70b0920a612981470406112c16b88290aa60be40b78963143209344f4c4fd01ed258e225843112c336fc66f89bb170d25664ac82d492bb257412582490f612576452824d0f5520a62d485a103f327bc1b38584828f148c2258e6103b2004c15a8317002e005420e841b0b5216842d788291116161417882ed044a09a40a38ec9033e0aa415841478b6e16a42da85a10b5e08ec0fc82990e1a0f8c0a3482991121e9c27e8bef018a2e1a297c0f9017d148e20d841909790dc66df8cdf17de2e1c06286d084a7094c4b08371191216842d4844b0b0e14bc47c88f70a46112c4f4452f8b420c744f7844b1af2148e2b08d8e86e31684291844b192e0dc429788d11d32211c174850711f114be2258c970b52168417288f90b160b8c1f6884686e3148c22585a112ba14bc1908e99031a0dc45d08395192e16a42d0858b105232c21b8c5a90b420d9c1ae858b19620f1c1b8452f944e148c516844b193e2e8401c8c97083a106c5958207018a0074297896318fe316c7ac8e6d1e6528b61b3852312ba16a42d0858b13dd289e291895d0896327c2d485a11116162c1b38ba100720d645138caa92bb112c64b8565072a32c2319c5f50c65148e291844c81431444294409d8142000c04e45f38f4e093443e45238b5216842c385f3145a257426485230ac209c44f78321055623ec40588f5035222fc0848edf051d148e26485f30b4228bc4f78321055623ec47a81a9117e148c518cb07080128be5c28a2d0b4215946e18a311d320d9c5f680c5145d28c65c282e506ce2fb406287b0945b2dac6cc8033145a1efc0628a3117b528b66d8855f145a36a4062836717b528c61ae8a271b4128b66d88a1989fa1ef22f9c5f31cc22f6c4f68b6a92c3094c50c89611b1928662258cb692c3094c6d78961143232da2acc5590a51133626685290df21b8a50cc5a90b42161c6e28b8303ae080c4ae8a2d1432093417287be945b16841908e99145a129c5f580c50f7e28be1748798945b06440c68cdb0b5208f467f82d30456228c16f88ae9433235427e88d292c3094c4b08dae92cb1aec37084cc92c316a42d085870be5094e1298965098e168418e88d11432112c64282e512c223e2515c2e511f1287e12388aa9433131c2d085a90b0e23e447b89e90ac2257464649e989fa35f24b2c2531916168422585a90b0e0c744b28d7b12ba230410585a913d20b9412482e3115e212c11b8bde93d3106c20c85a911aa0ba44208bdf130f08dc25e48c191820b9416c88c89183230416f88d492cb168418e89e4803b107420d84190b5225941498267003a04f4100823705a5256607382668da300cc0278e2d0bd6018a2f9c5a111160b94174887d1d3220c2000c45708ce1b2c368862f0cfe000419c425392b216a42d082530be6131c4c349c3807226767ad8338930f24c44de495d8b521684225858712b917ce4c382530be626741ac8a18933b261c12985f3174632cc0ad8b2d018a00b405085f90d021ccc65045f38b52168422582030b0e26741ac89c319a22f945ba8db5018a00b402785f293870d6420e8431138626ec4f48b0b170e2dec01c807114561a0450f85f911f20ba404f4a2b8862252a50fc4570cee1a0431785f90136) (ReplayFast.packedGroup 6 0xb544628259025e320437d8c548817004c40d41f9800207e4103841b08321d9415741f9910e003e00081f90002094c00785f2849f17bc7b540f7844e2532007c41b083212f407b83170556081c186841d045208dc11d80b1001e131c5958c7f18b6102c5d080c50e06093c325863a881725245fe8431089a327c1ca8cb1071a0cc4657867706ba138434d840b195503de07b8522899305a405340f7862e0c3425782290992142c2638b2b0fe2131c18b830d083603dc3d38c5b018a2e844a4864f17fa0bac07c88308a1710c465b8b2d18a2115c716804f0fe2237431a80610cfe0ce465044c9895e25f449884c71656316c07bc475038e131c5078a1309920b5c2188ca5089a327c37b832709ee0e5407b888b196214ac2ab86f50dce188c33f850b0a1a1872498cb2d0f4e03144988ba29293010451a49318fe216a42da85a10b5e11341cc82b117fe0a6407c870d02d220c2477ce131c99239e6f581e68d0b18d43428e2e91bb079c512824e8ea70a640ff471b8f4e092c43b45f384a600042f946f78aa632dc64f86cb806638a2335c1bd11dd17ce4ae82290be6081c11b866b098e2cac62d84750862327c01983391c5219dc2a98df505ea0adc108466b92ba17cc007c207046e32dc5968c5d19422744656835d001e2e8a31bc78d04961fda252c8a104961eb21a0c22b0fed07e664584c7191107960178b26828f0b240448ec8813b0b2411240018b42112c000809d028e079419188f7037e201c42380f91b1e30ac27e83970c2223e20f2c8f7110e0aac40387bb036622ec2888340828f0274129880711a20b5c47880c7836a23ba04ec001028e112c129841d0b42132404e81f9064606fc06381d703ca12942d485a10c6e363a252c4af1b1e35fc27e84a517a20cd433d86db129236141ac86110f7e23d440a88dc894b28d41b38c2b0c2203e442541e589921ef44798809109203e46158a3517a2031409140c783b239844448017008a1d4c36587a6813b051c0008253013a07e2058c5b70b6a099c13282c501ce069a04ec09d05560c5c0eb8203089616a42d0852f01622e1459b863716e6107420d8431083213f40638b09066a19dc33e867b0c5e1ac436d8949094a2de42048475168612f4046822906b2255c0f28b7d07523b2c1ea40c7946a256458d827716b502c618b809d055614bc10180b10b521684063863789fa24c440540c7889610c431b8cdd0066267a058c317013a0aac29781d70992112c20e80b105ae239c37e86f50dee183c32b86530cd60a1c27e8719018e06ac3cc82f10f7d1c66767811e8cd7046407c866b018a1eb43cc8719051d19ae0798bed0cd613f413b8265051e0bb445f40b1883a12bc51a89590e3602c420d85550992112c47386fd0dea1af430786570802258c12587ad02123804147811f045609dc680496392c61eaa058c71b095e08a4058471b818e046c0d587ad18461e6438cc25905d61eba058c30d0992239c37e86bd0c1e19a420089630e361c643d6824f0f6604247008649023e013c317802f01ea079c058845906e9258e47386fd0c1e1bd402f80611172195c225841b08620c0428881091c02047c14781c501ea09dc12c863715ea0c9419c86230cee11c46fa85d5042201a468080a705d60892473c5290a1e144445a41f98002112c0fc8b850b52168426584fd126227ba0fcc2530896000404e81d709961d5c16b81f9036a093447787b883f31ec406281f9145a2fb20fcca3511ce07e462448e781f221040bb88cb119e0e741bb8480905303e478a47578ffa09343c6409d8896107451081d9002e17cc444809d0ea72e1458d84fd04ee222c5ad86cf85da09a204ece6103b2005c225841d0d961e3420e844b1cc2076400b86cb0b52168404e84fd1445027622584310c6e2fb462480f9013a3c1419846cb818a2fb433584fd04d20bb4445466b97da2e4413b8bcc8a5b21f412488768003051c12982d7098e000444388070896131c2d088f70a5a19ac468832311e206fc2e3884701f2048a335c4c70f76131c2e481b5062219b40fd82410b5e091c455866b0242041c08482a7117519ae0f181eb1e0514b6263852d100d05be2e482fd098e1d4c3ab84af048e06e4455831103d619c433588d9117619a41fb851102de188a296c5a10a5a234419188f1035206fc3dd85c7108e031407c84010d721adc1208e3f023e06140ae452d8b5216842e481b5062219b433886f90d7a14b427e88f90b0a0f2c1fe88f08a5b3b444714001828e131c3898001055623dc26388bb0a22131c3dd880703660d0647383410b8e23c21a0c52510521bf2000c147098e0004403416f88e202bc263837508aa255436586cf0c421b6c296849e8003051c263825311a20b5c263871311ee17240da83110ce219a433686f9040610c425787bb048e23640b7844b0862239c59d800116ed05be05784c70ea61d5c02f837306ea11cc22a89550d96001c310834109f23b420a3c253028e36340b7844b1b8a23dc473c5a90b4213f449888f882df05bc5c1820319b6013c0eb844b1bda107421888e717d625860628a8c91cf371447382ab146a311c4ac82771ae12566132826705d628ca473cdc50b52168451384ca83f316a42d084fd03f105be7308beb13da2e0a0a3c14702de112c47b85a90b42239c6c8416f828e05ba33ace931c6e))) (q (ReplayFast.packedGroup 6 0x112410683ff037e06a400080e9062e007445e8849021220a200ec44901621eb441e840101f21ae435b8123048238fc062811f040e061400e815d05ba22c209ac0e907fe168409a82b1064503a620d8419097a00041ff844901d2058409a888682c30aac0f58204826b0ffc0008449092e10c4444888510fe12ac2e581bf106203e40c681a90b5212bc200869502461ae435a86b704821a4471f8f19023e06240c283751e5a1a1c003862d0cee1b9c09a85cb111613f40b0413583520b5c18b815d04aa321a074c5a107fe0c8416b85130002125c2d4835b06ca12ac2b580e9026a06cc44b865d113904d63eb87dd0df61f52074c5a900020d9425585a107fe0c841ad856b06d2144c44482d7092e03a40798421026a042c44988910a02223a210c1b703661ea209ac11f0482182435c859b113103a62248047088e108420f841d0b6e16d41ce838901d203b409a823b0a160bda2f9c75b0be5182627e85bd0c12183c36a86fd0ad2164c2924703835603e408f46df89fa23d2350c7b9049622a234cc3010a2a1a6414842e787a60b9c33a4695836e05ba349c0f3073913362e284cc8cbf0424761465d8a0222521ffc3ff13c9065e0cb82a88c9b042414746398b8e17da24fc10901f2127a30fc50f074d17de0db865e8b37172c20044a18d421d9224fc1ab0c3e047a235c1eb055d0ffe15d800108920dc610381eb055e083215dc95d0f760a3650f88d084a31ff43fb8249100d08461b8897682df172c4b2840082d30ffc08f412181d6069a08ec1211c0a149206bc8bb11ee02c44784001886200040b486390bee1eec0e9820703c6106c20c84bd11b208dc0f588bb042208a406b894f018a189431486271bea1b6c2ed87031686119c20484a081af00040b486390bee10c40e9820703c6106c20c84bd045207ac08e88d10f76236411b88bb04221b7c57f8bb5009a035c314862708121b6c2ed849f08d6154c4b1816e823b0c3408e4211815e08a4257865d03aa189431486271bea19342ed8251042203145c1890308ce01bc204821284230c041fb8bb717d61b94233846b06e6102422985c90d261a5410881fb0b360aec14645f78836106425e822903a617da34fca050c4917de10382370bed19760188037161517de2188f1f10ce0754312862b1bea19fc2fb84c712de1c0c5f145f799fa2f945ba80c50bed192e5d880c5167518e60b480010d3e226c18681d30862106410682070556078c31c82010452047640387bb117623dc12881b31dfe0424325865d0c4e183c0ea80310076047244dc16900021a7c0e98419041a081c15586391136080231cc5b70b6a1684009801b00b2016c0538e99037e18e244dc431045208dc44d8f1f098e256467d489b8862226c78f8cfc92072d1411b8b38915709643d7469f82d200040e98207120623443dd8247115608dc49886df0d3d258e16b89bc8d3f10c41ae896303aa18ac314867f0db6272434f4963806200fc59f46df886211d425086d70dbe37d43168cf903a924c649887bb11a2091c44d490383a6081c218895d046e240c2638963168600c40ea862b0cfe25be4e48cfa92c7240c263895d04522566218835d12b20754018803f16e52566312862b1bea19fc37289c91b65240e4ae81d3040e08dc481893199fe2d14026862b0cfe272467e490392ba08a444dc43106ba226c0ea803f00622dd244dc6250c5637d433f86e5139236d2446c4591ead1436075850c8a5b14b444345f7806e17dc7ac475b83a62c4458f827316bd15ae29183c6850b383c1a84169800205a43ad88311c4e12bc43f88850a0e1e9c05784f711161c542b586b511061a441ee8eac82bf06140af416185d2058438a887b0d720b4432a825705091d6e71389e5110e21fc729888b0b42377c43d85330f4e3a6416b84af0fe222140d985bf09ee20543ad834307960db20b4c00102d2221a383c7070ad105a6713888d13ca05a43f887a71112171441881ad09ee03e47b7888082d313dc17882eb02d205dc445887b0a6616fc43f87a705ae1fc444281b30b5212bc40a875b06860f341e38882911b27942d083211d32063c0c8889b111a13dc4f285a10642063474c88310b521684442836706ba162c1e3888b0ad6220a446c9e50b423a642d48587111a20c244dc5b70b6a1c2c02080230209223644587f111120ba427e80f9186d1c6e38d88869037131c5e84765994e2fec13b8c78899301fc26447538c9e0bac25346fb836e14021f1c3e30b091bde0a282d480cf3914033465380b61d4a324c89b09fa227231dc6530cb117ce5888b2e8bbb13f47ae8400828f13f476841338332051c11e405f89fa16f405783f70366149437e86f50c1e19a40c58f210c46047c090837301a201e429880f901f6017c09985dc8a47051409d82f68a1b0b14134450b8a16067c481450b8b6e16d42d781a7111a0aa2058c1b70a2204242e384010d72003e12081fb0df20a3c08f82770a490006000800f0162083444342538b7a13f429241f98a2204246e340b1801e000412981f9062e0c3444382ab040e201c45d88f703c63bfc058865c825f171c0db8400816322ec0848301083a10642db85b50f7606cc05888ab040202b4009801b00b601640d381250992062c4d080c512dd02c645d83010b5208a411d823704a22364058864907ee02bc6fa818b024a) (q (ReplayFast.packedGroup 6 0x37ca368c22b0da122362208cb890f3110c6a9485b887a10dc65b4761887210fc2228dba8e2f1c5c22184451a75019e373803300cd06be01d8b16835706bc3b081aa9053173418a47ed8b9a133a3e7c5cb1d2d17760de85cf080238dc725450b9d1e142c74241af8ec206d40d787ec877714c409683d1077514de2e385dc857f171c5188536830b0a3c0c282be8cc726d4129405f8a1e042c02f465980ae07a22cbc0f90212165a31dc63b0c99165e12c812b0b3619342cb86630cb11f2617489228f83083414c82068dab06f420045678daa159a123c2470f921f02123c7cf0496091c49347cf920a093448447c98f9209243e745b782fe0e5c0bc41218b6e16d407381209003310c65882731ad51fee2e683108fcf18bc55e47dd89d2099a3a7c74f12360b7443047d58b8e172449447a988aa25523b2c50f0a2224523b0c1bd036206dc3f3475d9ba6081a3adc02304d1007e00f801b002607c46f1805c8eb335f461382771aa906ae40c81ab10bd1d5608581348ea310f4546474f85c60b6442d474d89d2398a03fc07f00fa069a3a5c0eb058a098a391c25906a91c1e04481a681cb039408246fb8212245a36fc43715191ace07c81ab0b7a1a5627e863682bb13f42e3815c8d270c8c0c782a4894f010c253429187c20a42007c1090a22003a343c2590ff519760d782e3062118660dd840082bf03e417181ab062219b433882410c32057a31bc1090a220582316c10b11c5142e0a0822289bf170407c850a851b3acc27e8a1681a3137c469400181a200043dd40d789fa14da000c0d700020344146460f85b2228a2fbc01d0d721be42e384fd1da2232a06bc0d101ae23da2cdc2dd017d035e06b80d111e1048e303811e81af035c091456f8b8e15ba091c59b0b420c7416b8323037e03442e387bb0246211a2f2c01d0d721be429b888081af035c2cd45df831a0c822cdc0d1100d035e2cd82ab01a2035a2cdc0010e350f262de81b1079114f627e85371169142e1e983fe8a03010408244cb87d2060225dc37709ee1a4a151c1cd03a20a8a252cb0709750f2617483c887ff06ac1fe86b90d6e090471f815f82be047a1e4c3d3077313f40aec3ff07f90346000853d0b8a168438d895d0c6e1a8405884a505560c8c18e81bf05ae03440db812301f21ed40858f1481a320ec12587988143092c3d7400181420004068880711e21eec0d987550eb239bc47b85c7003a1ae447183b902ba22ea1dcc10b003a1ae437c82410a262344063811f04fa14da1d3c2e910810a461c286be826b06d409a415d8df2140427b8ed0826b03e4171838a8143028409a85df119d04d609a80a10ead04d605081b70b96132c09a824d0cd6142c3da4135836e166c35c86f90b96232c08584811da23c541bb84f709fa03cc07c89ef108204461f5839c814303442898111100a235c45c88e111e63b3c3dc8805095e06cc2e2851106021d2c3a7805f11ea394c42280f91ede047c27f860f026a1bf426380a082230344289830d045212bc1f885cb0222239440488db117a042c0db83010a2a100435c86b50d4a07ec31183a5074e0ddc19e833b02ba2374148415d87e216a425780af102a17941a183b9024a0f2447641118b960344289815d07e216a425787ff0ff21e344008301022214440dd80af0802205435c86b506861a9431185e5074a0ee409283770792200a0aec0d10a26168405885cb036e3b3c78a84010d721be445a850f1da214a413e84c702b9144e15585130b2307ac359456f9dde17da297c7230e4a10ba295c75d0ec210ba293c74d0ea210ba280c515022216a42d786a503f61402068c88701a21fc443e88850b9a2204444887d036a031c285c01d0d721be40858ed104fa3c52280c3a506aa0ddc12b84f4897714ac2c8852681a3221428087370e76034478e83e70c2103463f881b71112007435a85c707e212e425d8229000212bc39b888710fe1cec445842f1102143c790887b09020ddc0db801d0d721be42d484af0b5e14dc06884f704c213d2280c889000212e42568e53110a1fc444087631061137e3de8247115906260c487b8899b02ec0d344178cae0a3a1ffc6b90d6e1be436a85250b2639d21f2c08504450dd6058883c857b09dc1aa425587ca3af20c4c8cf048e22a20b0cf6d0a4900762e3840080030074000880681d304441d2400187fe03a400e800110121714224878d04961fdc0b087f90a221ffc1fb8497100a0624255880a8313168425784fd03121f8c74c8ddf05ae0af43fd418987a61c54174856e81d300743f840d1836e172c20086b50d220fc43d387350e7221e440a80af0d120c040848ecb0bee179444680571e2a018406880791535007600e88f101d2007445d80b111ed007612a85a107fe007419082d7000203a424b84af11e622e446b85c50a220fdc0c48ddf1ca6230c36f88f5057b14cc790870683131ee40d984970862062212ac3ff0b42007400080e9092e172c19082d70a5e05760db80b108021eb435b86d5024620f46ef8e53116222fc27e85330ad1048e0db84010d6e38fc07c8f1502460614062815c803b00041ff80e9092e10c40d481bf003a062625788f311721d3c3a588d70f72211409ac0f9015e0fdc28881090602171408f84cd00be181c23086570d221794311828f06e60af409684df082d00762e581350002) (ReplayFast.packedGroup 6 0x1cac1e485268043008401281bf0bf610ac20f842d084e0c8c2dd87870e4a14ac3a481b7079a0ee2010c41f004a10ac186812d0bf610b4284842712120bac298852b0e7a1d243a085bd09fa0fcc0c281310e7e0aac3a380210a1e3b4437a86611e420b04116822f198524262fd8025085a107c284842b084e0cb4197852b0e9213f46d38da307560fa46d640b3807202ca012c2e50e860094215812d04460b5c17482df0e561d045ef859d1bbd17ee1f085fa8d6f143c3a345678ace1ada297c42d083e10ac213852e8ed31da412487828f1331844fe8d148ee309c45d245318a6614c43b8477989621de23c3c42d083e10ac21385268f0b06742dc4781807e111450d83bc8ef708ac31f47779c160f023b7c031087e25b40ea474592ca19da393c43d0dcd1c761d58f468cb3116432c41f98b4e161a096c1f9025a0fa439544b785d627b21aac991130d04b63a183550e3a06b4216841f0856109c3a2876707ee02bc39d85130e7e149c38a86c1025a2274392412d865a0cbc096812b0e9225bc3a0435587ce07e638e8743096e394c2fd873b0a2606fc197842d083e14241ce8727004e099c1908dd103f21d243a0873f06aa1d1a393c41f08560cb40b8890885e306fc1788e8083f31e1c3bb877b0f021e24393876f0962171417f813107ee02bc29d81b303f112de3a184b7004a0064053477d8f061e1415f877c94031674190491192222fa225bc4b70e75166e25887ce896f144c2168027083e10ac25b84ad04ce177c00c8027020a1cfc3a287250e561d041fb810901f2166c50045df8ba20bb42ef8e849403107c00c8de90e4a03e44f9cbf113fa303a4f7c3e706d917ee09d85fa93db374474c49e993d209ec4c349e993d230041388bf293d309bc13e8c8293b70f9c1ce49319186061445c47fb81160d5a307c9f30ff51216498860e8907120c24285b8899b01fc266499f933e0c824e8c191126526fe737842f0912163a4dec41b1ec5248616583190b71216e70e8def0dc91d863b0885b194210cc64f4919928224644a18185124111ee469847b11ed26d60518104934305c428046a789121a9a4cfc1910485264e21b845713391a9e0868221010a090a1d2c3e9080900760dd801c86e7143c08584b1015e0dcc35383a48ccb34441398c188827104c399460f8c1e328a1aac2df04b21dcc3328354842300b4108499184ea09ec13f8c1c930f261c13982791abd261e61b826d1849260e0f5824292fb04247b8864c92bf0c1c1828f3e922707ac15a413f827e0e1c1e145eb80a2116403185eb1239227618081090c290c4e0578312911b09dc6384721809e1b7a0c2c2df03091c1e10f80850e0d1b5e12584b30b9639f430c40999e0a0262307c1d31262359c1398c3e857310f421b84411b8909ae21b888c84bb00d40aa809e8327183c52c872104920c1c18582b9044210a4184821f004609ac53b8193158a39dc55b832908da0acc0e28ac108ae3cf421988bb118a097436b472194b2064c5628721098e2b02390c30511a1183e18582b90612228418382210852087c011826b14ee096445142b98326296451f872105722a84184830b11420c1c451860f04b229da307c5ad060e1694182899305ea0bcc1f5858485730c2c18388a3060a22942d685a505ae0b6c15c88af14ee264c2c3419394b20c1c185830503263d04390860f1149084e01180150209064e52c82b31306013c5508f410e4228fc5088ac903262804018889d0426276a0c9c3070326066c1828f7d05ea0bcc79c8912913b0c1c184875f1ec11c86159822b147d06e60da81b90f251a7e44e8b8b02b22ef2309c039066510164c88abf002210dc4be8a0d01ba00f419c8677080a0c9434f861315b620941ae8a45137e071c03785d48c271a7c55f8011086e25f450680dd007a0ce433c85db0cee18bc202804b064a257c1f7872102a2071478d81e70baa2a342338119023602b403880790496184a390c97d141a037423c8aef04ee1c8453f488f838a223a108c0c5042125f64fe8abe91cf3c1c373469f80a22b42202c0d501a629fc7cb8ae2880715f42bf8bd8842701bc34f84050806239c109469f83aa1a7c31284091bea084a34fc69f03a906162998259030a1444129c6f504a5061632b866103090b4630c8e37123505160a2854f05a125be0a28ea88a8f151c2a5842e925b010c05343f187ee0fd41f8892c92cb001c79649638ba20c721a8c47306a118fe0e3863e92b337241004931926209fc13a8c1e92232e7c13a8bca85970b2c488493197f209dc63b44ef89da0992275c4ef09d616e2271c4e509c616e2494c54505a9249e08081031d29248e2e781bd1dc20c52267c4b1099d246e12688288c3f042c30f46198b96186248bcb8904ee2e5a489c58302f51abe70686af07b1191e68e8d210abe348a25bc32d06d908ce1fb8303096e191c1194909895a0db2481c419084612b246ec485095923661f5858c916b0f9c2c6415182a20042108c051098e10cc108489d82ae056c606429d81ce0a723f6c48d0fd9216e222885a8fab17143ea489b887e253a148c547052109562a18254912f0bbc71c481d87ee20722adc3270ab522562e383fc893b127470983308d5f1abc33d48918212042c489463f88fe18fc37246eb8dd620a23f6c45b130d1bae37587ec80f701ec7a6488f80ae))))) (q (q (q (ReplayFast.packedGroup 6 0xcc340824f151d0cfe19f803d006625aa19fc9dd005e26120e5c1cb03c6054419f83cb073a0ddc1db87310b150ede19f81cb07960e741bb82030b150d3672d8356867f072c1cc838f069a03cc2d1847900161d841db804106ba10b4505833f082910b60e5839908f203cc005838f069a1d841db835d0082168c19f872b085a1c94565442d8b46072c1cc847901e6002c1c7834d0ec20edc0208011067e078c0398327089a073427a842c867f0a4c3af8dd31bbe0cfa27ac1cb07320d3423c876101e6002c1db85a3032a13d40f9863489eb00441cc834d0b4616ac1e585850c9227f4357442d8386012c2d585b109ea1cac21784d708da188433b82750e6d0ede21683b713950d36079800b06d20d32392c72515091056501872d13ee1054198472b8e56282a39fc95514e11cf64b58f8b131d1b5621b89968397072c2da81a50486081c38d89f513fa296a357cac7098e296a31ac9491f1117b64498f190fe9162e1fc84511efe1b544f1445f87f22a0c7bf8ae6885b0f2c50e89a3001603cc13b839d1f2e27da1dbcf1f136e09fc00542fb80221abc50e8f1f1595072e00880db03960bec027842d076e2b2c53889cb086e25821dbc01101ba11e41e5839d1f2e06740ca817b076e117c1a6858b04ee29e22c5c435151a09dc0628a4e88bf09dc54143b780960f2c2d585a3092e16141db894d0cf2176c4aa858b14e110b62d185b5039611e406e81a50486036c0e283690b560f2c2c2835d073a3e5c1bb80111cbe10c420d8555085a2bec5638adf1506292456a832509b211fc010442d885a157c22f84c70b1709dc527445f9276250c4a38481105910b65388ae11496131c115885a87df008c1c442fb88f20f2c1ce8f9701ba266c13b897a8397037423c80db0022072c3f4844b038a012c1f7898512ce10dc4a686770cfe1a0c34d838d130a0c944c780d505f614244c684d3104a0d6c30e897508ea26621f7c3cb033a06540bd84f7038a012c1f7804f005e0edc21b894d08263c6c54686770cf217b408d81190c5e176c18085111c5a119c1c6824b015a171453089ab0a4a39247c643b787f2296c4db8157018a1e943cf83cd0f41072e398858b0fd2112c06d81c501ba00441e583f90a0a15fc0e582ab05da37a41328015002e0db41ab83b708da10b422f8a5b136e2b1c1088ab488bf013c0e2804b064a10dc4a68a8d0cee19e431786210bb638b4233824b149e1384530442d930a263c4bd842d1311072e2da858b0afe14142a987e90896037406d8011039616c4157845f051210bc23685ed130a266401e8e288bdb012c027802f123a18d42f6867f00c6253452d80c5136d162e2d1819506420abc22581cb079616d42d581a10b4616c4154874d09d2162c254873b88be10ba39bc97b0e6629e2398c3cb07f2076c0ec8e611c6117267bf8a92837b06f428785c88e5f3dfc530472d94120eac505472b95d209d453e47258f022b8237fc10b1e2d1bd60db82be8ddf2a0c13b8afa8dab2ba413f8a0a88a311444f589cf04ea275a228c451150a09cc50e46b7809e014403946af886a10e450e469f95763e5c53c40e98a2a03a234cc0e313411a3e13f8c1a8d0b2af414482ae8cdb2e545dc8275178d199e69d82751a0d198e4fe8d3a8cb706ec065461f9832302413a8bf08bcf042c08485e68c2f165c0bd4493811a124c111460d993609dc63a45fb81aa0e0a2f5c6b51db50776101895b03b9179e34286588b93198c3774019803226fa2e1c0190ccd151e00c85468b530064493459780323bc200fc019003d14fe00c8f1c8a630064719452f803239ba295c0190a7d149e00c8de280530064014442f803210ba26fc2df0ee5116648b8ba4888b223462f442d864a1384010442b82ae1aba213c19b0f09107e16b89e887c7150c1f142d1837a0b4220bc5cf0da909ae222826a837306f40dc43f580320cbc74a43f385ba165a1dcc2e909bd0eb61fa869886f7188433b894a8697185c1fe432f865e1cda19dc5a11de90cbe0e581cd040d0cb649482f2862312c437542d99b5a325413a8d5c85830b340c68a01059d0a3e204860c851b373c697424988b2223a117c69f178108b62e58f16825b16a42c4411d8066179a07dc5a70b11031e0da891a804f0cec1bd8df280330064216841f0856109c295401980321d1a010c437129a115471d40198a5e1cec00c8743036a172401080c7004e0c44335866d001e1db2013c5c90eaa06d4085850f05b2009c07d868f020b05843038271082d03ee085827d04de3b446ff828e804f10b401382670e5e225c3b540c780321d0c14485c90eaa06d417e810b0a1e0fd4010832d020a04b40f580c706963b447b7811d057e1bf437a86ff01f61cc43bc865b0c4619cc2fd83eb0c3e246c3bf85eb07660eb466940c7885a107c21584270a4e06d42e480c6825b17243aa81b5021608b427b812d07d61cb43988249124504b60da832f073a04b407982d7071508b62e48ed1057e1bfc3b489a8825b06d4197839d0b1a03cc24b8f150ed21de43754105836a17243c1877d018f3c5413e80c680330084729812d0a1e042c00c8027020a1e1c19785c7036e058408f84f704820e7435c83cb112904b607c872a804300843b340258e8a1cca010c0210e86170c216841f0856109c392852b0d6e0a32010c42d083e10ac21380210a56) (q (ReplayFast.packedGroup 6 0x29c4025809708f20df410d8acb12aa3c044a6402180be0d94202400b8016012c04b847906fa070c19f869f129a19dc3408679000e18bc2f785db0042015c7308ebf08be25541fc872f0339015e04b81a10386080c06d8e2f0cb23dac08585150d1900861fc897b1efe263a005c04b0342025c23c837d01aa135c19f800b0406036c0e2805700ea037402b81c501aa012c19383f9129a008433b89a508da1a6c2ea85fb00d20d241ab898c80eb035419383f914b62534010867708da1a6c2ea85fb00d20d241ab8a5e801705440d0809708f20cfc26b800b06fa035402f84051cc23afc0bc851f032a253433b86810cf21a0c34d85ef0bb617ec1c08359033a054c4d58a5f12a229ac1d983b500ea2be406d836f103a0a4c1d6814f10ae15741564153838e26640a98f69138d071e0258954833b025c23c837d0436070c4bd86ef135a08445274195812e3afc7308985136e2b1c1088a5a82f3054404b8479067e135c02585030de21bb433f85db0da61abc2324151812e11e426b837d01aa012c27e80dd129a3d7c33c4075800e071403a83470ab5037619381a10016025c23c837d0386017c202836706ca0d6453c89b7158e2ae401a807108e6092451482030526077c114870914820b0c4ad81da812f017c2028397012e27d44b880dd00a2086c50e8a030882054454640f781ee19620a8c05f080a03141b389a2812f27f404b40dd940e086c4ef827f15ad025e10d8acb04fe2772005c21b0016025c17d400b82a2070c53a809713fe09fc4ec80e300be101400580dd1365054604b81c300be101413d827d13ee273c071800b134603760b98500812f070c02f8405049e025c1c88f971509025e12781c3012e2a144bd801102a229e402584790386275c01784370e6626945274097812e093c0bc80dd006a004410d8ae91496266c565832b01aa071c03786b71d4a1cca0bcc5ab033a025c169824f0022012c0d0821b15d2272c525899b15960cac0218f390e66077457d8677146e18bc1a7891d09a60a241324097854e093c23c8195033a0d7c0bc801101ba012c04b815104ba26ac4b3802f136e10dc4dc425d81ba0044412837b131a01c412e85f90d0225344c2437b82a2004402580dd104a1adc1bf837b14bd0dfe06e8155018a1e621bdc071065200d40e284e914c203542ec8631123a0a241ed409786be083c25a89cb1336055401a807115d2035419581a10d6e0dec1018a3714e2071404b437b8d6e00d40388ae901aa0cac56587330cee1ca42ea42a7876e093e06e827d054e26cc1af824f14790d7e02181a10b6a06946f48e610836080c1218554849f0fe423c824f1efe037413e82a713663ce45578aa909ae0cac008804b069e19dc1c98980854f0fe423c824f1efe037413e8aa901aa135c1958011086a012c01a82a7147a071c037835f0c3a178435b898086bf017c202847508fe2abc1af8aa6854f037413e8aa301ba09f44128aa700e200d400884351d3e260400886b70cee0fe40d08479049e3dfc06e827d1552035419585a3032a17540e280db05263e22127c1c314ea09f44eb41a183422a7c1278a8704f609f406e89fa849f0fe40e18a731efe2a4c0d08a9f09ae0cac02f84050022012c21a824f06fe0a9c4fd8e5f1362103c51d81c7082a2a741af8a9108fe0dec545441583422a7c02583f9038629cc7bf8a9309ae0cac1a78677066a2a2a207c5a3032a0b0c19182f486ff017c1f38404849f068454f81c314e6017c202824f0b06113402f84050b062a7420d801100960fe47bf8a9309ae0cac06e8a8b1c1a19dc1a78a3b058638440118224849f004402f8405049e03742248a9d15160fa402583f9038629cc7bf8a9303422a7c26b832b1c1a19dc1a7837f1475093e0d08a9f13f609fc00589b1049e11320d0c1a113f60a9e4fe8a8a8343070c53984e90b6206840a881e3054e0f6e133801703c10ede10d8ab087271ccc55141c383860e4c13b821b153d0e4e0e180f304ae017c2028393072a11421c9c1c300be10141ca801104ee095c4cd8393040628dc53883b71cbe272c56580c50e410ede025843108921bbc4ca8aca87270044025827704ae3afc56586ef0e6619e42ed873e8387070c1be436b80261c12127c05f06d610120fec01303f9086e02f83950809072e10d82d28387017c1cb840480bf017c1cc805f01e6002c23c81cb13f626c454f827504f613d4539405f849e0df40e58a8b00be27f44fd405f839605440e284f703860044545894d0cf2176c025843708ce39c433e86b10cee18bc003832512a61fa44d8815712fe2a3c716804f1e5a2c1437a84b3151a017c1ed424f882a0df20e1c1cb049e00440e184390076178c54541c3839616c40d083b702a2078c1538011049e10e40e1804b06fa002c1c98dd913622a2c5498a73064a27143c084e10cee103c54843b7849e072c54f83b7136210b41be858b04ea29ca2c5c1cb153e09ec27ac699150d10b60e583cb01e610b41ce8f9714e50ede008824f0872072c54589c50d0218141db800a849f093c0e58a8a876f072c1fc8157006a03fc21680d50b9229ca127c24f007a03741db442d839609dc54f424f802210dc19c86810c0a093c1db847901ba10541c6873d01ba093c0ab87e912cd10560e583cb073a3e5c54f827714e50ede0e589fa849f00440e58a8b0e66) (ReplayFast.packedGroup 6 0x1c1e63d8e6518a91c166478d5b04ea3672278c75f1bb613c45ef46f78a4e0aa221cc26b088610e46de42d9993627f46ce4169817a05a209dc13b07850a8e15182d884db09b413d89fd1acd1bc6597827116451bbe135894a8d5f00e40ad86ae8ddb01c467946b7866619dc34086830bf21abc5cd8b9d173e1c745c946af9e6a027c0388c588d3f21c416f88588d3b060c10d42a3854632d41368d6e8d3305d474645218b8e28c42e385208d1b2d940628bd48ccf23bc25141a787ca069a332c0e3034901766eb85b71baa017232cc8d5124623d22b3c5c10ace3b6a324c885124621f231fcd2f1a5a157c69446358f1a1ef43dc856f0f59124679784910c9d097622b825c8c631ec449187b88c3f10746f4461d870e1afa2eec87d0bba2212147c339051e0d1a309c1bb03621e2a306c3d112790e0e28283828c0b27f46bb45fb8b3620ca2f1c4210b350c6e0c6831a8bc3112424145d9888a0d822e4c01707110d661ac8c8481cf039c13445c39b9a344a0a2cf13030605122dcc2dd05d2249218ac829062a1f544a045b5857e232a2d8c92311a1152621485488b5732746dc82751ac1168e25984b1109d0b1614a82c500e5107e651827118ed086e20f821a86f716bc1bd459988323a722c5c59f063915466068d2f04ee3412275c55117e1039e07384ea8acb11142b88001012d07f675a871081d71f7427480eb01ce07f4132455d9816348c13b8d028ab709e42ad40b38166338a2adc2731a09122e63189fd1a49119e2e884668727122c1c94035806a00f401c8b8a8aa309f4638454d8a9a31b225ac4b518c5153e6348d0904ea350204cc0f90131153660a827f1aa10b4e169861e882b0c2420a4531807e14c22a4c41d0959151e2978242806b2efc01a8c0e8a6300e45ca451f982a31b41398d0c8a333cd404f807119d1016e7a4805a80bf12ac02f4019865e00620e7c1cf0b85138e27884e288ff171423f4211816e08420efc5d103bd1456161841d08361d6c11240db83c6036a281c03311cd14062e2859886030c044be438b836a0e2a194c3290c7d13d66058c6104fe348a277c27904f630ba276cc0f18ca09cc683448f9a76319413f8c0e854709ec1388c7c85430a941518526839b123c0e682a089d703ac03943d7809e115c1eb43a7921a23fc485818512010b4e07982d285cf0b9c402432d865a0e9c46a42e78ffa202c17387e28243048413144e3858e09920cdc13b0335138617c8d1288cf150c04b4427924623ca0cdc19b084e04e4233432d85ca0b8c4254233865a0be206dc2b301b5026601c80990c2502d605a8232899b199c63241fd860e01ca0ecc1db03b210640fe449d887a157c24e44918922025a02ec05d0b2d12d6606827f1a5d128621b84331a71125621f8878891f0e94152409d82123d0c77f4089811202721dbc19d076d11fe2e385bd12850ed62958a1885ab0b542a483b486f7169c23f41a786f6069a241c1c7095911fe24a83a488f3153c37b4467838e1542232c447137a12b2222c4ab09520e92156c26b090905760db815c84431114156421f843e088400a841b1bd1117e0ce8e6288a31c441ce4445853e0a5c105442d81b6065220ac3a5012d092617a82610491103e6468c7304ee2fd20e1c317038505460ec81db00260542203c23505511016078802887f335941398c3c87b710a411243bd836e1e3a1dbc1a107390ed62a6842e876739dc1b643ad87ce3a321b7c36f07390e9628c8517085d0e4e24780968707141c217437f8d4e08fa1bec4850be623242504179812e0b540bc851a86bf1f7c3ec83b90f45054e0a9816d02ce0d7a164c2c905e50dee164807286df0cbc185857b095212ac0d0842e86c315d42bd809683ff11242034151883207fa06ec2031cc1016e0408163010203740b5805b02a10d7e08b807286b335f413f8c2686ab060c1ce434998ae32546488c7519261c746f883bc868f10dc4ce433f886e270a193c0e300510bee2af85651a5d0b4e169844484bb071412e42d384fe1992167cd1d02ae2eea002c005082211b41c183a906ad0a162398284855b05e413342a7891e0d5a14cc547078d097623983290876135c7128e1e849f1c4475a8f7e828309e413d8c18827b050409e802884931e44167421b86aa18345fb42118432050476c858e80b3016c02c807283bf1514176858883870c1414d829903860224039400b801613ba0eec00b0999071e00584828387002c49041a780161c1a0d2c00b0d3901fe005807e8343002c275419d8016138a0cac00b12b105e600584ec82a7002c6fc4151801614c20a7c00b0e190376005870a81b7002c7434097801616e2039c00b034d001600680050135017e00581cd0ae215dc2548e87085d012e2aa841b1cbd008626b834e8023131c1eb400b8016017c1d2400b8042002c04b847906fa086c0e185b5034a0fe4008833f009601cc0f181c50486036c5388a4f14d625e452d84351efe1adc399832514c219dc06a84d70c420d3c2ea846d147201a411140db8022036c4c286af01ba27344db40dd8436025c56581c30d3e135c1958011086a012c02f840506be0d84520877b1571036e0d285b503c6090c04b8011009611e419f821b057226e44cc81a10022131c38d82bb00eb0aac02bc8f111ee201c05888ba801700440108057086a002a02bc21b15f6))) (q (ReplayFast.packedGroup 6 0x1c6c18d828d0ebe0b7443d409b84360e7202ec17f037e132c09b83e91dce04341c7832f0206026c04780e305623afc1ad805d075e07d438d86af051a168c10c40e3832e05fc04782451d7e0d646e580e304da0c1409681df0ba20692136cebf04d720c444482d911150916739817e832f023c75f839706b105fe0478ebf056a04964f285c28137165c0bf408f824a3df40478245072e084c096838f02c6065c18285d103be043433282a306b609b404d8219883e086416e826a832f04941228213011e0e5c07d812d095612a47be832f05320abc1b18349021a198c0cb873a86c70a6412281250426058c0478397025a3df41b18663047d0d8e15d850b0d5e122c0ad8728848b0da40478e53011e0fb46ea812d024a3df40af82af048a260c1a4431186c6235c467831111e10d8e49187fd0dfe232a1a4c75d091109160a4824505761c5c24582bb0e521d6c2d18c65066214c47b3408f824a023c1098163024a023c1098299071e0e5c2a48f7d0692043473d8f1308d60aac6ed82a3104e0f1c421836311e61a343a143c791f622fc05888f486c7210c174884486930a64092808f071e0e5c2a48f7d01e60d8c1558ddb06b60a8c13683490dd609ac20f4363811e0cb414c8125071e0e5c7be835b0eba09b41a4435f8b5201ca047c369011d04de09b85b6811f0d6c1b282990a9204947be808f055e376c0df8ee702fe04dc086826d02920e3c10c809b8d1a026a10cc6f1083e00cc35b408f86ca0d6c14c81251efa0aac6ea801f011e0a24197835506be198c10c88c108710d7e15d86310cb21cac27e84ee811f3754197808f06ab040c080802885b313f416c433b8c1a0f4c1e7893e8637212446d88f30f7a23dc160c1ad0b350a66092815f9efa0832092c12509560d940af831b05560e741b180171bd21a72092c3650636057c155839d03060ddc2a489030a360c1424b832f0d3a11246f48e5f040607fc2568483002e0604160823d090e16ec1c4835f0532049419d835315fa03141e383550d3e22e424f8804878f202431288f286a720ec12588468677060411785510b720cec34f431b86ca057c1ce8359089237a400b83630a9212b446e838906a60c6c1e34363860a04b439f85d10e11057e0af839d0eb20d8c00082bb0cc6090c11f837f03320ffa10dc24f04350ffe1ad8207049e3a140ff436387fe3ce41b1870487ff0604117850a82bf0f9c2e983e907961d64157832d0bc211ec28582e70faa03e40af83ff119d17861848d2f0aa2303413f82970bc2318a3b4c7ad0f1a02c43dc475986ca0e741ad83690416093c265874b08f60aec28581eb0eb20b8c459876901621ff23b4c84505c6233a285c841108a211c1688798891312242858ed6813b1da404e876b8ffa248c40247699166248c45c468b89621a2a3b3c7b911e2093446747658f720934478476389661c8e1f287ce8c271c8c66143e5836e184a0a7c51b029d08e611c83e489df13bc46982d111e513be4a0892312550d661ac84ef191a09f45fa474d815a0c023a5cd131a4609f460547498842184a3a2c1fb0c99023e09b808e8e5b09fc590442d89c61d2c2164723980609fc6264709876e0e2237dc72d18cd0b1e14b82c7012d17c669b89fd18d916ae61d82731ac50cee38482df0fca02c442a423d847a0cec11f45298d721be428087650a510d7e1af87490df61e943cd81850f3910962d5891113fa031459443a593fa123a0c9c5f10325065e1d28261032e3a12090c425001608ec0904195860a0aac0ca82068e131fbc05888568df70f243e887630f2d18960d984010df61aec07c86e110a604a44394355803a1ae435d86a50df21b843128745028e0d52312cf0b0e110d5635d86e10d7207ec40b87450e46204a160c2c10c4a0d523a3c3f504790d7e1af87948e871d1c3c9470981621d0a2dcc5b910ea0b7c42e468d8e12122c34680c513fa2c9234fc69f05ba1f22386c6af0e9a2dc44fe8b288c1b18344a246fb8e1a1bfc37d8f168e6f1cdc609475f906e20d478c87e08dd70b7c16e86ea880715f42018b8f04de2f2a3adcce713fa314a3aacb41018a2eca3a6c0c5173e2f9c7bb8be08e931f6c3e281850f8d1d1e3ed87a10d661f12387c7c30fa61f143e687d70f8e1f6429d85c509661c3a3a1c74312291d164108129101d1d0e09488fc8e83171c292473f860a119c1ef80fa8e7b2d344fe8b208e6f2c640628b8e8e6300cc01e8b0c8a070024281455b84de156c62f466392260aba2d1c27b0cc50df611785a2855b0ab41be472f93fa1332396c9fd1a611cae3318c708e532e54392c9fd177d1c8615a871d83d6081a383c5a902a51c1612782d28c6718cc79a4227844e2af206fcf831cd6037c15446ef840e0ad2235c46b040d1b466658b691b2e33d43688da88ddb0fd42c746af98d627f469a46259cce247a21cc7090872325c6278c8f164a2af411386ee8873219c21c862484d709ac19886770d0237d42fc87070d5e1dc204dcbc90e0a00e45e487050dde1a042fc809b1eb21bb234ec69d07391bae37587ee8b47248c43085a30f9d1c3623f85c10b96251a385c70b012d1bae43a88691e3221c202ec05d02060602312c1d513fa18946cc8cc90fce2d92136c26d13fa1c12096c5a1025903ee2cf80fa8d171a2c37542d985d20b62385c0db09791c265cc89fd17a9) (q (ReplayFast.packedGroup 6 0xa8e21f8eb7113509b60388350845f35441388d0c83e707cc2638800844b098c13280170c3d088e1ab8429019d086615c82191b7a10ec6dd421988660892008c2230432004454686df087a36ba008cb3116d62cf45b684570021086610c8d9a844b10d46df42239a4a2d2c36f8d2a843710ec4c542199b322d9466482a319e103b62cf85a71dda0e6c2c3408b81da022c1df834c83ff1254637843318d907de7898e77044a152c1e041f3996631141398d6c837306e41d74169837205a40d987ca838f275444541ad9a7609c468341a7997609c4661419b8e9210843f941979a5235341388d0a82d306e41d78818829b1704200413b96962d541388b46826f028c1aa4121961e1cb45aa40e9830e1ef2071c00105760c2c04b403981d200e42be85710aee15fc22380e3065e14141cc8121026e0abc184813b040e397c0a6853f0335053624b8181035608bc1be826c82770c2402f4137824203a41cc80390a0a15f42bb857f088e125c1828e5306420da40c8822f00be0c9c0cb412181d200e42bb832f02420abc1848564824300040748399071a00e4282857d0ae215dc2bf844701c60cbc18282ab1ca60c8404b8369031a146c6fe842308ba0ef44cf8de9002a005c11187dd1d1e04dc090813b029a0d4c0628afc829b1c3c3cc83cf0f6d04ee2be857f06b21b42090c57d0afe0b740908358826f15fc201812106c62f52090c2dd06a6061c10c8159079e069a074c0e9055e0c2401c80e300ba15ec090871d040e0a6c0f98361038e12f2090c0e301d20abc090803906ca11241018f7d1cbe0e7424b832f0c6213bc3ea835b088a093c15486ab0356142c18880f9026d0486074803905760c2c000832f00ba176415740e98276038c02e8317007215d472983690ba20d940ef82ab060a0cbc074820701b604841eb836b042608040868229095212ac1ad83bd09a61c5c2f886fb0eb61154194854e81d304ec01c8e5306d2038c02e85d106ca077c15583050892080c7be8de9002a005c086835b07e20e740c18377006a125c1d5810307860c6c07484af03ee04dc0d68157029a3b3c4e98169161d03a61ce83770756154c24b836106fe0edc0cb851b071206b40ab844f075203a4607413b8072038c02e85751ca60da42e8836503be0aac182855300020d84005813b06d20ab4109810d06d603cc000838f040e078c06d82010436163c1f880a903320d2421281ff109223cc1e788ec83ff069c10c83cf0fc620fc09881b703fd086640288b9066621120ffc5c708020f3c36087e3113a20f20d3c8df11d23c64401413b8002038c02e82d7092e074c22482031efa37a41bf86a7073a0edc00b802b06ee146c1d583890432113c1d481ad030e04ec0d381ff100a22e4199c3f3118507fe0d685c708021ae4120865503fe1c6414082b38d0e1fe20ffc1ad01f2055c3fb8601100d03a619980e90cee10dc22086831a023d1c6e041a78e6e1d5407c834082770eac0c3835f0c9604ec27f80e8830f061c47b413b9756031459940e9867219f435883d50b8e100435c86bb0a521a9437083470252229c07488a08073152448f836906b60d9409d81ff01c6081c0f182b301c607fc1e383e10e2e174c02e82af1ba60be40b6829b0e3a1f040a481c7034e19b4266803906721a042fc8518835313f40d443e18e0a0e721e3c0e304d711ac15d41ff889207fc7be88dd073a093c3f5805c832b24c4479413b8a92038c15583e101e60f1c02e8319060a0d941ad83691206125c197838f0a36081c24181e302760654395828d09fa0c6a0cac207062e0aac1828167032a0164383413b860a0004146821b012e1c341358ddf02763962135c2d705ee3ad413588271086182444881b3023d0f861e380e305560d941b483d7873a060c15643c781c6017418c82ab060a240c2a484490a36120a1e1cb8b178e09dc5dc43bd885e036c10343af83760ef219dc32f00520cec053435986b21cdc201826f018a2d621d5c7b50f7a1e3424087b886bf086c59a80c517590b763d782dd0f31086e3d687bd0f1a18e43dc41a99a8235341d58d468337111404b410384363532071c369056a066c2e881030aea12ac254832f0562038c20a41038ba2394c1828497065e0c8402e81a90afa0ac41cc85650205066e15a819b01c7000424b80e2833715240cd8319075d066e1e3830506ca0d6c2a48903065e0f0c18b83d70562377c1bf86530536066c1af817a87af0bdc75a82d7092e20c444289e711150f1e24b871b01c50f0e2a483af923e0172156c2ad05a617cc24280c513fa11620a1c3dd0285040e117810286c72c0c5ed8ba9086e26ea1accb69018a2f621a4c36506b60f0a19dc59701e10c9e1978546860f0f8430e42d9860a119a11cc48d04710b060e88326804f0cac0134179860e05e2110c59f04410a8e26383d6853300cc1a3428d878e202a136c85f10da1a2c432426b867621bc43a83cd10d5091646a89e111f1086e60982771a1508661a9819683ef2114391884683eb0f9444a41a587ca10020cbc845108e1d8c41d417f915e1efc12588f8826f1e343ff880705822012081c8370bf620e2071c8870fe222142f1887e813716c4478408f914a248c454405d86d20d9402e808f01c60ac40bf83051d7e125c197835b013603cc109826b095604b40ef85d10b121994086852b03ee) (ReplayFast.packedGroup 6 0x20bc1114073807223641f6828f05de0db473b8e53055e059c0b682d70c2202dc079803700e63b8c6fb841d047e033c15d82a9020e026a039c3710f8201cc04380ba816f1a640fc40378546010405b8e53006e27941518a21029231846918bbb19c6110c0378174806f0a8c5108e53006e0bbc0924037806e0a8c5108e530292043403489e50e2e2eec0bac1271a2902de01c8037806e394c15a403791b20a8c1478a210aa6052417780b706a631846918d21177600dc221818719c639dc68c83591bf502de72982a3051e0bbc0ba82cb0292184451082cd0f1214b41b680b705590b362c7852d01650b2e0ba83b285270b4c14984f48547394c4f282a2858f1c4408842a39ca60a8c17783eb056a0b16228855c8547236475f81411ca62792147c17106bd05862e3878d036e0424288828f05461ae444a83cb058a1efc72980c701f2047c0b0860709ee195c0ef88ab0c990b1644a83cb05121c541e680c70f6e05140c287ae8547171c0db800e851f1ec42e381b7001e1ae420b42859c0e3d120adc15b024d09c621e85030ea104e609c82eb02f909862078261009209cc14c426184ea1a3a110c4150442116c3f6852f04c20b52137c29309c5097607c819281c7038c216423581c608d211ec0e3058908be07182c68443038c38540e781c6039a0f4c0e30725077607183b68387038c22f413b81c604ea0a9c0e302a5016607180588017038c00541b981c6077203fc0e300fd068607181a0833b038c0ce409781c6025a039c0e300e506b632783b280bf038c02f41a984de09c402441a79c8615a20d1c0db0415065e2508a8c832730c458a8193186a303410a8c32832700e46134187806e10fc17e40e381c63cc452941738a221d02071c5ad0b4a16cc18280e282d7070c15a40638e661a042f786770c5e115c0278e2d157a1b5478d874d00c500965a48d151a2e009468f40a1887e0282042c1a3010905a60dc8168804f0cf4013416588660a3a0b1ce35062904ee2d78220826f0b5c2ad40ef8e420aba024cb1f01de312c0248c18820b013c019843d0e66115c33b8993151a0474209862f098a06cc31b8abc81df00e4617405b886e016a050c07111360a1423982cb07a20a8a024c0491891016e2818a8c8093085461f40418082012401189b4809300441cc832f02c60d54077816502d601647bc805b0b42012202dc0ef0082058c197835502ca05ac02c8399072e0da47bc860b002203cc103858d039e1c6c00f88990bda227a024c049040e058c7bc8e9905690126104831f0249007e31f82fb05b9004619780411dc6106c00884a70102155402d813700920fd40148f0f003d01260088101094d0046020838f1cc20dd40b881a905ca3b9479c816b1dc6107421880f306e60c846ed85bb002204ec0c981a7045e06b402784570e662a3401986770d0219e431785ef0bb607a403284690a2204240d98105023d00461ba8171008206a47308373059a08f47728f3902e616340bf801105be228c05088c480230dd40b9817102d639840d4823d0642182c020837301de05941c7825d00e63b9479c858d02fe167435f82cd1dc610746ed82e5022e01240088187032d0976730837502e206a411e8ee51e7205cc2c6817f02d6182c190859d0d7e01041b982cd05ca3b8c20d832f00fa00a41ab804904ba00440c3c18706c613f40dd83cd057e237a11ec23d05cb080c73941a986ea040409b804106ea39841018747071e3b9479c817302e2163477184310576064c4608f7506ba0ddc1728309035223321bbc2bb0cb104de1ba8e6104160cbc077816502d6016409b4375866e39aa1b9c2ab1ce6084c7c182ab0b160a821b1c3a7049624621b0c6770c5e1a121afc1730b190c2e3998d38832734ac6968d2f19ca34946938cbd0662115c0c94197832e365c6d48b691b56085601982148327008433b40ef812203bc0c9830b060a257c15d8a6f149a09c452b41939dca064a11ccd07181e09dc69d4085810a08e21acc0711e6d0b3609c84f105990b865598977160a3cb41b98f6a8533356401c8d671aea35cc5af80331a2208562638433053210244fc409f80de18f42fa86db042a027c170897286a717444f24141896a0504275435184060ad21a4c82306d90cae252812e8197032c32d816883f3167c0fc40898c9e022200fc2af003e0ad2044c08902f502ce6908bbb01663452165c0370d8e253a11cc2cb0472025a17ecf351dd625ca0dac1831e2638f2010c32b004104c617e824d0f1a1ecc3d687b70f5e04240da83f70262183a063c0c70fc50d0627b8520818f212442288470f3220c409786c10ce6031c4208341069215bc41e4349908a20c44238799025e1b0433980c710821aec2fe86b50c8206dc144851310760d4c1a484b31caa1bcc05686d700c22af431980ca869b06dc2878536869320ec1a98e14868f06d428789c086830aac1ba87e284c7098c132802307b50516175814486670d0c2ff429780021bb42964235812e0a5c005405b846a016a116c8f10cd6234204dc76b045a026a193c5c7064d0ca61cb836c864f172c47b421b88e6086a18dc845100a23cc35988b88623149c157422d862208b446743118b9a0e2a184c42711a50bee2b182fb1aa50b766a585611a9909766d48dad199636ac6cf8da5098e097215cc45703d10ab61f182a70b09)))) (q (q (ReplayFast.packedGroup 6 0x2942cb802902fa0c640058299038626f40f98089079a163c476819f01b5011e197817b0c2e06040238203026504c619780150d9a185a040c00101720cbc2d483550b1e020401c808d06d904b619782eb04220d5402a40bb80ae0a3409687f9117206dc19583c90a6e131c06385930176159c16f83cb079a22c40a288b6825b0a34288812d0262195c1294131900a06543268257096e0c6a096c51102c20074583874082570a3427e87bd11e622f440481bb02561ae412081fb11ca0af438c412b91e616fc2004085810a11ea076c01b0489021604280190489032609587ac810b1d9c27e8085037a1ed412688e2810b1ec40dd807280a71d5c40340198032006c3b38327018e069436086730cba232c3fe80f90dfd006619780030ba2006401c805303de080c22683b480a7174400080190072267c11f8243075a021200cc5d1000600040ce80530afe111c190899f032207bc00c40538002000c05c85d10556006c0298321133e0644101858f01920cdc3ee85df09220f9c77640c98002174419081910b1e000c4cf81ef01920cbc10e83828193000c00085d1133e07bc190818f031a0cbc1c185d10836150406480971cae03b41c880470809014e2c0800100a60bb42e8819d00060aac09681ad0846146a096c003000217440ce82ab0002014c001823f03de146a095c8b3049a22ea092c2930c25044e09f87768223089c3994107865a1382073c4d5069d03262068f3b0a56004c0e540c1807e1cc201dc03d0076079205bc23d01cd01c62b585c880b7302c0388b8d18522c4c062805b185501c66148369185a2c4c6058215185501560df813880071c6c4f28001000621ec038888b0a8a0152038c7a7110a06ec44484fd022501562e885df05da025c4cf8963053e0ac2001c8870f4e22140dd888913ca0bfc08381110b2a14d4299853b0a72222c441801b0ba2031c09588810006125c389834107c5000e30c86bb0bfa1ad434886c103761cd439c85c502de118c230862110fe17a40578ebb0d1202dc060828b00aa000c03880650191044608382ff110e1e9c44286190d6a22242e280a30982130c28041079112143c44040db870e0cea05dc14d0b82069a01bc1610f5900c63b487bc804700c40d740179ba61bba009c4e90afe008c00b86cf002a004c2c0811106da006c01b80db08963bec0e0871f09d214342bc857303a204ec02981e90442041c10580bb0479036e2bf811100460e64023403789d2099c00b857f00471604088836d09d214342bc8573006e3cec13381b50586008c4ab8357084605e201bc1110b020db4274850d0af215cc00d838d006e37f406d82690046255c11a84f703c208240cd8113910a179444440db8b020444274850d071a37f41a4836d006e15e400d82ed04be070406d822f047a021c4ab40db83c2082414b8112806f15e42b981d101b60a7c01b41118a0e13a400d8111066e099c20582ed05861fa4048850d03a20d741bd80530a7e04940968131040904b614e812c82630a54096c1c10371049616b88870f4e21f4189887e82270b5c2ee4111803613a419b8268821f27f4637410d9bca1862083c32f0a5d03f61f8855880c70fc403140fb87e20c0205fc3f1017d03c61f886c2819f0fc40c540b787e21852054c3f10d89028e1f8862280a715e42b980968037014c00d8e5302d213dc05181630ce21af420b83090ed60d1c47040a382d213dc039c8cf0b6a234a029c0530eca394c00d847b02d213dc15f87b505a2238a029ce53003611ec0b484f70b6a233a01bc1e90705006e1f6807300a600dc05b82c700e6014c72982bb00360b4a01bc01b00e6014c729858d05de0aec01b871105a500de039839c803701cc029801b1ca6028c01b858d05de089415d855c806f014c051801b006e02a42bd85751df2004c0d18201041502a603984491cbe0602051c07300a6028c05480b79cf20bbc7588180815301cc051844900363ce477c86ab002e044438882a5039a145c24380a8814701cc00d858d1d1a0bbc0518e5f083a010c16382a50542044c041839d015309541c440a38d561144152407380a6006c7298149057601cc2c6828f05de028c10f80b28147394c00d805305761e2204dc2c1054101ce00d815f006d014e1f6801b006e01cc2d08611097204b4029809b01fa16440f580891efa081204dc3ed00e61684029801b0c2200dc051800101360812051c01b00e6000401b81ed04760fb42d08053025a054c162409b9efa08942ae4073813601ca029c54500a5026e1f6801b006e043c0f58e8d01f60bbc1bf4073813601cc17780a302e20fb4197836d1cee16a42c740a39ca6026c03982ef05ae006c1f6803701460e7438882611bd2397c1b68e77011627442c740a388361074132844d03ae06b42c786ed015206640cf80f10aba0e1c23d822d0262233c459856f0ff9026e03982ef07da00dc1bf81ef06de00dc03982ef06fe07b419785a902a501ce1f6805980ba163200dc07305de0164388801b0221016602c801b05a6016401b8e5304d501ce01c88d880b300e446c82ef07da3a3401b82030036394c02c86ab055e0b1c15440598072236417783ed1d1a00dc00d832f1ca6010c02c80a306210166101839d0e223e4200dc03907da394c15788d902ce05b417780b7051e0cbc1b680730026006c02c838f0dee) (q (ReplayFast.packedGroup 6 0x9fc63780931a1e0ec466081c5009e0fec55e8e2d00da3c6c1448229015a2f1408d80c3009603ec2ea807719d5024e60b806504ee354a032c4f7094234e460b8e9f0d0217bc33b862f00ce0c945a9802f14d2026463780931982071402783fb01762af4716806d00ca17141448511045202b45e281190236030c292804b0baa1bf46758077019d024e690809918de13dc1018092813327f469c406796a6019c63780bd0099019e69080d50406019c7308bc480cf2d4c2508d39182e2a340338009013103562508d3916a626bc66040c381aa034c6a281831a1d02f6315867f061501b622b80bd018600b402781c514d2128469c832509f61b9c4c9811d0b8a19dc3178abd03ce042409486e30dd207ec067864d01b201b2076c5f711a9033613f805a80e301c402e8b62812f0b0c131821f0a2a076c28980a480e32d840668b4880c700cc031405f821a196a02ec03900ba0834089405d822601c401c805f00e2044c02e85831efa15ec076800103ba15d404b8039034603fc28d40ed80e20d942248113007201742bd85751efa0e740d180ed1efe1572076c071070a12a4076405f82da017c105407188ca1524089803900ba0d6c1b2820d08923df46f488dd00e20e72089cebf000600e43c440e58aa6052417b40cb83fa044a060c5bd0a1e032c0a3403b80f60392011c0c1004600ea087c10f1a7104ae197812a822f0cbc09e40ff865e1112014c32f005103b6197842e81cf00f407f86030cfa25347268d4e816f0c9423e40a788121dba049cc6f1df6354a03fc12f0d7617f4049407d892608ca021c0431cbe107400c8e610992029c19b84a700fa01fc11981c1016d01fe053833708160c5c155811700fd01a66608cc30abe32fa010cd4f1aa2157c6a440199cbe107420d84191e7200443f4805b003201d41b3835d02ce02d403480e71b02361c01e86d30cee37d434180ed19de1b9401082290456006c746895d198e102c0a1820081db010c3a980ed094d039e0668d7f0436361205acd91019a363a034c5531e72006403a836700860d740b3801100b6157c6c08d87007a1b4c33b8df50d060084677817104ee355a010c6e51e8e08a40b040198022016c72f841b1e72010c3f48d211a46345401e80190ea6338c03480831a32393433b867d0cf21a0c36485db1e8e0ea401083670c8d008668a83251a3e05943808461069e008426c8d1b1efe340a034cd2300b605dc175827708a2340a00ccd15064a00443f48d231e72348468f805b0432010c5a486e704ee19dc33e86791a061b242ed817119c611d400c81770c8e3474380849d08c213e41a740199e72348402180110fd2029415b8d1500b6348c5a482771a0605c4671847504321b9c33c85db0cfa1b2433b86831bea398410581e3007a0c9468f82f9014e020c2a98069003205943808217098a147423080e7016903a60bf84fd01d1050e2e881430d2505d626d84dd014502c65b58d79007236bc0ba8bdb016236620bacd2b018a09c46cc40b186d236bc21e81791b6205d470980b082f31fa44fe8c9682eb0d9c1ae83691b5236847bd8dae8163272470680b1192d05c628a8de882df203407c884c81d70a54075415382a6016a0b6c5050a91059e6c48d1d098e362a0b1c5cd0faa234a0b0c0bf02fe0f34350415f85560a320acc5ff0eea393a0a9cbbb1a3a055c0594145817e1a84074863504961fdc2b788a08287006c19b86ce80af002c02b82ba8107020c496403b80762fe209fcb1704e62d5a09dc0f900b504e60ab82fc826706ec1a541159d6a3af4179410b85d20972078c003161e2d1c13b827316aa3bec59040db8962172c40a40cd898e01d205fc0bf11f203c447840bf87ce23dc40388f111c6171c0db810b1e2e0afc25d848080ab0fa402a4093819a3b1203ac8f1100e036c03a80bf018e006c47c8003065e39cc0df8e0311ee0b5c175859f0b3a057446283cd030a23ac45d852302860c1c08a8933005101d6001809300ea234205fc7bb100e036c09983d311f2238c08580f902720f2c0d888f7064e3dbc05f84f703be231209cc13307a623e400182d70126234403a8962826718b40a488f703ea1ae4120870281b72344049c093061a04cc06383cf11d604e400583cb045a036c0ac8f13071e016a09cc30d057504ce00d88f901e323dc403834d11c5024e33a80931455036e186874f118a006c16d88f8812719d400d80da804f0f741f38883018e22140d883cb1116009c75c86ad0bd5009e063888b0f4e221400180270c3621fa013c3cb110a06c42e083fd0d6a1ab41dd86bb0dc21a443d388810e6a000c04a8093110e21fc34484cf068a126c01340cb8df203c2047c5d1055900760b486310612023c05680cb0bfa1aec337801d134e233a098c27d181104b60d48550825700a40f681ce816f02dc13340db85c6031a01fc033007e2c8205dc0331325008e01f802281732794324402786f2009a058c0110325029617a801b05e502266908b491a2a346423986ca810b067c203407b80f60114001820d01de0aea040c085057501ee0018045041a015e0058003055600de07480570d4200dc12587f7008f02c445040199a3201ec671400b800602141558019051a015c09580bb11e6202400583b9018d002e00182ab117a000405c832f037e0fa409688c704b2020409880470072) (ReplayFast.packedGroup 6 0xdb2002c05b0003001c002800300020aac01b80050006002c0004007801a001c000c00104190036000800501e603bc068825103123c64123400780060012000c00d07320044002807b14423df40038329003e0404000800f0042021c046858f01d202d2010c001005204ac0f88144803f3df41cb801106520034771841b000a0e64007838f00f639ac109836b01c20d5c78983c505ee169c2ce831d013601b4029400d80ae0012003c20b144100161cb801f000a01741cc8646800b0e3c00f8071003e345c02e804b001a0084008801f094200ac25f84c514a22eec68a8d1b0112009439986cb06860e7c33b868108e211d4003869b0bf202a46718b050cd202342ff80048057128c36e86d90cfe176c01989771a61007e010800d072e0e3c01683990072012c0158455017e0e6401c804b006a0044079801f1a9a34d427e8412805b010401083970072012c008800d01e600b401f836d00b20d0c03287db127220ac0d9856d0bfd019606d878d0dfe1f4202cc82d12861bfc49d403f88fe13144a3402d808200e4025800d005a131449b402d808203cc40f89350dfe24ba00fc039009612fc26284990072007c16b804b006a12840e9855f0aae34ec5e38a6d1a8e0a1c082865100d2028c0ba83b108a602dc0e4829880431e24006839701e600e41cc8065009607fc63889f11d422c846328c67007e0cc4365845500a219dc34086790cce1044238847308de001c2f785db098a3a6c795851d0dbe0b8408e80a3074206cc091400d8be22d441cb8d4914ca03cc0e98011178634dc0168d1f00720e641c7804b043200846a88d431c9a38a433384d70cee19f4238846f0d361b241d185c501fa134428786e31e4e0e0432a800d02b60a0201dc1bb096220542cd828504d9007601d80bf018e01742a980b90416078c02c81eb12ba00740258d15011218c404a8e29092611d4671405980b211ec02987670c72032202cc0c700ba154c044805901060f9c167406d817e058c06380f91d9e04d478b88ce80d7092c25986451df9019e05785cb02b23abc0994063833e03aa02cc169013a0c22019c335067200cc580404f84060542024c20306c2300a022ce8b033a139c0fb89568087016c020c399001d00f600c8e72806b2d542af8b4e805734fc2af8d3c801f0f9c02e8e8d007a00d400d800f13b601041948043008a0294157802b1bee037a015c08100360dac02e80170055011600d821300ba023a021c05d07ce003c4ed8041065200d400d80430ba2161410982a68087003c4ed801b00ba0104194803500763b8c20d821306ad00ee10680b8801f0e3c01e801b001e0114021833709ea098401d84f30d9d003e01a8f7f00ae00f400d82d30086003a022c38f00ba27bc1f38611006a006c7bf8261001e00ec2e8808f03420fba015c8230096154c49487fb022e11b401580451c52133201ec05d116900d61ef805900ba00f41f185d10092020401a404987c6174401e801b009200ee02980c7007604ea024c03d006b0e3c01a403d8a860f7c78983c5014a06342e8832300720f8a01ac54307be006c01a804900ba0f8c2c686111d1a174408a8097059200f2024c2d302823c8c065403587be01740248d3500120f7c1d4801b0aa60e74247823900ba012c388824f04320adc0418035009e2efa024c3df0b1a0f8c2e880a51e260e1c1c2800908f2060c1448067009610ec15b801b03560ea42a98331009219f435883d90096002421d83310cee18bc14480630a9a049455e812080c7095c0218e2b17162f0c54b814b1602018c5d340679a3a2a5c6a48b4f197e044469a400f8036154c01a805d0432012c00488b507ce276c4f7808b0c223a3400783a905b2029415b803d03063c8c1448e2b06a2019c0278c131a9232fc69a80f71a79019e5df8ba7160204445e1404f8092303c09c8ce68093175c2158c06807b1574119807d055e0d440428242801f012c00483491efe08e41e1810308ee01b460340098e5634ec6a88437009200f4192800f0e96019c69780390762095c0258cc3038a00241ae8b551a82013c3938197023a19dc0d980f50baa01e40314009809635440248d3b007a115c21b8bc7066a055419f83fb0cee19ec09384bf0c5e027c004800d00d61a8c15c82310c861d14073400f80ee026412b800f05ae1cac0e98d3b1aa210dc024803d00de398400c820316aa330c14183fb022218ec78d406f99da11d469d803d178e024c0378e291eca049c299815710c637747344099801e33b402482991a4600e402584751a76354421b803d01322f1c049806f1c520adc072812681330124691872b16aa00e4025800f19da34ec6a88437064a037466184571d3e044433b825b069d024e69d85d7178d003e3958049012e0a640698d23041e34ec6a88437009200f4192803900962d540498cc3038a013c74f899307f626bc08e8677097e13140d9862f0baa044471680ab001e190c11840938e56080c0a881d907620a6c042823702d501de02e804a80db09dc67040678aa204b4098829880cb00e4020872500ca012c44d86290db609ec27b81d313fa133469283970d5e25a40508ce71e4634ca032c1d307321caa025cb530096043c6908df71982012c0878011178a353c69c84a100da26ba025cd4f00ce128469c83251a42305c5a9802f1d3e19dc31780651aa6))) (q (ReplayFast.packedGroup 5 0x202445e88db118e042432f8ef709be3c5c017803a801302fc2df8805117223cc00481b30d2900260018805032a03e402a80c6800f000c05f800100ba08340038023001206ec0a686b90df201c400a80c5002e031c01e802c802f0f241dc8808802b02fc000805b00e200bc004805d0096345424d8d1f067219e42ed80251a2e035c55940098006201402d80f9018e39cc1758194800f02fc2df824b0966002c01581e30de6190c37c88f309fa3b440124005800623d400882f1018d000e00680030102000c03a802700a6082c00f800501f2031c00d807102361d9c018847b05a203b2001c003000e112c6f4801500320abc3f480010072012c3b5839506da002400d80c701f200a2004c5d30a12166401984e5008a0922003c00100120c2427e800f0cb1000e00c80010072012c05f85f113e6081c39e80030df612fc0f18051002e001c01081370dbe05a418780728033000400e820d020e052402e80190fd2398c1ca82910692054a00cc74b0aba025c00c80b28067000432c83950302031c08582e6803b006c00e402193e609dc010402d90362f4a015c20b001900a65878c151716303c0248334800f03bc003402784520aea011c513000d000e0018c648043000c62f401f83d6001a009c2830007004c01083990006007a009c0210006004c0e9802301e20134315867f0e6613b2010c1d3041a009c1cc802113fa004c6b182751b79009e010801313fa16aa011c01303a6147a010c0010041007e009801e804300e401081d300461a5c31385db0c5619fc009873309da0fe426380a712a900864fe813f002700040e98023004200e4009876103aa189c4fe85db004e09e46078c39187a1ea461d402783a602c42458d9b0f52364a010c0130002016c13c86048027000401080270052003418b80630632004c2cc84e90a1a074c10382ab04de053c071402983a6005a013c1d3041a0032010c1d30042015c1d2402193fa03346c1401f83a61cba006c885017e1e9c0068021079a000c2df801f0fe2108443f80af111201fc02f8061007500863f880b9001a007c063802110f6222416f815c8043000402a400d801a222a00fc7a7029201740068885004e071c05f800300ce21fa006c88500361fc406380f911123c64440400b8c321af403540079152002c00388ad0b8e0034406801b02de1bfc4824007803e006c429830d01a2243c3d5805d05c6001c483401f8f56007c1688810803f173c09782d10d82006c339865d10a1004607c8004801b0034005c00b115d003643b87f70036031c07c80050556011a005c8ad09fa1fdc37a88a6800f392c35483130ce20f2c04886690666) (q (ReplayFast.packedGroup 3 0x1ef401882ab00460c0c2598011018e000400d80550f7e1ebc29980c10f69001600680bf0006001c00282ab001618640af86b90df2003c40487f9001205ca007c0bf00060014003800b02be006c06386190d72090402b81bb0556000407c89f3023e013c60885e71805002e00180bf000a0aac003880511ea23cc45c81b30036171406380f90c6e002627b800e800b02fc0018007000a186400586b900461954146801b12c60bb402180c705ae003c07c84f70566004a002c0051009001e0018001000e015c15580090376053400b86b9018e1be402a801509fa05cc29e4015817e06ec0a686bb0bfa1ad433080170b7e) (ReplayFast.packedGroup 0 0x50f4e02fc00180050f1a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23455 : (runProg 6 (evenMask 217) (s23455,get4 s23455 0) p23455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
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
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h26 h28 h86 h88 h90 h100 h102 h104 h106 h108 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23455 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R Z4946 u22 22) u76 76) u86 86) u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z969,(R Z6194 u98 98),Z969,Z969⟩,⟨(R (R Z2479 u40 40) u44 44),Z7052,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3399⟩,⟨⟨(R u65 Z226 65),(R (R (R (R Z5202 u20 20) u22 22) u86 86) u107 107),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u26 Z1309 26) u28 28),(R Z6440 u116 116),(R (R u26 Z1309 26) u28 28),(R (R u26 Z1309 26) u28 28)⟩,⟨Z2724,Z7225,Z2724,Z2724⟩,Z3641⟩,⟨⟨(R u106 Z492 106),(R Z5450 u112 112),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6717 u68 68) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u26 Z2983 26),(R Z7487 u116 116),(R u26 Z2983 26),(R u26 Z2983 26)⟩,Z3866⟩,⟨⟨Z722,(R Z5988 u68 68),Z722,Z722⟩,⟨(R Z2107 u42 42),(R Z6880 u68 68),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3222,(R (R Z7650 u28 28) u98 98),Z3222,Z3222⟩,Z4708⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z5044 u76 76) u107 107) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1071 u86 86),(R Z6240 u88 88),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u113 Z2529 113),(R Z7098 u99 99),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3465⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z5314 u22 22) u86 86),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1388,(R Z6494 u98 98),Z1388,Z1388⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7255 u98 98),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3706⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z5702 u112 112) u120 120),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R Z1656 u88 88),(R (R Z6750 u68 68) u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z3092 u44 44),(R (R Z7510 u28 28) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4052 u76 76)⟩,⟨⟨(R u79 Z753 79),Z6035,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2204,(R Z6914 u116 116),Z2204,Z2204⟩,⟨(R u127 Z3250 127),(R Z7709 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R (R Z4764 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5077 u22 22) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1179 u88 88),(R Z6312 u98 98),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2549 49),(R Z7144 u99 99),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3536⟩,⟨⟨Z359,(R (R Z5352 u22 22) u86 86),Z359,Z359⟩,⟨Z1471,(R (R Z6558 u98 98) u116 116),Z1471,Z1471⟩,⟨Z2863,(R Z7318 u88 88),Z2863,Z2863⟩,Z3764⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5869 u112 112) u120 120) u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1789 u36 36),(R Z6789 u68 68),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z3152 127),(R Z7545 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4268 u22 22) u86 86)⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R Z6090 u116 116),(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨Z2342,(R Z6955 u88 88),Z2342,Z2342⟩,⟨(R u63 Z3267 63),(R Z7816 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩,(R (R Z4807 u72 72) u107 107)⟩⟩,⟨⟨⟨Z152,(R Z5145 u120 120),Z152,Z152⟩,⟨Z1274,(R Z6380 u88 88),Z1274,Z1274⟩,⟨Z2652,(R (R Z7203 u28 28) u88 88),Z2652,Z2652⟩,Z3589⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z5404 u22 22) u86 86) u107 107) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1510,Z6628,Z1510,Z1510⟩,⟨(R u49 Z2932 49),(R Z7398 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3823⟩,⟨⟨Z695,(R Z5942 u116 116),Z695,Z695⟩,⟨(R u102 Z1959 102),(R (R (R Z6826 u28 28) u68 68) u116 116),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z3195,(R Z7593 u98 98),Z3195,Z3195⟩,(R (R (R Z4308 u22 22) u86 86) u124 124)⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z6140,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u106 Z2381 106),(R Z6997 u98 98),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3325,(R (R Z4904 u20 20) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R (R (R Z4950 u22 22) u76 76) u86 86) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1020 u68 68) u116 116),Z6204,(R (R Z1020 u68 68) u116 116),(R (R Z1020 u68 68) u116 116)⟩,⟨(R u49 Z2514 49),(R Z7082 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3433⟩,⟨⟨(R u65 Z237 65),(R (R (R (R Z5206 u20 20) u22 22) u86 86) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1341,(R (R Z6454 u28 28) u98 98),Z1341,Z1341⟩,⟨(R u113 Z2733 113),(R (R Z7235 u28 28) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3661⟩,⟨⟨(R u15 Z518 15),(R (R Z5496 u107 107) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6728 u68 68) u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z7493 u88 88),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,Z3874⟩,⟨⟨(R u15 Z735 15),(R (R Z5996 u68 68) u99 99),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2135 u107 107),Z6884,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3226,(R (R Z7682 u28 28) u116 116),Z3226,Z3226⟩,(R Z4732 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1129,(R Z6256 u98 98),Z1129,Z1129⟩,⟨(R u113 Z2534 113),(R (R Z7108 u28 28) u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3491⟩,⟨⟨Z300,(R (R (R Z5323 u22 22) u86 86) u112 112),Z300,Z300⟩,⟨Z1393,Z6512,Z1393,Z1393⟩,⟨(R u102 Z2787 102),Z7268,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3722⟩,⟨⟨(R u15 Z620 15),(R (R Z5747 u112 112) u120 120),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6760 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z7518 u88 88),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,(R Z4121 u20 20)⟩,⟨⟨Z758,(R Z6046 u88 88),Z758,Z758⟩,⟨Z2295,Z6921,Z2295,Z2295⟩,⟨(R u127 Z3254 127),(R Z7727 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R (R (R Z4780 u20 20) u72 72) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5086 u22 22) u86 86) u124 124),Z88,Z88⟩,⟨Z1191,Z6344,Z1191,Z1191⟩,⟨(R u113 Z2574 113),(R Z7171 u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3545⟩,⟨⟨(R Z375 u40 40),(R (R Z5362 u22 22) u86 86),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1481,(R Z6566 u98 98),Z1481,Z1481⟩,⟨Z2874,(R Z7343 u98 98),Z2874,Z2874⟩,Z3774⟩,⟨⟨Z671,(R Z5874 u68 68),Z671,Z671⟩,⟨Z1891,(R (R (R Z6794 u28 28) u68 68) u88 88),Z1891,Z1891⟩,⟨(R u127 Z3163 127),(R (R Z7561 u88 88) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4296 u22 22) u86 86)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6098,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2347,Z6960,Z2347,Z2347⟩,(R u63 Z3271 63),(R (R Z4853 u72 72) u107 107)⟩⟩,⟨⟨⟨Z194,(R Z5182 u107 107),Z194,Z194⟩,⟨(R Z1286 u90 90),(R Z6393 u88 88),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z7207 u88 88),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3613⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5408 u22 22) u86 86) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1519 26),Z6672,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2947 113),(R Z7403 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3831⟩,⟨⟨Z705,(R Z5958 u68 68),Z705,Z705⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z6835 u68 68),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z3199,(R Z7604 u99 99),Z3199,Z3199⟩,(R Z4356 u112 112)⟩,⟨⟨(R Z941 u20 20),Z6164,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z7033,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,Z3351,(R (R Z4913 u76 76) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4963 u76 76) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1045 u22 22),(R Z6222 u116 116),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u49 Z2518 49),(R (R Z7086 u88 88) u99 99),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3445⟩,⟨⟨Z247,(R (R (R Z5299 u20 20) u107 107) u112 112),Z247,Z247⟩,⟨(R Z1366 u28 28),(R Z6464 u28 28),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2744 113),Z7240,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3680⟩,⟨⟨(R u15 Z531 15),(R Z5596 u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1629 u28 28),(R Z6735 u68 68),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u63 Z3025 63),(R Z7500 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3883⟩,⟨⟨(R u79 Z744 79),(R Z6016 u68 68),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u106 Z2168 106),(R Z6898 u116 116),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3233 63),(R Z7687 u28 28),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R (R Z4746 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5057 u20 20) u22 22) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1153,Z6280,Z1153,Z1153⟩,⟨Z2541,(R Z7118 u98 98),Z2541,Z2541⟩,Z3500⟩,⟨⟨(R u15 Z315 15),(R (R Z5340 u22 22) u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),Z6532,(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u63 Z2814 63),(R Z7287 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3746⟩,⟨⟨(R u15 Z634 15),(R (R Z5828 u103 103) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z6768 u68 68),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z3127 63),(R (R (R Z7522 u88 88) u98 98) u99 99),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4176 u112 112)⟩,⟨⟨(R u15 Z762 15),(R Z6056 u28 28),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2303,Z6931,Z2303,Z2303⟩,⟨(R u127 Z3258 127),(R Z7731 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R (R (R Z4788 u22 22) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5099 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1204 u20 20) u22 22),(R (R Z6353 u28 28) u88 88),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R u49 Z2595 49),Z7186,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3563⟩,⟨⟨(R u1 Z411 1),(R (R (R Z5370 u22 22) u86 86) u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1496,(R Z6588 u99 99),Z1496,Z1496⟩,⟨(R Z2884 u40 40),(R Z7360 u98 98),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3799⟩,⟨⟨Z684,(R Z5898 u88 88),Z684,Z684⟩,⟨(R Z1896 u38 38),(R (R (R Z6803 u68 68) u88 88) u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z3175,(R (R Z7565 u88 88) u116 116),Z3175,Z3175⟩,(R (R (R Z4300 u22 22) u86 86) u112 112)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6112,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2358,(R (R Z6979 u28 28) u116 116),Z2358,Z2358⟩,(R u127 Z3294 127),(R (R Z4893 u72 72) u107 107)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5189 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1295 26),(R Z6400 u88 88),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u49 Z2705 49),(R Z7214 u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3618⟩,⟨⟨Z455,(R (R (R (R Z5412 u22 22) u86 86) u112 112) u120 120),Z455,Z455⟩,⟨Z1542,(R Z6702 u116 116),Z1542,Z1542⟩,⟨(R u113 Z2956 113),(R Z7434 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3848⟩,⟨⟨Z714,(R Z5964 u68 68),Z714,Z714⟩,⟨Z1990,(R (R Z6844 u68 68) u98 98),Z1990,Z1990⟩,⟨Z3208,(R Z7630 u116 116),Z3208,Z3208⟩,Z4496⟩,⟨⟨Z951,(R Z6177 u88 88),Z951,Z951⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7039 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3372,(R (R (R (R Z4921 u20 20) u22 22) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5008 u76 76) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1063,Z6228,Z1063,Z1063⟩,⟨(R u113 Z2525 113),(R Z7094 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3456⟩,⟨⟨(R Z269 u38 38),(R (R Z5309 u20 20) u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1375,(R (R Z6484 u28 28) u116 116),Z1375,Z1375⟩,⟨Z2755,Z7246,Z2755,Z2755⟩,Z3688⟩,⟨⟨Z567,(R (R Z5647 u112 112) u120 120),Z567,Z567⟩,⟨Z1645,(R Z6744 u68 68),Z1645,Z1645⟩,⟨(R u127 Z3062 127),(R (R Z7504 u28 28) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R (R Z3985 u22 22) u72 72) u86 86)⟩,⟨⟨(R u79 Z748 79),(R Z6024 u68 68),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6906,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3241 63),(R (R Z7694 u98 98) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R (R (R Z4752 u22 22) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5070 u20 20) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1171,(R Z6296 u88 88),Z1171,Z1171⟩,⟨(R u49 Z2545 49),(R (R Z7128 u98 98) u99 99),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3517⟩,⟨⟨(R u79 Z343 79),(R (R (R Z5348 u22 22) u86 86) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1452,(R Z6540 u98 98),Z1452,Z1452⟩,⟨(R u127 Z2847 127),(R Z7291 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3760⟩,⟨⟨(R u79 Z647 79),(R (R Z5859 u107 107) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6777 u68 68),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u63 Z3139 63),(R (R Z7529 u88 88) u98 98),(R u63 Z3139 63),(R u63 Z3139 63)⟩,(R (R (R Z4191 u20 20) u22 22) u86 86)⟩,⟨⟨(R u15 Z766 15),(R Z6068 u99 99),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2315,(R Z6946 u88 88),Z2315,Z2315⟩,⟨(R u127 Z3263 127),(R Z7765 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R (R (R (R Z4795 u22 22) u72 72) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5134 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1236 26),(R (R Z6362 u88 88) u98 98),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u49 Z2610 49),Z7194,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3574⟩,⟨⟨(R u1 Z423 1),(R (R (R (R Z5394 u22 22) u86 86) u103 103) u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u26 Z1501 26),Z6608,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2921 49),Z7394,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3811⟩,⟨⟨Z690,(R Z5918 u99 99),Z690,Z690⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6814 u68 68),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z3188,(R Z7577 u28 28),Z3188,Z3188⟩,(R (R (R Z4304 u22 22) u86 86) u120 120)⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z6128,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6988,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3319,(R (R (R Z4899 u72 72) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R (R Z5195 u20 20) u22 22) u86 86),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u26 Z1305 26),(R Z6412 u98 98),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u49 Z2713 49),(R Z7218 u99 99),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3633⟩,⟨⟨(R u26 Z471 26),(R (R (R Z5416 u22 22) u86 86) u120 120),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6710,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u26 Z2969 26),(R Z7445 u98 98),(R u26 Z2969 26),(R u26 Z2969 26)⟩,Z3860⟩,⟨⟨Z718,(R (R Z5976 u68 68) u88 88),Z718,Z718⟩,⟨Z2095,(R (R Z6860 u68 68) u116 116),Z2095,Z2095⟩,⟨Z3216,(R (R Z7640 u28 28) u116 116),Z3216,Z3216⟩,(R (R Z4636 u103 103) u112 112)⟩,⟨⟨Z964,(R Z6186 u28 28),Z964,Z964⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7043 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3380,(R (R (R Z4939 u22 22) u76 76) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z998,(R Z6196 u98 98),Z998,Z998⟩,⟨(R u49 Z2509 49),(R Z7054 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3417⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5203 u20 20) u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u26 Z1310 26) u28 28),Z6444,(R (R u26 Z1310 26) u28 28),(R (R u26 Z1310 26) u28 28)⟩,⟨(R u113 Z2727 113),Z7226,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3642⟩,⟨⟨(R u106 Z503 106),(R Z5452 u124 124),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6720 u68 68),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2986 u42 42),(R (R Z7489 u28 28) u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3868⟩,⟨⟨Z723,(R (R Z5990 u68 68) u98 98),Z723,Z723⟩,⟨(R Z2108 u42 42),(R (R Z6881 u68 68) u116 116),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3223,(R (R Z7651 u28 28) u98 98),Z3223,Z3223⟩,(R (R Z4712 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5047 u76 76) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1072 u86 86),Z6244,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u113 Z2530 113),(R Z7104 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3467⟩,⟨⟨(R u102 Z282 102),(R (R Z5315 u22 22) u86 86),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1389,(R Z6496 u98 98),Z1389,Z1389⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7256 u98 98),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3716⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z5704 u112 112),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R Z1657 u88 88),(R Z6751 u68 68),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z3093 u28 28),(R (R Z7511 u28 28) u88 88),(R Z3093 u28 28),(R Z3093 u28 28)⟩,(R (R (R Z4058 u22 22) u76 76) u86 86)⟩,⟨⟨(R u79 Z754 79),Z6036,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2210 u44 44),Z6915,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3251 127),Z7711,(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R (R Z4766 u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5083 u22 22) u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1180 u88 88),(R Z6316 u99 99),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u49 Z2550 49),(R Z7167 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3539⟩,⟨⟨Z364,(R (R (R Z5359 u22 22) u86 86) u112 112),Z364,Z364⟩,⟨Z1478,(R (R Z6560 u98 98) u116 116),Z1478,Z1478⟩,⟨Z2866,(R Z7319 u88 88),Z2866,Z2866⟩,Z3765⟩,⟨⟨(R u79 Z659 79),(R (R Z5870 u112 112) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1871,(R (R Z6790 u68 68) u116 116),Z1871,Z1871⟩,⟨(R u127 Z3153 127),(R (R Z7554 u88 88) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4272 u22 22) u86 86)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6092 u116 116),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2343,(R (R Z6956 u88 88) u116 116),Z2343,Z2343⟩,⟨(R u63 Z3268 63),(R Z7850 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩,(R (R Z4809 u72 72) u112 112)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z5166 u103 103) u107 107),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1282 u90 90),(R Z6388 u88 88),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2658,(R Z7204 u88 88),Z2658,Z2658⟩,Z3591⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5405 u22 22) u86 86) u107 107) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1512 26),Z6660,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2940 113),(R (R Z7399 u28 28) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3828⟩,⟨⟨Z697,Z5946,Z697,Z697⟩,⟨(R u102 Z1960 102),(R (R Z6827 u28 28) u68 68),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z3196,(R (R Z7594 u98 98) u116 116),Z3196,Z3196⟩,(R (R Z4309 u22 22) u86 86)⟩,⟨⟨Z917,Z6148,Z917,Z917⟩,⟨(R u102 Z2382 102),(R (R Z6998 u98 98) u116 116),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3326,(R (R (R Z4905 u22 22) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z6212,(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R u49 Z2515 49),(R (R Z7083 u28 28) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3434⟩,⟨⟨(R u65 Z238 65),(R (R (R Z5207 u20 20) u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1362 u28 28),(R (R Z6456 u28 28) u98 98),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u113 Z2738 113),(R Z7236 u28 28),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3665⟩,⟨⟨(R u15 Z519 15),(R (R Z5504 u112 112) u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6729 u68 68),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z3019 63),(R Z7497 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3875⟩,⟨⟨(R u15 Z741 15),(R Z5998 u68 68),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z6887 u88 88),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3227,(R Z7683 u28 28),Z3227,Z3227⟩,(R (R Z4733 u72 72) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z5053 u76 76) u112 112),Z35,Z35⟩,⟨Z1130,(R Z6260 u99 99),Z1130,Z1130⟩,⟨(R u113 Z2535 113),(R (R Z7115 u28 28) u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3495⟩,⟨⟨(R u15 Z302 15),(R (R (R Z5324 u22 22) u86 86) u120 120),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1425,Z6520,Z1425,Z1425⟩,⟨(R u102 Z2796 102),(R Z7269 u116 116),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3724⟩,⟨⟨(R u15 Z621 15),(R (R Z5750 u120 120) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6761 u68 68) u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z3097 u28 28) u44 44),(R (R Z7519 u88 88) u116 116),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,(R (R Z4128 u22 22) u86 86)⟩,⟨⟨(R u15 Z759 15),(R Z6048 u88 88),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2300,(R Z6922 u98 98),Z2300,Z2300⟩,⟨(R u127 Z3255 127),Z7728,(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R (R (R Z4784 u22 22) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5087 u22 22) u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1192,Z6348,Z1192,Z1192⟩,⟨(R u113 Z2576 113),Z7172,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3546⟩,⟨⟨(R Z377 u40 40),(R (R (R Z5367 u22 22) u86 86) u107 107),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1482,(R Z6568 u98 98),Z1482,Z1482⟩,⟨Z2877,Z7349,Z2877,Z2877⟩,Z3793⟩,⟨⟨Z678,Z5882,Z678,Z678⟩,⟨(R Z1892 u38 38),(R (R Z6795 u68 68) u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z3164 127),(R Z7562 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R (R Z4297 u22 22) u86 86) u112 112)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6100,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2348,Z6967,Z2348,Z2348⟩,(R u63 Z3272 63),(R (R Z4855 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5185 u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1287,(R Z6396 u88 88),Z1287,Z1287⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z7211 u88 88),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3614⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5409 u22 22) u86 86) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1529,(R Z6692 u116 116),Z1529,Z1529⟩,⟨(R u113 Z2952 113),(R Z7409 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3832⟩,⟨⟨Z708,(R Z5960 u68 68),Z708,Z708⟩,⟨(R u102 Z1970 102),(R (R Z6836 u68 68) u116 116),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z3200,(R Z7627 u116 116),Z3200,Z3200⟩,Z4424⟩,⟨⟨Z948,Z6168,Z948,Z948⟩,⟨(R u106 Z2393 106),(R Z7034 u116 116),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3352,(R Z4916 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4990 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1046 u22 22),(R Z6223 u116 116),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u49 Z2520 49),(R Z7091 u88 88),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3451⟩,⟨⟨Z249,(R (R Z5302 u20 20) u107 107),Z249,Z249⟩,⟨Z1369,(R Z6472 u28 28),Z1369,Z1369⟩,⟨(R u113 Z2745 113),Z7242,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3683⟩,⟨⟨(R u79 Z550 79),(R (R Z5639 u107 107) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1630,(R (R Z6736 u28 28) u68 68),Z1630,Z1630⟩,⟨(R u63 Z3036 63),(R (R Z7501 u28 28) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3884⟩,⟨⟨(R u79 Z745 79),(R (R Z6018 u68 68) u116 116),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u106 Z2172 106),Z6902,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3237 63),(R (R Z7688 u98 98) u99 99),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R (R (R Z4747 u72 72) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5065 u20 20) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1154,(R Z6284 u116 116),Z1154,Z1154⟩,⟨(R u49 Z2542 49),(R Z7125 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3501⟩,⟨⟨(R u15 Z318 15),(R (R Z5341 u22 22) u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1445 u76 76) u124 124),(R (R Z6534 u98 98) u99 99),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u63 Z2815 63),Z7288,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3756⟩,⟨⟨Z643,(R (R Z5830 u103 103) u124 124),Z643,Z643⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z6769 u68 68) u98 98),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z3128 63),(R (R Z7523 u88 88) u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4185⟩,⟨⟨(R u15 Z763 15),Z6060,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2312,Z6942,Z2312,Z2312⟩,⟨(R u127 Z3259 127),(R (R Z7745 u98 98) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R (R (R (R Z4791 u22 22) u72 72) u86 86) u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5100 u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R Z6354 u28 28) u88 88),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u49 Z2596 49),(R Z7188 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3564⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5371 u22 22) u86 86) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1497,(R (R Z6592 u99 99) u116 116),Z1497,Z1497⟩,⟨Z2912,Z7373,Z2912,Z2912⟩,Z3800⟩,⟨⟨Z686,(R Z5906 u28 28),Z686,Z686⟩,⟨(R u102 Z1905 102),(R (R Z6804 u68 68) u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z3177,(R Z7566 u88 88),Z3177,Z3177⟩,(R (R (R Z4301 u22 22) u86 86) u120 120)⟩,⟨⟨Z864,(R Z6113 u88 88),Z864,Z864⟩,⟨Z2364,(R Z6980 u28 28),Z2364,Z2364⟩,(R (R (R Z3316 u112 112) u120 120) u124 124),(R (R Z4894 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5190 u120 120) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1296 26),(R Z6404 u28 28),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u49 Z2706 49),(R Z7215 u28 28),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3619⟩,⟨⟨Z459,(R (R (R (R Z5413 u22 22) u86 86) u112 112) u124 124),Z459,Z459⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z6704 u116 116),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2958 113),Z7436,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3854⟩,⟨⟨Z715,(R Z5970 u68 68),Z715,Z715⟩,⟨(R Z2001 u40 40),(R (R (R Z6845 u68 68) u98 98) u116 116),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3210,(R Z7631 u116 116),Z3210,Z3210⟩,(R Z4505 u124 124)⟩,⟨⟨Z952,(R Z6178 u88 88),Z952,Z952⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7040,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3373,(R (R (R Z4933 u20 20) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5031 u76 76) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1064,Z6230,Z1064,Z1064⟩,⟨(R u113 Z2526 113),(R Z7095 u28 28),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3460⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z5310 u20 20) u120 120) u124 124),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1376,(R Z6486 u28 28),Z1376,Z1376⟩,⟨Z2764,Z7247,Z2764,Z2764⟩,Z3697⟩,⟨⟨Z576,(R Z5660 u120 120),Z576,Z576⟩,⟨(R Z1653 u88 88),(R (R Z6745 u68 68) u116 116),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R Z3068 u107 107) u124 124),(R (R Z7506 u28 28) u88 88),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩,(R (R (R Z3987 u22 22) u72 72) u86 86)⟩,⟨⟨(R u79 Z749 79),(R Z6028 u68 68),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u106 Z2181 106),Z6909,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3247 63),(R Z7695 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4755 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5073 u22 22) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1174,(R Z6304 u28 28),Z1174,Z1174⟩,⟨(R u49 Z2546 49),(R (R Z7134 u98 98) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3519⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z5349 u22 22) u86 86) u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1465,(R Z6548 u98 98),Z1465,Z1465⟩,⟨(R u127 Z2850 127),(R Z7307 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3761⟩,⟨⟨(R u79 Z648 79),(R (R Z5861 u107 107) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1782,(R Z6778 u68 68),Z1782,Z1782⟩,⟨(R u63 Z3140 63),(R (R Z7530 u88 88) u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R (R Z4192 u20 20) u22 22) u86 86)⟩,⟨⟨(R u15 Z767 15),Z6072,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2318,(R (R Z6947 u28 28) u88 88),Z2318,Z2318⟩,⟨Z3264,(R (R Z7766 u98 98) u116 116),Z3264,Z3264⟩,(R (R (R (R Z4796 u22 22) u72 72) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5135 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1239 26),(R (R Z6364 u88 88) u98 98),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u113 Z2633 113),(R Z7199 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3575⟩,⟨⟨(R u1 Z424 1),(R (R (R (R Z5395 u22 22) u86 86) u103 103) u124 124),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1504,Z6616,Z1504,Z1504⟩,⟨(R u49 Z2926 49),(R Z7395 u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3813⟩,⟨⟨Z691,Z5922,Z691,Z691⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z6815 u68 68) u116 116),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z3189,(R Z7578 u98 98),Z3189,Z3189⟩,(R (R (R Z4305 u22 22) u86 86) u124 124)⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R Z6130 u98 98),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6989 u116 116),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,Z3320,(R (R Z4900 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z5196 u20 20) u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1306 26),(R Z6416 u99 99),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u49 Z2717 49),Z7219,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3635⟩,⟨⟨(R u26 Z473 26),(R (R (R Z5417 u22 22) u86 86) u124 124),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1553,Z6712,Z1553,Z1553⟩,⟨(R u26 Z2972 26),(R (R Z7450 u98 98) u116 116),(R u26 Z2972 26),(R u26 Z2972 26)⟩,Z3861⟩,⟨⟨Z719,(R Z5980 u68 68),Z719,Z719⟩,⟨Z2096,(R Z6861 u68 68),Z2096,Z2096⟩,⟨Z3218,(R Z7641 u28 28),Z3218,Z3218⟩,(R Z4648 u103 103)⟩,⟨⟨Z965,(R Z6188 u28 28),Z965,Z965⟩,⟨Z2470,(R Z7044 u99 99),Z2470,Z2470⟩,Z3392,(R (R (R Z4940 u22 22) u76 76) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z4948 u22 22) u76 76) u86 86) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z6198 u99 99),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u49 Z2510 49),Z7066,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3420⟩,⟨⟨(R u65 Z232 65),(R (R (R (R Z5204 u20 20) u22 22) u86 86) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u26 Z1311 26) u28 28),Z6448,(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,⟨(R u113 Z2731 113),(R Z7227 u28 28),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3649⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5458 u107 107),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6721 u68 68) u98 98),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u106 Z2997 106),(R Z7490 u88 88),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3869⟩,⟨⟨(R u15 Z731 15),(R (R Z5992 u68 68) u98 98),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u106 Z2115 106),(R (R Z6882 u68 68) u116 116),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3224,(R (R Z7664 u28 28) u116 116),Z3224,Z3224⟩,(R (R Z4724 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5049 u76 76) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1074 u86 86),(R Z6246 u28 28),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u113 Z2531 113),Z7106,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3488⟩,⟨⟨(R u102 Z291 102),(R (R Z5316 u22 22) u86 86),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1390,(R Z6500 u99 99),Z1390,Z1390⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7262 u99 99) u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3719⟩,⟨⟨Z618,(R Z5707 u124 124),Z618,Z618⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6753 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R Z7512 u88 88) u98 98),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,(R (R (R Z4060 u22 22) u76 76) u86 86)⟩,⟨⟨(R u79 Z755 79),Z6040,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2212 u44 44),Z6916,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3252 127),Z7719,(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4767 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5084 u22 22) u86 86) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1181,Z6336,Z1181,Z1181⟩,⟨(R u49 Z2551 49),Z7168,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3542⟩,⟨⟨Z365,(R (R (R Z5360 u22 22) u86 86) u120 120),Z365,Z365⟩,⟨Z1479,(R Z6562 u98 98),Z1479,Z1479⟩,⟨Z2870,Z7330,Z2870,Z2870⟩,Z3769⟩,⟨⟨(R u79 Z660 79),(R (R Z5871 u112 112) u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1885,(R Z6791 u68 68),Z1885,Z1885⟩,⟨(R u127 Z3154 127),(R Z7555 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R (R Z4284 u22 22) u86 86) u103 103)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6094,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2344,(R Z6957 u88 88),Z2344,Z2344⟩,⟨(R u63 Z3269 63),(R Z7852 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩,(R (R Z4834 u72 72) u112 112)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z5168 u103 103) u112 112),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1283 u90 90),(R (R Z6389 u88 88) u116 116),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2668 u36 36),(R (R Z7205 u88 88) u98 98),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3593⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z5406 u22 22) u86 86) u107 107) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1513 26),(R Z6664 u116 116),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2943 113),(R Z7400 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3829⟩,⟨⟨Z702,(R Z5954 u68 68),Z702,Z702⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z6829 u68 68) u98 98),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z3197,(R Z7595 u98 98),Z3197,Z3197⟩,(R (R Z4311 u22 22) u86 86)⟩,⟨⟨(R Z939 u20 20),Z6156,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2384,(R Z6999 u98 98),Z2384,Z2384⟩,Z3327,(R Z4909 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4955 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),Z6220,(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨(R u49 Z2516 49),(R Z7084 u88 88),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3436⟩,⟨⟨(R u65 Z239 65),(R (R Z5256 u20 20) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1363 u28 28),(R (R Z6458 u28 28) u99 99),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u113 Z2739 113),(R Z7237 u28 28),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3666⟩,⟨⟨(R u15 Z525 15),(R Z5505 u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1606,(R Z6731 u68 68),Z1606,Z1606⟩,⟨(R u63 Z3023 63),(R (R Z7498 u88 88) u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3880⟩,⟨⟨(R u79 Z742 79),(R Z6000 u68 68),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6889 u28 28),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3228,(R (R Z7685 u28 28) u116 116),Z3228,Z3228⟩,(R (R (R (R Z4735 u22 22) u72 72) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5055 u76 76) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1133,Z6264,Z1133,Z1133⟩,⟨(R u113 Z2537 113),(R Z7116 u28 28),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3496⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5325 u22 22) u86 86) u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z6524 u116 116),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R (R Z2801 u86 86) u120 120),Z7270,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3733⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5824 u103 103) u107 107) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6762 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z3125 63),(R Z7520 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4132⟩,⟨⟨(R u15 Z760 15),Z6052,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2301,Z6928,Z2301,Z2301⟩,⟨(R u127 Z3256 127),Z7729,(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R (R (R Z4786 u22 22) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5091,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1202,(R Z6350 u88 88),Z1202,Z1202⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z7174 u88 88),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3547⟩,⟨⟨(R Z378 u40 40),(R (R Z5368 u22 22) u86 86),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1494,(R Z6572 u99 99),Z1494,Z1494⟩,⟨(R Z2880 u40 40),Z7351,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3794⟩,⟨⟨Z680,Z5886,Z680,Z680⟩,⟨(R Z1893 u38 38),(R (R (R Z6796 u68 68) u88 88) u98 98),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3165 127),(R Z7563 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R (R Z4298 u22 22) u86 86) u112 112)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6102,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2351,(R Z6968 u116 116),Z2351,Z2351⟩,(R u63 Z3273 63),(R (R (R Z4890 u72 72) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z5187 u112 112) u120 120),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u26 Z1293 26),(R Z6397 u88 88),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2700,(R (R Z7212 u88 88) u116 116),Z2700,Z2700⟩,Z3616⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5410 u22 22) u86 86) u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1530,Z6696,Z1530,Z1530⟩,⟨(R u113 Z2953 113),(R Z7410 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3843⟩,⟨⟨Z709,(R Z5962 u68 68),Z709,Z709⟩,⟨(R u102 (R Z1975 u98 98) 102),(R Z6837 u68 68),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨Z3201,Z7628,Z3201,Z3201⟩,(R Z4456 u112 112)⟩,⟨⟨Z949,Z6172,Z949,Z949⟩,⟨(R u102 Z2394 102),(R Z7035 u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3357,(R (R Z4917 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5000 u76 76) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1048 u22 22),(R Z6224 u116 116),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u49 Z2522 49),(R (R Z7092 u88 88) u116 116),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3452⟩,⟨⟨Z258,(R (R Z5304 u20 20) u120 120),Z258,Z258⟩,⟨Z1370,(R Z6480 u28 28),Z1370,Z1370⟩,⟨Z2750,Z7244,Z2750,Z2750⟩,Z3684⟩,⟨⟨(R u79 Z555 79),(R (R Z5640 u107 107) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1631 u28 28),(R Z6737 u68 68),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u63 Z3037 63),(R (R (R Z7502 u28 28) u88 88) u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3885⟩,⟨⟨(R u79 Z746 79),(R (R Z6020 u68 68) u116 116),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z6903 u88 88),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u63 Z3238 63),(R Z7689 u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R (R (R Z4749 u72 72) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5067 u20 20) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1167,Z6288,Z1167,Z1167⟩,⟨(R u49 Z2543 49),Z7126,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3505⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5346 u22 22) u86 86) u107 107),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R Z6536 u98 98) u99 99),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u63 Z2820 63),Z7289,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3758⟩,⟨⟨(R u79 Z645 79),(R (R Z5834 u103 103) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6775 u68 68),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u63 Z3137 63),(R (R Z7527 u88 88) u98 98),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R (R (R Z4189 u20 20) u22 22) u86 86)⟩,⟨⟨(R u15 Z764 15),(R Z6062 u98 98),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2313,(R Z6943 u116 116),Z2313,Z2313⟩,⟨(R u127 Z3260 127),(R Z7746 u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R (R (R (R Z4793 u22 22) u72 72) u86 86) u107 107)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5115,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1207 u20 20),(R (R Z6356 u28 28) u88 88),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u49 Z2597 49),Z7189,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3566⟩,⟨⟨(R u1 Z415 1),(R (R Z5372 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1499,(R Z6596 u99 99),Z1499,Z1499⟩,⟨(R u49 Z2917 49),Z7375,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3808⟩,⟨⟨Z688,(R Z5914 u98 98),Z688,Z688⟩,⟨(R u102 Z1906 102),(R (R Z6805 u68 68) u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z3183,(R Z7567 u28 28),Z3183,Z3183⟩,(R (R (R Z4302 u22 22) u86 86) u120 120)⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z6116 u88 88),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6982 u98 98),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3317,(R (R Z4895 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z5192 u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u26 Z1297 26),Z6408,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u49 Z2707 49),Z7216,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3620⟩,⟨⟨(R u26 Z462 26),(R (R (R Z5414 u22 22) u86 86) u112 112),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z6707 u116 116),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2961,Z7440,Z2961,Z2961⟩,Z3858⟩,⟨⟨Z716,(R Z5972 u68 68),Z716,Z716⟩,⟨(R Z2002 u40 40),(R (R Z6846 u68 68) u98 98),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3212,Z7632,Z3212,Z3212⟩,(R Z4507 u124 124)⟩,⟨⟨Z960,(R Z6180 u88 88),Z960,Z960⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7041 u28 28),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3375,(R (R Z4936 u20 20) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5032 u76 76) u103 103) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1065,Z6232,Z1065,Z1065⟩,⟨(R u113 Z2527 113),Z7096,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3463⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z5311 u20 20) u120 120),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1381,(R Z6488 u28 28),Z1381,Z1381⟩,⟨(R Z2774 u38 38),(R Z7253 u98 98),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3701⟩,⟨⟨(R Z586 u28 28),(R (R Z5685 u103 103) u124 124),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R Z1654 u88 88),(R Z6746 u68 68),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z3073,(R (R Z7508 u28 28) u88 88),Z3073,Z3073⟩,(R (R (R Z3988 u22 22) u72 72) u86 86)⟩,⟨⟨(R u79 Z750 79),Z6032,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6911,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u127 Z3248 127),(R Z7696 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4756 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5075 u22 22) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1176 u88 88),Z6308,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u49 Z2547 49),(R Z7135 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3521⟩,⟨⟨Z354,(R (R (R Z5350 u22 22) u86 86) u124 124),Z354,Z354⟩,⟨Z1466,(R Z6554 u98 98),Z1466,Z1466⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z7309 u88 88),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3762⟩,⟨⟨(R u79 Z656 79),(R (R Z5864 u112 112) u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1783,(R Z6782 u68 68),Z1783,Z1783⟩,⟨Z3149,(R (R Z7535 u88 88) u99 99),Z3149,Z3149⟩,(R (R Z4256 u22 22) u86 86)⟩,⟨⟨(R u15 Z768 15),Z6080,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2319,(R Z6948 u88 88),Z2319,Z2319⟩,⟨(R u63 Z3265 63),(R (R Z7767 u98 98) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R (R (R (R Z4797 u22 22) u72 72) u86 86) u124 124)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R Z5136 u124 124),(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨Z1248,(R (R Z6368 u88 88) u99 99),Z1248,Z1248⟩,⟨(R u113 Z2635 113),Z7200,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3578⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5396 u22 22) u86 86) u103 103),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1506 26),(R Z6620 u116 116),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2929 49),(R Z7396 u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3816⟩,⟨⟨Z692,Z5930,Z692,Z692⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6816 u68 68),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z3191,Z7584,Z3191,Z3191⟩,(R (R (R Z4306 u22 22) u86 86) u124 124)⟩,⟨⟨(R Z913 u86 86),(R Z6132 u98 98),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6990,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,Z3321,(R (R Z4902 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z5197 u20 20) u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1307 26),Z6428,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u49 Z2718 49),Z7223,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3637⟩,⟨⟨(R u26 Z476 26),(R Z5437 u107 107),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6713 u68 68),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u26 Z2978 26),(R Z7451 u98 98),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3863⟩,⟨⟨Z720,(R (R Z5982 u28 28) u68 68),Z720,Z720⟩,⟨(R Z2104 u42 42),(R (R Z6878 u68 68) u116 116),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3220,(R Z7642 u28 28),Z3220,Z3220⟩,(R (R Z4684 u107 107) u120 120)⟩,⟨⟨Z966,Z6190,Z966,Z966⟩,⟨(R Z2477 u44 44),(R Z7050 u116 116),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3395,(R (R (R Z4941 u22 22) u76 76) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R Z4949 u22 22) u76 76) u86 86) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),(R Z6200 u99 99),(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨(R u49 Z2511 49),(R Z7068 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3432⟩,⟨⟨(R u65 Z233 65),(R (R (R (R Z5205 u20 20) u22 22) u86 86) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u26 Z1314 26) u28 28),(R Z6452 u28 28),(R (R u26 Z1314 26) u28 28),(R (R u26 Z1314 26) u28 28)⟩,⟨(R u113 Z2732 113),(R (R Z7228 u28 28) u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3651⟩,⟨⟨Z512,(R (R Z5486 u103 103) u124 124),Z512,Z512⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6727 u68 68),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u106 Z3008 106),(R (R Z7491 u88 88) u98 98),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3873⟩,⟨⟨(R u15 Z732 15),(R (R Z5994 u68 68) u99 99),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u106 Z2116 106),(R Z6883 u68 68),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3225,(R Z7665 u28 28),Z3225,Z3225⟩,(R Z4728 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5050 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1075,Z6252,Z1075,Z1075⟩,⟨(R u113 Z2532 113),(R Z7107 u28 28),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3489⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R (R Z5321 u22 22) u86 86) u107 107),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1392,Z6504,Z1392,Z1392⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7264 u99 99),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3721⟩,⟨⟨(R u15 Z619 15),(R (R Z5740 u107 107) u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6754 u68 68) u98 98),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z7516 u88 88),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,(R Z4120 u76 76)⟩,⟨⟨(R u79 Z757 79),Z6042,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2214 u44 44),(R Z6918 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3253 127),Z7722,(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R (R (R (R Z4768 u20 20) u22 22) u72 72) u86 86)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R (R (R Z5085 u22 22) u86 86) u120 120),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z1190,(R Z6340 u116 116),Z1190,Z1190⟩,⟨(R u113 Z2572 113),(R Z7170 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3543⟩,⟨⟨Z370,(R (R (R Z5361 u22 22) u86 86) u124 124),Z370,Z370⟩,⟨Z1480,(R Z6564 u98 98),Z1480,Z1480⟩,⟨Z2872,(R Z7341 u28 28),Z2872,Z2872⟩,Z3773⟩,⟨⟨Z669,(R (R Z5872 u120 120) u124 124),Z669,Z669⟩,⟨Z1886,(R (R Z6793 u68 68) u88 88),Z1886,Z1886⟩,⟨(R u127 Z3162 127),(R Z7556 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R (R Z4292 u22 22) u86 86) u107 107)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6096,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2345,(R Z6958 u88 88),Z2345,Z2345⟩,(R u63 Z3270 63),(R (R Z4845 u72 72) u112 112)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z5171 u103 103),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1285 u90 90),(R (R Z6392 u88 88) u116 116),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z7206 u88 88) u99 99),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3595⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5407 u22 22) u86 86) u107 107),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1516,Z6668,Z1516,Z1516⟩,⟨(R u113 Z2946 113),(R (R Z7401 u88 88) u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3830⟩,⟨⟨Z703,(R Z5956 u68 68),Z703,Z703⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6831 u68 68),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z3198,(R Z7596 u98 98),Z3198,Z3198⟩,(R (R Z4312 u22 22) u86 86)⟩,⟨⟨(R Z940 u20 20),(R Z6160 u116 116),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z7031 u116 116),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,Z3328,(R Z4910 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4960 u76 76) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R Z6221 u116 116),Z1023,Z1023⟩,⟨(R u49 Z2517 49),(R (R Z7085 u88 88) u98 98),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3437⟩,⟨⟨Z244,(R (R Z5298 u20 20) u107 107),Z244,Z244⟩,⟨(R Z1364 u28 28),(R (R Z6460 u28 28) u99 99),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2743 113),(R Z7238 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3668⟩,⟨⟨(R u15 Z529 15),(R (R Z5506 u120 120) u124 124),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z1627 u28 28),(R (R Z6734 u68 68) u88 88),(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u63 Z3024 63),(R Z7499 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3881⟩,⟨⟨(R u79 Z743 79),(R Z6008 u68 68),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6897,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3229,(R (R Z7686 u28 28) u116 116),Z3229,Z3229⟩,(R (R Z4740 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5056 u76 76) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1142,Z6272,Z1142,Z1142⟩,⟨(R u113 Z2540 113),(R Z7117 u28 28),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3498⟩,⟨⟨(R u15 Z309 15),(R (R Z5326 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z6528,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2806,(R Z7280 u116 116),Z2806,Z2806⟩,Z3745⟩,⟨⟨(R u15 Z632 15),(R (R Z5827 u103 103) u107 107),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6763 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z3126 63),(R Z7521 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4140⟩,⟨⟨(R u15 Z761 15),(R Z6054 u28 28),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2302,Z6930,Z2302,Z2302⟩,⟨(R u127 Z3257 127),(R Z7730 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R (R (R Z4787 u22 22) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5094 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z6352 u88 88),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2594,Z7177,Z2594,Z2594⟩,Z3551⟩,⟨⟨Z406,(R (R (R Z5369 u22 22) u86 86) u112 112),Z406,Z406⟩,⟨Z1495,(R Z6580 u99 99),Z1495,Z1495⟩,⟨(R Z2883 u40 40),Z7352,(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3795⟩,⟨⟨Z682,Z5890,Z682,Z682⟩,⟨(R Z1894 u38 38),(R (R Z6802 u68 68) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3166 127),(R (R Z7564 u88 88) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R (R Z4299 u22 22) u86 86) u112 112)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6104,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2352,Z6969,Z2352,Z2352⟩,(R u63 Z3274 63),(R (R (R Z4891 u72 72) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5188 u112 112) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1294 26),(R Z6398 u88 88),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u49 Z2701 49),(R Z7213 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3617⟩,⟨⟨(R u65 Z452 65),(R (R Z5411 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1536,Z6700,Z1536,Z1536⟩,⟨(R u113 Z2955 113),(R Z7432 u28 28),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3847⟩,⟨⟨Z711,(R Z5963 u68 68),Z711,Z711⟩,⟨Z1989,(R Z6838 u68 68),Z1989,Z1989⟩,⟨Z3203,Z7629,Z3203,Z3203⟩,Z4468⟩,⟨⟨Z950,Z6176,Z950,Z950⟩,⟨Z2401,Z7036,Z2401,Z2401⟩,Z3359,(R Z4920 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5001 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1049,Z6226,Z1049,Z1049⟩,⟨(R u49 Z2524 49),(R Z7093 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3454⟩,⟨⟨(R Z268 u22 22),(R (R (R Z5307 u20 20) u112 112) u120 120),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1371,(R (R Z6482 u28 28) u116 116),Z1371,Z1371⟩,⟨Z2753,(R Z7245 u116 116),Z2753,Z2753⟩,Z3686⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R Z5641 u107 107) u124 124),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1644,(R (R Z6738 u68 68) u98 98),Z1644,Z1644⟩,⟨(R u127 Z3057 127),(R (R (R Z7503 u28 28) u88 88) u99 99),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3886⟩,⟨⟨(R u79 Z747 79),(R Z6022 u68 68),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6904,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u63 Z3239 63),(R Z7693 u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩,(R (R Z4750 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5069 u20 20) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1168,Z6292,Z1168,Z1168⟩,⟨(R u49 Z2544 49),Z7127,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3506⟩,⟨⟨(R u79 Z340 79),(R (R Z5347 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1447,(R Z6538 u98 98),Z1447,Z1447⟩,⟨(R u63 Z2826 63),(R Z7290 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3759⟩,⟨⟨(R u79 Z646 79),(R (R Z5836 u103 103) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z6776 u68 68) u116 116),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u63 Z3138 63),(R (R (R Z7528 u88 88) u98 98) u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R (R (R Z4190 u20 20) u22 22) u86 86)⟩,⟨⟨(R u15 Z765 15),(R Z6064 u98 98),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2314,Z6944,Z2314,Z2314⟩,⟨(R u127 Z3261 127),(R Z7764 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R (R (R Z4794 u22 22) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5126,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1235,(R Z6358 u88 88),Z1235,Z1235⟩,⟨(R u49 Z2598 49),Z7191,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3572⟩,⟨⟨(R u1 Z421 1),(R (R (R (R Z5393 u22 22) u86 86) u103 103) u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1500,(R Z6600 u99 99),Z1500,Z1500⟩,⟨(R u49 Z2920 49),Z7393,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3810⟩,⟨⟨Z689,(R Z5915 u98 98),Z689,Z689⟩,⟨(R Z1923 u103 103),(R (R Z6808 u68 68) u98 98),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z3185,(R Z7576 u28 28),Z3185,Z3185⟩,(R (R (R Z4303 u22 22) u86 86) u120 120)⟩,⟨⟨Z906,Z6120,Z906,Z906⟩,⟨(R (R Z2370 u38 38) u42 42),Z6984,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3318,(R (R (R Z4898 u72 72) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R (R Z5193 u20 20) u22 22) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u26 Z1298 26),(R Z6410 u98 98),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u49 Z2712 49),(R Z7217 u98 98),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3632⟩,⟨⟨(R u26 Z465 26),(R (R (R (R Z5415 u22 22) u86 86) u120 120) u124 124),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z6708 u116 116),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2965,Z7443,Z2965,Z2965⟩,Z3859⟩,⟨⟨Z717,(R (R Z5974 u68 68) u88 88),Z717,Z717⟩,⟨Z2083,(R (R Z6847 u68 68) u98 98),Z2083,Z2083⟩,⟨Z3214,(R (R Z7633 u28 28) u98 98),Z3214,Z3214⟩,Z4512⟩,⟨⟨Z961,Z6184,Z961,Z961⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7042,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3378,(R (R (R Z4937 u22 22) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5035 u76 76) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1070 u86 86),Z6236,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u113 Z2528 113),(R Z7097 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3464⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5312 u20 20) u124 124),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1382,(R Z6492 u28 28),Z1382,Z1382⟩,⟨(R Z2775 u22 22),(R (R Z7254 u98 98) u116 116),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3703⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z5700 u124 124),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1655,(R Z6747 u68 68),Z1655,Z1655⟩,⟨Z3082,(R (R (R Z7509 u28 28) u88 88) u116 116),Z3082,Z3082⟩,(R Z4049 u76 76)⟩,⟨⟨(R u79 Z751 79),Z6034,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2203,Z6913,Z2203,Z2203⟩,⟨(R u127 Z3249 127),Z7708,(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4763 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5076 u22 22) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1177 u88 88),(R Z6310 u98 98),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u49 Z2548 49),(R Z7136 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3525⟩,⟨⟨Z356,(R (R Z5351 u22 22) u86 86),Z356,Z356⟩,⟨Z1470,(R Z6556 u98 98),Z1470,Z1470⟩,⟨Z2860,(R Z7316 u88 88),Z2860,Z2860⟩,Z3763⟩,⟨⟨(R u79 Z657 79),(R Z5868 u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1788 u36 36),(R (R Z6783 u68 68) u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z3151 127),(R (R Z7538 u88 88) u99 99),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4264 u22 22) u86 86)⟩,⟨⟨(R u79 Z787 79),Z6088,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2339,(R (R Z6949 u88 88) u98 98),Z2339,Z2339⟩,⟨(R u63 Z3266 63),(R Z7768 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩,(R (R (R Z4798 u22 22) u72 72) u86 86)⟩⟩,⟨⟨⟨Z146,(R Z5144 u112 112),Z146,Z146⟩,⟨Z1273,(R Z6372 u88 88),Z1273,Z1273⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z7202 u88 88),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3579⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5403 u22 22) u86 86) u107 107),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1507 26),Z6624,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2930 49),Z7397,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3817⟩,⟨⟨Z694,Z5938,Z694,Z694⟩,⟨(R u102 Z1958 102),(R Z6817 u68 68),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z3194,Z7587,Z3194,Z3194⟩,(R (R (R Z4307 u22 22) u86 86) u124 124)⟩,⟨⟨(R Z914 u90 90),(R Z6136 u99 99),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u106 Z2380 106),Z6991,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3324,(R (R Z4903 u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R (R Z5200 u20 20) u22 22) u86 86) u103 103),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1308 26),Z6436,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u49 Z2719 49),(R Z7224 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3639⟩,⟨⟨(R Z481 u42 42),(R Z5439 u112 112),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6716 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u26 Z2980 26),(R Z7486 u116 116),(R u26 Z2980 26),(R u26 Z2980 26)⟩,Z3864⟩,⟨⟨Z721,(R (R Z5984 u28 28) u68 68),Z721,Z721⟩,⟨(R Z2105 u42 42),(R Z6879 u68 68),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3221,(R (R (R Z7649 u28 28) u98 98) u116 116),Z3221,Z3221⟩,(R Z4696 u112 112)⟩,⟨⟨Z967,Z6192,Z967,Z967⟩,⟨(R Z2478 u40 40),Z7051,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3397,(R (R (R (R Z4944 u22 22) u76 76) u86 86) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23455 ok23455)
