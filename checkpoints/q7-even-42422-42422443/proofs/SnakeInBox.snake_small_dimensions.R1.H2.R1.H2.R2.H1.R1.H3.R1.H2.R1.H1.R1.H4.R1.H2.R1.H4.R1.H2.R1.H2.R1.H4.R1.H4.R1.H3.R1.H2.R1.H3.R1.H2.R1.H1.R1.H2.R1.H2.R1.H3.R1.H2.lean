import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s31791 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 57349) (lf 57349)) (node (lf 417827) (lf 963856087935844376) (lf 417827) (lf 417827)) (node (lf 16174932169) (lf 963869282075836468) (lf 16174932169) (lf 16174932169)) (node (lf 16040911055) (lf 8117197971152999383048) (lf 16040911055) (lf 16040911055))) (node (node (lf 109960357789828) (lf 107213926793240) (lf 109960357789828) (lf 109960357789828)) (node (lf 16174669969) (lf 119852807847960) (lf 16174669969) (lf 16174669969)) (node (lf 999917328870719638) (lf 8043744296414825070664) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781943) (lf 101164465455116) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715085) (lf 837769597188259894) (lf 10805715085) (lf 10805715085)) (node (lf 1531963) (lf 927827290783072284) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 1062924286098661384) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067553) (lf 97867675353126) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550627475) (lf 6641530507245635469328) (lf 12550627475) (lf 12550627475)) (node (lf 8486466157489772093634) (lf 8855446056262632734764) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577781959) (lf 882796792805621798) (lf 16577781959) (lf 16577781959)) (node (lf 3424567) (lf 134156257230956) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597575) (lf 3441009) (lf 1597575) (lf 1597575)) (node (lf 1333122668064718856) (lf 1080958476085461016) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 50033618231379) (lf 900819986133090358) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974511) (lf 97865662087176) (lf 1974511) (lf 1974511))) (node (node (lf 13624500363) (lf 119857706909720) (lf 13624500363) (lf 13624500363)) (node (lf 8929061901273753084066) (lf 1135024762163740696) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1549291054145634328) (lf 131948912214092) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16980599027) (lf 8707745985290935238668) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161240211) (lf 1135017068199903304) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860085) (lf 7600842279266732589100) (lf 68723570860085) (lf 68723570860085)) (node (lf 12987084341976450695200) (lf 1044912086343999500) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326221) (lf 134151828045866) (lf 3326221) (lf 3326221))) (node (node (lf 85837127663780156267462668) (lf 8264925050528321617936) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13490512069) (lf 8264979110216524578862) (lf 13490512069) (lf 13490512069)) (node (lf 1080992019110461640) (lf 107758515421244) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3342661) (lf 8560280139982768406578) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221568645) (lf 3391869) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 98961684070424) (lf 1417261) (lf 1417261)) (node (lf 1089990970954113218) (lf 8855446061760190873654) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880243) (lf 7231889363602151653384) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321394720901) (lf 89620667269148) (lf 86321394720901) (lf 86321394720901)) (node (lf 134702591025331) (lf 6641611578635998052380) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003407790235) (lf 8265105228598277226574) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672658419804) (lf 108861583835156) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85771907383428) (lf 119859854393428) (lf 85771907383428) (lf 85771907383428)) (node (lf 614467) (lf 819749695819005996) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 1004418175557320724) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 127555697705016) (lf 3391773) (lf 3391773))) (node (node (lf 270351) (lf 837748701165731856) (lf 270351) (lf 270351)) (node (lf 129207314800843) (lf 1135002771931168814) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930667) (lf 909835982755938374) (lf 68727060930667) (lf 68727060930667)) (node (lf 3457359) (lf 8707809066472044118084) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355901063) (lf 837759150552727568) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 102259682131992) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7852499029) (lf 927851479636213832) (lf 7852499029) (lf 7852499029)) (node (lf 16443662517) (lf 8707754990291166740488) (lf 16443662517) (lf 16443662517))) (node (node (lf 13892706443) (lf 963864889196724268) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669491) (lf 837755297698627612) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555767885) (lf 9298167939321234718810) (lf 53332555767885) (lf 53332555767885)) (node (lf 1056887) (lf 882786895388966932) (lf 1056887) (lf 1056887))) (node (node (lf 1677910037) (lf 702640708586242064) (lf 1677910037) (lf 1677910037)) (node (lf 1026930679425286276) (lf 1008900880974053420) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443580645) (lf 13154115652) (lf 16443580645) (lf 16443580645)) (node (lf 3326251) (lf 129755526299716) (lf 3326251) (lf 3326251))) (node (node (lf 1826967) (lf 8265069165716397735952) (lf 1826967) (lf 1826967)) (node (lf 59929625468941) (lf 8264979113515059462196) (lf 59929625468941) (lf 59929625468941)) (node (lf 1135039063399415980) (lf 1044950569250971730) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3342681)))) (node (node (node (node (lf 155655) (lf 3342691) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 1134992876326060056) (lf 1368103) (lf 1368103)) (node (lf 16174932113) (lf 1135006070466052148) (lf 16174932113) (lf 16174932113)) (node (lf 1974385) (lf 6124985639985762959368) (lf 1974385) (lf 1974385))) (node (node (lf 1812045835) (lf 102265520603160) (lf 1812045835) (lf 1812045835)) (node (lf 1974417) (lf 113255335444504) (lf 1974417) (lf 1974417)) (node (lf 6510272597) (lf 8855446071655795523656) (lf 6510272597) (lf 6510272597)) (node (lf 16577798329) (lf 115458116829196) (lf 16577798329) (lf 16577798329))) (node (node (lf 1204243) (lf 1080963977066709046) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550600218) (lf 981870486714220572) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135030266232520860) (lf 765688908842614796) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3195139) (lf 111061815083046) (lf 3195139) (lf 3195139))) (node (node (lf 14698373275) (lf 8264843985735028801552) (lf 14698373275) (lf 14698373275)) (node (lf 8486466157489704943750) (lf 810743595539005486) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 93464864194602) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 828753594928267302) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3539313) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 837765192095219736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 63228026216531) (lf 9298059833138968330294) (lf 63228026216531) (lf 63228026216531)) (node (lf 1974505) (lf 108860778528776) (lf 1974505) (lf 1974505))) (node (node (lf 42332338626565) (lf 131948911812632) (lf 42332338626565) (lf 42332338626565)) (node (lf 1482805) (lf 1135030259721961496) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357961290) (lf 1080981565829988428) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846315739) (lf 8707773006888699510796) (lf 16846315739) (lf 16846315739))) (node (node (lf 29139004497941) (lf 13086916684) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538661785629) (lf 6862999537914772619308) (lf 33538661785629) (lf 33538661785629)) (node (lf 876645) (lf 765693306889125908) (lf 876645) (lf 876645)) (node (lf 3457297) (lf 108863597101106) (lf 3457297) (lf 3457297))) (node (node (lf 121506572230797) (lf 7379508356586416799760) (lf 121506572230797) (lf 121506572230797)) (node (lf 15638012101) (lf 9298059828740921819182) (lf 15638012101) (lf 15638012101)) (node (lf 7181262891) (lf 891820484734795844) (lf 7181262891) (lf 7181262891)) (node (lf 3260743) (lf 9002956965054864048184) (lf 3260743) (lf 3260743)))) (node (node (node (lf 882786900221427845) (lf 3539325) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 59927477723149) (lf 1080962874132037656) (lf 59927477723149) (lf 59927477723149)) (node (lf 8929206034056095482002) (lf 7896107285733515526202) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9224480056519836713138) (lf 828737102253850632) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 702640716170477700) (lf 1008895937198424092) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134152768102578) (lf 8264925057125391384604) (lf 134152768102578) (lf 134152768102578)) (node (lf 9224371956933029609626) (lf 1080981565829988436) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852565098911132447113276) (lf 127553281785876) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 98966516703364) (lf 138549404860500) (lf 98966516703364) (lf 98966516703364)) (node (lf 1663171) (lf 8264979109117012951084) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 1062930883168428052) (lf 1925283) (lf 1925283)) (node (lf 3408159) (lf 13288128572) (lf 3408159) (lf 3408159))) (node (node (lf 188431) (lf 8043681215233716191248) (lf 188431) (lf 188431)) (node (lf 1053955576127045770) (lf 6863008549512073887796) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68726792233005) (lf 1044943972181205062) (lf 68726792233005) (lf 68726792233005)) (node (lf 3195219) (lf 8707908145663846449220) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1140924423) (lf 107212048072720) (lf 1140924423) (lf 1140924423)) (node (lf 16040452267) (lf 1080966172666970136) (lf 16040452267) (lf 16040452267)) (node (lf 7852433429) (lf 1008916274136842312) (lf 7852433429) (lf 7852433429)) (node (lf 139104664461493) (lf 8707809033486695284744) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1187857) (lf 1080958479508570156) (lf 1187857) (lf 1187857)) (node (lf 1107986675685277862) (lf 7600959364060951412764) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332555702301) (lf 1004384089891045384) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007711) (lf 7748515297854340235284) (lf 1007711) (lf 1007711))) (node (node (lf 3825410069) (lf 819734300642705424) (lf 3825410069) (lf 3825410069)) (node (lf 47834058006599) (lf 8265069181109560524844) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547845) (lf 13556768842) (lf 16443547845) (lf 16443547845)) (node (lf 3506477) (lf 120959835799626) (lf 3506477) (lf 3506477))) (node (node (lf 2214830097) (lf 1080943082922999824) (lf 2214830097) (lf 2214830097)) (node (lf 12249124504285601103884) (lf 8265042163909842763828) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7584211051) (lf 1062970465587028060) (lf 7584211051) (lf 7584211051)) (lf 3490139)))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 837764092583575576) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16175079569) (lf 9298140896832749518900) (lf 16175079569) (lf 16175079569)) (node (lf 1657395039200723052) (lf 7231790284410349322248) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9597722763) (lf 5100822552) (lf 9597722763) (lf 9597722763)) (node (lf 30240126951443) (lf 117653516222488) (lf 30240126951443) (lf 30240126951443)) (node (lf 6510272537) (lf 963883575726948428) (lf 6510272537) (lf 6510272537)) (node (lf 16510779576) (lf 765688906493804556) (lf 16510779576) (lf 16510779576))) (node (node (lf 82814444134824463330082835) (lf 107214866645050) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 138001260044443) (lf 8043744272225569259548) (lf 138001260044443) (lf 138001260044443)) (node (lf 778331) (lf 1004410478438940684) (lf 778331) (lf 778331)) (node (lf 3293443) (lf 134151559610406) (lf 3293443) (lf 3293443))) (node (node (lf 33537319477261) (lf 774698306382430224) (lf 33537319477261) (lf 33537319477261)) (node (lf 40136939708425) (lf 8043591159733843034158) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960349040712) (lf 1044928579018416170) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326269) (lf 1062947375842558002) (lf 3326269) (lf 3326269)))) (node (node (node (lf 872488965) (lf 3277173) (lf 872488965) (lf 872488965)) (node (lf 129205167038635) (lf 963865983540641816) (lf 129205167038635) (lf 129205167038635)) (node (lf 102157552558725185994768402) (lf 1080963973643862070) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986896947) (lf 127552476479496) (lf 7986896947) (lf 7986896947))) (node (node (lf 42334217805837) (lf 138549404860440) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325524299827) (lf 774704902915325980) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003542139091) (lf 1135030259721961548) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846119099) (lf 8707908114877520871436) (lf 16846119099) (lf 16846119099))) (node (node (lf 83418980732527781374738436) (lf 131952334995532) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11658900734477227950124) (lf 810742496564248620) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 106994141370981130044981282) (lf 122605479100436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178773) (lf 127555295051826) (lf 3178773) (lf 3178773))) (node (node (lf 121506572181645) (lf 7896017190651223769104) (lf 121506572181645) (lf 121506572181645)) (node (lf 1663051) (lf 1008901980485681198) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 945863680263340100) (lf 15906726059) (lf 15906726059)) (node (lf 3195211) (lf 1098993765584617532) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4765048839) (lf 3539327) (lf 4765048839) (lf 4765048839)) (node (lf 1351139265865949196) (lf 100060658843672) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 5704933397) (lf 1008908577555447866) (lf 5704933397) (lf 5704933397)) (node (lf 68727329169461) (lf 990866690986704904) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 774704907479523460) (lf 810742501865848876) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1499191) (lf 810733699934355484) (lf 1499191) (lf 1499191)) (node (lf 53332555817037) (lf 1135026961187029076) (lf 53332555817037) (lf 53332555817037)) (node (lf 139105067180253) (lf 7231871355800711905300) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3691175955) (lf 1080981571400237142) (lf 3691175955) (lf 3691175955)) (node (lf 97926681115943860034904130) (lf 7896107278036934131756) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876069) (lf 11409285162) (lf 1876069) (lf 1876069)) (node (lf 3522847) (lf 15570108476) (lf 3522847) (lf 3522847))) (node (node (lf 1319067) (lf 927820693310636048) (lf 1319067) (lf 1319067)) (node (lf 59928551710789) (lf 819754093865517108) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057873069) (lf 990902975072010314) (lf 132507057873069) (lf 132507057873069)) (node (lf 3342675) (lf 8707809069770579001418) (lf 3342675) (lf 3342675)))) (node (node (node (lf 40133852274697) (lf 1080953530431176720) (lf 40133852274697) (lf 40133852274697)) (node (lf 131403384971407) (lf 963880277192015896) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135043605) (lf 7896134315027861192776) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 6272559594774731063308) (lf 7986667575) (lf 7986667575))) (node (node (lf 1224996691971784716) (lf 837765199141748782) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1515577) (lf 9298059818845317169180) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 891787499385962504) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056439) (lf 7748542319452104507412) (lf 2056439) (lf 2056439))) (node (node (lf 3959660571) (lf 927820693310210064) (lf 3959660571) (lf 3959660571)) (node (lf 98531217785703672605851654) (lf 1008900880974118956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 14764728412) (lf 7047274535) (lf 7047274535)) (node (lf 3440943) (lf 120960372670546) (lf 3440943) (lf 3440943))) (node (node (lf 6509830161) (lf 9298167898639304491024) (lf 6509830161) (lf 6509830161)) (node (lf 13893198023) (lf 98961684267060) (lf 13893198023) (lf 13893198023)) (node (lf 7449927727) (lf 76974940848136) (lf 7449927727) (lf 7449927727)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 1597573) (lf 1597573)) (node (lf 7046750217) (lf 94563637493784) (lf 7046750217) (lf 7046750217)) (node (lf 131956429406352) (lf 837769591349788726) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175194349) (lf 8707529810309797806088) (lf 16175194349) (lf 16175194349))) (node (node (lf 11476787339) (lf 13086916632) (lf 11476787339) (lf 11476787339)) (node (lf 102816619602099) (lf 138546787287064) (lf 102816619602099) (lf 102816619602099)) (node (lf 5704851481) (lf 1135020364117164108) (lf 5704851481) (lf 5704851481)) (node (lf 8389615707) (lf 7453367388276404027404) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161191059) (lf 109962102145096) (lf 14161191059) (lf 14161191059)) (node (lf 137451504222362) (lf 9298167905236374257692) (lf 137451504222362) (lf 137451504222362)) (node (lf 1827035) (lf 1004413776973873164) (lf 1827035) (lf 1827035)) (node (lf 3383707) (lf 115460130095146) (lf 3383707) (lf 3383707))) (node (node (lf 51131384569869) (lf 6715398548333900709904) (lf 51131384569869) (lf 51131384569869)) (node (lf 7047028805) (lf 819750795330633774) (lf 7047028805) (lf 7047028805)) (node (lf 16175145189) (lf 882806688410271800) (lf 16175145189) (lf 16175145189)) (node (lf 3195205) (lf 8560199075189475590194) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 8633913991695816810658) (lf 819754091852234776) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 133605361377491) (lf 1008906378532257846) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846332147) (lf 6567788562548890320904) (lf 16846332147) (lf 16846332147))) (node (node (lf 81000834017453136196747268) (lf 783712101566103580) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 64325255864341) (lf 8043555121041219354652) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139035) (lf 1008919572671791182) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727329366109) (lf 97866467393556) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 83418980840616371656237060) (lf 1080977171206242382) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1515681) (lf 8855247897879028072492) (lf 1515681) (lf 1515681)) (node (lf 1876163) (lf 1004411578487455764) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 107764488110136) (lf 3424537) (lf 3424537))) (node (node (lf 990879889489084556) (lf 9297969740255699828752) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 99739700883462732043010058) (lf 963865983540953134) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846250155) (lf 1044942872669577284) (lf 16846250155) (lf 16846250155)) (node (lf 3342667) (lf 8117477227315245695044) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13355786375) (lf 774708755769425936) (lf 13355786375) (lf 13355786375)) (node (lf 129753983303820) (lf 1008906378532012056) (lf 129753983303820) (lf 129753983303820)) (node (lf 64327135158341) (lf 1080966172667183162) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724904574675183108148) (lf 7453367386077380771848) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 5301739535) (lf 900827139401121836) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 819740899189112860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398294557) (lf 8265123247394833252438) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105000128732) (lf 7231925398996240449556) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 12282159239) (lf 1080983770423492698) (lf 12282159239) (lf 12282159239)) (node (lf 97926681115943859833552900) (lf 9298059827641410191404) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 12348809272) (lf 7852630117) (lf 7852630117)) (node (lf 3162411) (lf 111063828348996) (lf 3162411) (lf 3162411))) (node (node (lf 1269911) (lf 1080943082922934288) (lf 1269911) (lf 1269911)) (node (lf 59928551710733) (lf 8855256909476329340980) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127590573) (lf 1062972121162809418) (lf 139104127590573) (lf 139104127590573)) (node (lf 3473751) (lf 9003002015344788996178) (lf 3473751) (lf 3473751)))) (node (node (node (lf 110510650499207) (lf 107212852920344) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745468561) (lf 1135017065582231576) (lf 11745468561) (lf 11745468561)) (node (lf 135804116164807) (lf 981894675970031688) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023607) (lf 7748299120674179547148) (lf 2023607) (lf 2023607))) (node (node (lf 1187983) (lf 98961147322420) (lf 1187983) (lf 1187983)) (node (lf 12416639157) (lf 981870486714155036) (lf 12416639157) (lf 12416639157)) (node (lf 105181121531399715726983196) (lf 1004418174752014344) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2023647) (lf 9002956945263654748180) (lf 2023647) (lf 2023647))) (node (node (lf 10537361555) (lf 1008885487810838544) (lf 10537361555) (lf 10537361555)) (node (lf 113812943986823) (lf 8855401020266358947884) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638257863) (lf 15838576735) (lf 15638257863) (lf 15638257863)) (node (lf 3162419) (lf 129757136912476) (lf 3162419) (lf 3162419))) (node (node (lf 1319057) (lf 819740897712504856) (lf 1319057) (lf 1319057)) (node (lf 13893165199) (lf 1135006070465986612) (lf 13893165199) (lf 13893165199)) (node (lf 16175194319) (lf 630578718649188360) (lf 16175194319) (lf 16175194319)) (lf 3473761))))) (node (node (node (node (node (lf 90117) (lf 3195235) (lf 90117) (lf 90117)) (node (lf 1368227) (lf 981870486713761816) (lf 1368227) (lf 1368227)) (node (lf 13893181585) (lf 981883680853753908) (lf 13893181585) (lf 13893181585)) (node (lf 16040911023) (lf 8559919828922833928200) (lf 16040911023) (lf 16040911023))) (node (node (lf 109960827576454) (lf 95668450738200) (lf 109960827576454) (lf 109960827576454)) (node (lf 1417361) (lf 123151745384472) (lf 1417361) (lf 1417361)) (node (lf 1108007568553951382) (lf 8265105225299742343240) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577650871) (lf 9395732492) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187981) (lf 100066497495094) (lf 1187981) (lf 1187981)) (node (lf 33539064487979) (lf 7896134290838605381660) (lf 33539064487979) (lf 33539064487979)) (node (lf 138553499295962) (lf 666609717040283660) (lf 138553499295962) (lf 138553499295962)) (node (lf 8657969249) (lf 101166210285606) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698111123) (lf 7379400270195359711248) (lf 14698111123) (lf 14698111123)) (node (lf 7896134315035445444742) (lf 9298167914032467279916) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577781927) (lf 909818390569893926) (lf 16577781927) (lf 16577781927)) (node (lf 3473719) (lf 6567806593440074252326) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1204363) (lf 3457393) (lf 1204363) (lf 1204363)) (node (lf 162734700691464) (lf 1135001672419213336) (lf 162734700691464) (lf 162734700691464)) (node (lf 63228026200147) (lf 900819986669961270) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175177961) (lf 101164197019656) (lf 16175177961) (lf 16175177961))) (node (node (lf 1155085) (lf 119859854393368) (lf 1155085) (lf 1155085)) (node (lf 8929043885775664726162) (lf 1008926169741606936) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1549285556453179416) (lf 138546787287116) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 16980599019) (lf 9002893890470824935436) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161436819) (lf 113260637044812) (lf 14161436819) (lf 14161436819)) (node (lf 33539064438813) (lf 783720898799976492) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101304993) (lf 1062972117002059788) (lf 15101304993) (lf 15101304993)) (node (lf 3375377) (lf 101167015591986) (lf 3375377) (lf 3375377))) (node (node (lf 85837127663781805736230924) (lf 8855220860888101011472) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15638012103) (lf 900815588086579246) (lf 15638012103) (lf 15638012103)) (node (lf 1925227) (lf 111057050353724) (lf 1925227) (lf 1925227)) (node (lf 3162439) (lf 9003001997752602951730) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 33538124898317) (lf 963869282075574296) (lf 33538124898317) (lf 33538124898317)) (node (lf 981902380672499858) (lf 9298167919530025418806) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315731) (lf 801715504489578504) (lf 16846315731) (lf 16846315731))) (node (node (lf 95118293082253) (lf 107212853379100) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702322573461) (lf 6715398554930970476572) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956933029675210) (lf 8265123242996786741326) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419772) (lf 111060607123476) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 98966516703378) (lf 123158389325908) (lf 98966516703378) (lf 98966516703378)) (node (lf 680003) (lf 8264961094718503436332) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 990873288258060308) (lf 1892515) (lf 1892515)) (node (lf 3473693) (lf 129754720993336) (lf 3473693) (lf 3473693))) (node (node (lf 778273) (lf 900799095412162576) (lf 778273) (lf 778273)) (node (lf 120410416439435) (lf 8855401021365870575662) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930637) (lf 945864779774967878) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490127) (lf 9002956971651933814852) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13356032135) (lf 89619861962768) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594819598) (lf 102260219002904) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6241820693) (lf 109956800544840) (lf 6241820693) (lf 6241820693)) (node (lf 16980549861) (lf 7748542312855034740744) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892706439) (lf 981879287706239020) (lf 13892706439) (lf 13892706439)) (node (lf 101717107859607) (lf 837755298235498524) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057749) (lf 9298240000213807661152) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056879) (lf 1062930883168141332) (lf 1056879) (lf 1056879))) (node (node (lf 2214797333) (lf 774698303697911824) (lf 2214797333) (lf 2214797333)) (node (lf 1026930679425286276) (lf 1080958476085723180) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241477) (lf 14966882372) (lf 15638241477) (lf 15638241477)) (node (lf 3375405) (lf 134153572876356) (lf 3375405) (lf 3375405))) (node (node (lf 999887088542466190) (lf 963849490866536464) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12249124504285601153092) (lf 900818886621462580) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1135037413930598572) (lf 1062964968028889170) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3359067)))) (node (node (node (node (lf 155659) (lf 3178857) (lf 155659) (lf 155659)) (node (lf 3691372583) (lf 783720896249823256) (lf 3691372583) (lf 3691372583)) (node (lf 16175079625) (lf 8265105214304626065460) (lf 16175079625) (lf 16175079625)) (node (lf 13577380161132323242088) (lf 6272559592575707807752) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 2885787659) (lf 109964249595928) (lf 2885787659) (lf 2885787659)) (node (lf 131953073684624) (lf 963883575726948376) (lf 131953073684624) (lf 131953073684624)) (node (lf 5839167561) (lf 9298167929425630068808) (lf 5839167561) (lf 5839167561)) (node (lf 16443580601) (lf 127552744914956) (lf 16443580601) (lf 16443580601))) (node (node (lf 3422724115) (lf 1135007172595253302) (lf 3422724115) (lf 3422724115)) (node (lf 102816351084699) (lf 1008892084881096732) (lf 102816351084699) (lf 102816351084699)) (node (lf 138553297944732) (lf 828739303625916428) (lf 138553297944732) (lf 138553297944732)) (node (lf 3219847) (lf 120957419880486) (lf 3219847) (lf 3219847))) (node (node (lf 8043618171440365453450) (lf 6641602564839673528336) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1646665) (lf 7600869301964008489006) (lf 1646665) (lf 1646665)) (node (lf 7584161895) (lf 882798991828877354) (lf 7584161895) (lf 7584161895)) (node (lf 3391803) (lf 1062940778772791334) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3424627) (lf 1597587) (lf 1597587)) (node (lf 90068884532266470469812234) (lf 95662612267032) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033618214931) (lf 927841584031563830) (lf 50033618214931) (lf 50033618214931)) (node (lf 1990771) (lf 111059801817096) (lf 1990771) (lf 1990771))) (node (node (lf 24740957921293) (lf 131952334995480) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538930286643) (lf 1135039055815114776) (lf 33538930286643) (lf 33538930286643)) (node (lf 104576584825608357357961242) (lf 1008926169741606988) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315707) (lf 9002920912068589207564) (lf 16846315707) (lf 16846315707))) (node (node (lf 46731190542357) (lf 117660831105100) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723570810925) (lf 7379508371979579588652) (lf 68723570810925) (lf 68723570810925)) (node (lf 942181) (lf 1004396185324437524) (lf 942181) (lf 942181)) (node (lf 3490065) (lf 111062620389426) (lf 3490065) (lf 3490065))) (node (node (lf 88521223348365) (lf 810727102864588816) (lf 88521223348365) (lf 88521223348365)) (node (lf 13490495625) (lf 927837185985052718) (lf 13490495625) (lf 13490495625)) (node (lf 16040960235) (lf 1004411581708681284) (lf 16040960235) (lf 16040960235)) (node (lf 3293511) (lf 945863679390810172) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (node (lf 1351112876580225036) (lf 1135006070465789976) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 6241820755) (lf 8855337977568157040698) (lf 6241820755) (lf 6241820755)) (node (lf 2007157) (lf 8707691939896383438856) (lf 2007157) (lf 2007157))) (node (node (lf 774698310208405636) (lf 1080953531236483100) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1098979476296319124) (lf 8855220867485170778140) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956382669815962) (lf 1135024762163740756) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792886373586534460) (lf 129752305074196) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1237015) (lf 138551552344148) (lf 1237015) (lf 1237015)) (node (lf 1728707) (lf 900814488574951468) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 1099000914557960212) (lf 1990851) (lf 1990851)) (node (lf 3440927) (lf 13556596796) (lf 3440927) (lf 3440927))) (node (node (lf 516111) (lf 8265042144118633463824) (lf 516111) (lf 516111)) (node (lf 1053962173196812426) (lf 7379517383576880857140) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 110016382146554406048989228) (lf 1062958370959122502) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3227987) (lf 9003074065242245660740) (lf 3227987) (lf 3227987)))) (node (node (node (lf 40133852209159) (lf 963877532305375248) (lf 40133852209159) (lf 40133852209159)) (node (lf 11745419407) (lf 109956263641112) (lf 11745419407) (lf 11745419407)) (node (lf 64327672045637) (lf 1080973869248512072) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135041812513980596) (lf 9002956938666584981512) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10035172900632860393480) (lf 1135001675037114412) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1107986675685277846) (lf 900805693018800156) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 68725987057693) (lf 9127583752) (lf 68725987057693) (lf 68725987057693)) (node (lf 974959) (lf 8117450179329202356244) (lf 974959) (lf 974959))) (node (node (lf 3825410057) (lf 837748699420622864) (lf 3825410057) (lf 3825410057)) (node (lf 47834057990151) (lf 8855364991469339918380) (lf 47834057990151) (lf 47834057990151)) (node (lf 1099008067021611204) (lf 14966931530) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3522861) (lf 127556905664586) (lf 3522861) (lf 3522861))) (node (node (lf 6509830173) (lf 1134986279256752144) (lf 6509830173) (lf 6509830173)) (node (lf 1695823) (lf 8855337974269622157364) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 1099000919389798492) (lf 7584211047) (lf 7584211047)) (lf 3178845)))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 900814488306286616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131956429406408) (lf 8855446060660679245876) (lf 131956429406408) (lf 131956429406408)) (node (lf 1657395039200723048) (lf 7748299118475156291592) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10403029131) (lf 13086851096) (lf 10403029131) (lf 10403029131)) (node (lf 63225878437907) (lf 119852807913496) (lf 63225878437907) (lf 63225878437907)) (node (lf 5839069209) (lf 981897974504865868) (lf 5839069209) (lf 5839069209)) (node (lf 16510681272) (lf 7231889365801174908940) (lf 16510681272) (lf 16510681272))) (node (node (lf 10134659219) (lf 1008908582051905594) (lf 10134659219) (lf 10134659219)) (node (lf 102816283967642) (lf 8265105201110486532124) (lf 102816283967642) (lf 102816283967642)) (node (lf 778327) (lf 891789698409218060) (lf 778327) (lf 778327)) (node (lf 3318163) (lf 101166478721066) (lf 3318163) (lf 3318163))) (node (node (lf 33537050976269) (lf 8264916043329066860560) (lf 33537050976269) (lf 33537050976269)) (node (lf 7047028807) (lf 8264952088618760306734) (lf 7047028807) (lf 7047028807)) (node (lf 16175145191) (lf 882803389875388466) (lf 16175145191) (lf 16175145191)) (node (lf 3350935) (lf 8707746006181656166450) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3309941) (lf 1409359877) (lf 1409359877)) (node (lf 129204227498123) (lf 1008901980485435416) (lf 129204227498123) (lf 129204227498123)) (node (lf 102158438002440724053245970) (lf 8265069186607118663734) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7718199347) (lf 129751499767816) (lf 7718199347) (lf 7718199347))) (node (node (lf 80999653353768227677749252) (lf 138551552344088) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 64324987412501) (lf 7600833263271384809500) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733439131) (lf 1135039055815114828) (lf 121510733439131) (lf 121510733439131)) (node (lf 9298289549712696230074) (lf 9003074034455920082956) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 83418980840616371656237074) (lf 138549404860492) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 516155) (lf 7896017206044386557996) (lf 516155) (lf 516155)) (node (lf 1892581) (lf 882786897200971796) (lf 1892581) (lf 1892581)) (node (lf 3293461) (lf 129754318340146) (lf 3293461) (lf 3293461))) (node (node (lf 720662262378037388) (lf 8043591143241168617488) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 50033081294923) (lf 1080959575597350958) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943819) (lf 1004418178778546244) (lf 16040943819) (lf 16040943819)) (node (lf 3244363) (lf 7453376426261984362564) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9597689991) (lf 89619861536784) (lf 9597689991) (lf 9597689991)) (node (lf 11611234445) (lf 927841584031383576) (lf 11611234445) (lf 11611234445)) (node (lf 51132995625029) (lf 1135009369000869946) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724936101522781798484) (lf 1044909887320457224) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1140973579) (lf 819749701120606252) (lf 1140973579) (lf 1140973579)) (node (lf 65424633258023) (lf 810733700471226396) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057755) (lf 1080987063388209236) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664527069) (lf 8560036929110215540756) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5838921751) (lf 1135024764781297750) (lf 5838921751) (lf 5838921751)) (node (lf 97926090784102505085681668) (lf 8043681230626878980140) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315726437) (lf 14966669354) (lf 7315726437) (lf 7315726437)) (node (lf 3375401) (lf 15838576700) (lf 3375401) (lf 3375401))) (node (node (lf 1319063) (lf 79170474967056) (lf 1319063) (lf 1319063)) (node (lf 42336231399437) (lf 7896026217641687826484) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127639725) (lf 1004423676739420234) (lf 139104127639725) (lf 139104127639725)) (node (lf 3359063) (lf 8707854105766852788298) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4899086345) (lf 1134996725959720976) (lf 4899086345) (lf 4899086345)) (node (lf 131403384938639) (lf 981894675969933336) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 8043708267617806041160) (lf 1761367) (lf 1761367)) (node (lf 2023667) (lf 666609714691473420) (lf 2023667) (lf 2023667))) (node (node (lf 1224996691971784712) (lf 1135002774548742190) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 3825655861) (lf 927827290380402716) (lf 3825655861) (lf 3825655861)) (node (lf 68725718491165) (lf 909801897895477256) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056431) (lf 8707773011286746021908) (lf 2056431) (lf 2056431))) (node (node (lf 6107144219) (lf 79170474541072) (lf 6107144219) (lf 6107144219)) (node (lf 98531217821732469624815622) (lf 1080958476085788716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 14967079004) (lf 6912794663) (lf 6912794663)) (node (lf 3457327) (lf 127557442535506) (lf 3457327) (lf 3457327))) (node (node (lf 10805813393) (lf 774704900767711256) (lf 10805813393) (lf 10805813393)) (node (lf 16040714443) (lf 981883680853688372) (lf 16040714443) (lf 16040714443)) (node (lf 7449731119) (lf 6124949611188743929864) (lf 7449731119) (lf 7449731119)) (lf 3375457)))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 7046897673) (lf 963864884028997656) (lf 7046897673) (lf 7046897673)) (node (lf 1080987069697294480) (lf 837769591886659638) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16175194349) (lf 9002677715489687502856) (lf 16175194349) (lf 16175194349))) (node (node (lf 13624270987) (lf 117653515821080) (lf 13624270987) (lf 13624270987)) (node (lf 100617462112403) (lf 981902372551442456) (lf 100617462112403) (lf 100617462112403)) (node (lf 6510157849) (lf 117653516222540) (lf 6510157849) (lf 6510157849)) (node (lf 8389615675) (lf 7748515293456293724172) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013723795) (lf 109964249694280) (lf 12013723795) (lf 12013723795)) (node (lf 1126002723126591642) (lf 6641611587432091074604) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1827031) (lf 945832893937762316) (lf 1827031) (lf 1827031)) (node (lf 3326217) (lf 120957688315946) (lf 3326217) (lf 3326217))) (node (node (lf 85837127537679366701088780) (lf 7379481334988652527632) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4899512329) (lf 8264961095818015064110) (lf 4899512329) (lf 4899512329)) (node (lf 132506789388489) (lf 909828286174543928) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227973) (lf 9002920932959310135346) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 900818886352863256) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 120410953375891) (lf 1080963973643927606) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662547) (lf 6789149491433807593480) (lf 16443662547) (lf 16443662547))) (node (node (lf 81000834017453136398098436) (lf 810737553593761820) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 64325524299797) (lf 8264916049926136627228) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003407855819) (lf 1080977167783460942) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366077) (lf 101165002326036) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 99516339626131) (lf 1080977173353726030) (lf 99516339626131) (lf 99516339626131)) (node (lf 1507488) (lf 9297969755648862617644) (lf 1507488) (lf 1507488)) (node (lf 1876131) (lf 909808494965243924) (lf 1876131) (lf 1876131)) (node (lf 3473689) (lf 108863999754296) (lf 3473689) (lf 3473689))) (node (node (lf 990878240020267148) (lf 819734302119346192) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 99740291179273090748661770) (lf 981880382318870574) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15772246187) (lf 1062957271447494724) (lf 15772246187) (lf 15772246187)) (node (lf 3391821) (lf 8707773037675025088580) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208351879) (lf 783715955024183312) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 1080963973643681816) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 1135009369000935482) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676543674628493180980) (lf 7748515291257270468616) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5301985295) (lf 94568939356204) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 819740899725983772) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605901) (lf 8855446079352376918102) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105000063196) (lf 7305712375291212873748) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 14429642887) (lf 1135026965952036954) (lf 14429642887) (lf 14429642887)) (node (lf 125907571875973) (lf 927836086473424940) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693637) (lf 14966784056) (lf 7315693637) (lf 7315693637)) (node (lf 3195179) (lf 115461874925636) (lf 3195179) (lf 3195179))) (node (node (lf 1269903) (lf 1134986279256686608) (lf 1269903) (lf 1269903)) (node (lf 59929625468997) (lf 9297978767246163886132) (lf 59929625468997) (lf 59929625468997)) (node (lf 1135039063399416036) (lf 1099000918181838922) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3178841) (lf 9003074072938827055186) (lf 3178841) (lf 3178841)))) (node (node (node (lf 79174032212100) (lf 94560953065496) (lf 79174032212100) (lf 79174032212100)) (node (lf 16174669997) (lf 113254932774936) (lf 16174669997) (lf 16174669997)) (node (lf 118211661586583) (lf 1008916274136907848) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880279) (lf 8707529812508821061644) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731940489) (lf 1008905283517022260) (lf 9731940489) (lf 9731940489)) (node (lf 12416639157) (lf 1008892084881031196) (lf 12416639157) (lf 12416639157)) (node (lf 139103322218715) (lf 990866691188293640) (lf 139103322218715) (lf 139103322218715)) (node (lf 1958111) (lf 9003001981259928535060) (lf 1958111) (lf 1958111))) (node (node (lf 10537361547) (lf 1080943082922508304) (lf 10537361547) (lf 10537361547)) (node (lf 127008023060679) (lf 8265123224305089069100) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257831) (lf 15839518828) (lf 15638257831) (lf 15638257831)) (node (lf 3326259) (lf 134155183489116) (lf 3326259) (lf 3326259))) (node (node (lf 15100813457) (lf 900805692213133336) (lf 15100813457) (lf 15100813457)) (node (lf 16040714383) (lf 927840484922605620) (lf 16040714383) (lf 16040714383)) (node (lf 16175194287) (lf 7231754255613330292744) (lf 16175194287) (lf 16175194287)) (lf 3490145))))) (node (node (node (node (node (lf 155653) (lf 3228003) (lf 155653) (lf 155653)) (node (lf 1400995) (lf 1008892084880637976) (lf 1400995) (lf 1400995)) (node (lf 16175079631) (lf 1008905279020630068) (lf 16175079631) (lf 16175079631)) (node (lf 16040714415) (lf 8707493781512778776584) (lf 16040714415) (lf 16040714415))) (node (node (lf 109960827576452) (lf 98966985670680) (lf 109960827576452) (lf 109960827576452)) (node (lf 1974445) (lf 131948912148504) (lf 1974445) (lf 1974445)) (node (lf 1108007568553853078) (lf 8855401035659521736776) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577896681) (lf 107761535320076) (lf 16577896681) (lf 16577896681))) (node (node (lf 1187977) (lf 981884785264377910) (lf 1187977) (lf 1187977)) (node (lf 33539064422427) (lf 8265069172313467502620) (lf 33539064422427) (lf 33539064422427)) (node (lf 123160135155868) (lf 9396019212) (lf 123160135155868) (lf 123160135155868)) (node (lf 3162371) (lf 11140562982) (lf 3162371) (lf 3162371))) (node (node (lf 12550627467) (lf 702640711807500304) (lf 12550627467) (lf 12550627467)) (node (lf 8486430125394151096454) (lf 9298239971626505338924) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 945847187588923430) (lf 15503777959) (lf 15503777959)) (node (lf 3506487) (lf 765703200144965670) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 810743593928343576) (lf 1400875) (lf 1400875)) (node (lf 50033483997203) (lf 8265042165009354391606) (lf 50033483997203) (lf 50033483997203)) (node (lf 16175177961) (lf 9127297032) (lf 16175177961) (lf 16175177961))) (node (node (lf 15944059559947) (lf 123156241842200) (lf 15944059559947) (lf 15944059559947)) (node (lf 8929061900174174208146) (lf 1135026961187029016) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1794139) (lf 981902372551442508) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 7748542315054057996300) (lf 16980599003) (lf 16980599003))) (node (node (lf 1220629) (lf 5637767203) (lf 1220629) (lf 1220629)) (node (lf 68723570860077) (lf 8264925065921484406828) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709958095008) (lf 9932890132) (lf 123709958095008) (lf 123709958095008)) (node (lf 3408145) (lf 11945869362) (lf 3408145) (lf 3408145))) (node (node (lf 86322065875085) (lf 9297942718657935556624) (lf 86322065875085) (lf 86322065875085)) (node (lf 13490512009) (lf 900815588623450158) (lf 13490512009) (lf 13490512009)) (node (lf 7315742795) (lf 120952655151164) (lf 7315742795) (lf 7315742795)) (node (lf 3211591) (lf 7748515317645549535288) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 3473789) (lf 13221601413) (lf 13221601413)) (node (lf 59927477723179) (lf 981883680853491736) (lf 59927477723179) (lf 59927477723179)) (node (lf 1089988771729391762) (lf 900822185156345914) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315699) (lf 7231925392399170682888) (lf 16846315699) (lf 16846315699))) (node (node (lf 95118293049477) (lf 963877533110681628) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702591025301) (lf 783712102170083356) (lf 134702591025301) (lf 134702591025301)) (node (lf 8191345281055680184474) (lf 981902372551442516) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 115458653700116) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 98966046916740) (lf 131952334995540) (lf 98966046916740) (lf 98966046916740)) (node (lf 1614019) (lf 837764093791649836) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 1004423673115541524) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 134152767569976) (lf 3490077) (lf 3490077))) (node (node (lf 221199) (lf 7600959357463881646096) (lf 221199) (lf 221199)) (node (lf 1053962173398212802) (lf 8855446057362144362542) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727060930605) (lf 990900776048754758) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539279) (lf 8707854102468317904964) (lf 3539279) (lf 3539279)))) (node (node (node (lf 7305658333200028598407) (lf 927831143100301328) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745452199) (lf 963872580610506776) (lf 11745452199) (lf 11745452199)) (node (lf 7852433477) (lf 963880277192048712) (lf 7852433477) (lf 7852433477)) (node (lf 16980549813) (lf 8707773004689676255240) (lf 16980549813) (lf 16980549813))) (node (node (lf 13892968591) (lf 1008900885470511148) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669479) (lf 8264979100320919928860) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555767837) (lf 630578720997998600) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056863) (lf 1098959680723976212) (lf 1056863) (lf 1056863))) (node (node (lf 31337759285257) (lf 783705503086870544) (lf 31337759285257) (lf 31337759285257)) (node (lf 125357547602052) (lf 1135001672419475500) (lf 125357547602052) (lf 125357547602052)) (node (lf 16443613413) (lf 13288333382) (lf 16443613413) (lf 16443613413)) (node (lf 3391789) (lf 127556637229126) (lf 3391789) (lf 3391789))) (node (node (lf 1318945) (lf 981863889644453904) (lf 1318945) (lf 1318945)) (node (lf 12249124496039062568972) (lf 900818887158333492) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1135039063399366828) (lf 1099000918718709842) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3391835)))) (node (node (node (node (lf 286739) (lf 3211625) (lf 286739) (lf 286739)) (node (lf 819750800901554310) (lf 810742494416699416) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15101141137) (lf 8855401024664405458996) (lf 15101141137) (lf 15101141137)) (node (lf 13577380161132323242088) (lf 6567707497755597504520) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5033271307) (lf 5100560408) (lf 5033271307) (lf 5033271307)) (node (lf 1466419) (lf 1008919572671741976) (lf 1466419) (lf 1466419)) (node (lf 5839167513) (lf 9298239987019668127816) (lf 5839167513) (lf 5839167513)) (node (lf 16510779624) (lf 129751768203276) (lf 16510779624) (lf 16510779624))) (node (node (lf 5570207763) (lf 102265520750650) (lf 5570207763) (lf 5570207763)) (node (lf 138001260109995) (lf 1080949679992766492) (lf 138001260109995) (lf 138001260109995)) (node (lf 138553499295900) (lf 76972189777932) (lf 138553499295900) (lf 138553499295900)) (node (lf 3260675) (lf 127554489745446) (lf 3260675) (lf 3260675))) (node (node (lf 1286173) (lf 7379472327789397770256) (lf 1286173) (lf 1286173)) (node (lf 4899528773) (lf 810743596075876398) (lf 4899528773) (lf 4899528773)) (node (lf 7584161893) (lf 891806191083634730) (lf 7584161893) (lf 7584161893)) (node (lf 3440955) (lf 7453367404769078444074) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7158066364012550996100) (lf 3178869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532267569981440010) (lf 927837185984806936) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 63228026183699) (lf 100061195894838) (lf 63228026183699) (lf 63228026183699)) (node (lf 7852679251) (lf 115457848393736) (lf 7852679251) (lf 7852679251))) (node (node (lf 42333143965709) (lf 131948912074776) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638579221) (lf 6641602571436743295004) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608357357895706) (lf 1135026961187029068) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250203) (lf 8707809035685718540300) (lf 16846250203) (lf 16846250203))) (node (node (lf 46732801155093) (lf 119857706909772) (lf 46732801155093) (lf 46732801155093)) (node (lf 68723570810909) (lf 810742496027377708) (lf 68723570810909) (lf 68723570810909)) (node (lf 942183) (lf 828743701672427540) (lf 942183) (lf 942183)) (node (lf 3522833) (lf 115460666966066) (lf 3522833) (lf 3522833))) (node (node (lf 121506840682645) (lf 7600869285471334072336) (lf 121506840682645) (lf 121506840682645)) (node (lf 15638012041) (lf 95663149383726) (lf 15638012041) (lf 15638012041)) (node (lf 16846266603) (lf 909834883244310596) (lf 16846266603) (lf 16846266603)) (node (lf 3342663) (lf 1044942872669356092) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617319431) (lf 3383707) (lf 2617319431) (lf 2617319431)) (node (lf 1351139265865949226) (lf 837769590141796376) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 5704933445) (lf 9298059835337991585850) (lf 5704933445) (lf 5704933445)) (node (lf 68727329415253) (lf 882780298319200264) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 774704907479523466) (lf 1134996726765027356) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 134152566751380) (lf 6715425576528734748700) (lf 134152566751380) (lf 134152566751380)) (node (lf 1810525) (lf 1008926169741606996) (lf 1810525) (lf 1810525)) (node (lf 139105067245805) (lf 134150351650836) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3691192343) (lf 981902379597906006) (lf 3691192343) (lf 3691192343)) (node (lf 1613893) (lf 7600959372857044434988) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 11140849702) (lf 1990819) (lf 1990819)) (node (lf 3473695) (lf 14093533244) (lf 3473695) (lf 3473695))) (node (node (lf 778255) (lf 8855337954478412857360) (lf 778255) (lf 778255)) (node (lf 8634058124478159274122) (lf 819754093328646196) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110016824868412175078228012) (lf 945866978798223434) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3277139) (lf 8707773038774536716358) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1140924421) (lf 981874338628845584) (lf 1140924421) (lf 1140924421)) (node (lf 16040452263) (lf 927851479636181016) (lf 16040452263) (lf 16040452263)) (node (lf 51132995510293) (lf 1135017065582264392) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 81373255860236) (lf 2023543) (lf 2023543))) (node (node (lf 10035172900632860393480) (lf 810743601377476654) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1107986675685179542) (lf 8265042150715703230492) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 68725718556749) (lf 14966390792) (lf 68725718556749) (lf 68725718556749)) (node (lf 909407) (lf 8707745989688981749780) (lf 909407) (lf 909407))) (node (node (lf 84626873552489231146975240) (lf 900799095143333904) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 98531217821735768226848834) (lf 963864884029325356) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892455) (lf 14093639762) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 129755928952906) (lf 3359023) (lf 3359023))) (node (node (lf 2214797329) (lf 8265123208911926280208) (lf 2214797329) (lf 2214797329)) (node (lf 12322920488879339945998) (lf 9298059832039456702516) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211023) (lf 1062977062656868447) (lf 7584211023) (lf 7584211023)) (lf 3244381)))) (node (node (node (node (lf 1204357) (lf 3260781) (lf 1204357) (lf 1204357)) (node (lf 3825524745) (lf 94563100622872) (lf 3825524745) (lf 3825524745)) (node (lf 123159128375440) (lf 9298167918430513791028) (lf 123159128375440) (lf 123159128375440)) (node (lf 1657395039200706664) (lf 8117233999950018412552) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 11476770955) (lf 113262784528408) (lf 11476770955) (lf 11476770955)) (node (lf 92487031301390908245950482) (lf 123151745450008) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510256201) (lf 1008919572671742028) (lf 6510256201) (lf 6510256201)) (node (lf 16376463544) (lf 7231925394598193938444) (lf 16376463544) (lf 16376463544))) (node (node (lf 10403094675) (lf 1080966176089964602) (lf 10403094675) (lf 10403094675)) (node (lf 137451504287914) (lf 8265123215508996046876) (lf 137451504287914) (lf 137451504287914)) (node (lf 778319) (lf 909804095509356556) (lf 778319) (lf 778319)) (node (lf 3326211) (lf 11408998442) (lf 3326211) (lf 3326211))) (node (node (lf 51129237020685) (lf 8855211853688846254096) (lf 51129237020685) (lf 51129237020685)) (node (lf 4899528713) (lf 8855247898978539700270) (lf 4899528713) (lf 4899528713)) (node (lf 132506789404873) (lf 909824987639660594) (lf 132506789404873) (lf 132506789404873)) (node (lf 3547567) (lf 8560181060790966075442) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3342709) (lf 4630585349) (lf 4630585349)) (node (lf 102816082649227) (lf 1080959575597105176) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020455122562727954) (lf 963870381587464246) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 111830139851395719213236274) (lf 134149546344456) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 81000834017446539126980612) (lf 774708756574732316) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538930286613) (lf 774704903452196892) (lf 33538930286613) (lf 33538930286613)) (node (lf 138003542139083) (lf 963883575726997582) (lf 138003542139083) (lf 138003542139083)) (node (lf 2072701) (lf 91269397528596) (lf 2072701) (lf 2072701))) (node (node (lf 83418980840614172431630340) (lf 113262784577614) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 516151) (lf 8043591158634331406380) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 1004410478975811604) (lf 1925349) (lf 1925349)) (node (lf 3326229) (lf 134152364916786) (lf 3326229) (lf 3326229))) (node (node (lf 8117288054694580748428) (lf 8264952072126085890064) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 58829979639883) (lf 927837186387722286) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943787) (lf 990899676537126980) (lf 16040943787) (lf 16040943787)) (node (lf 3260747) (lf 8707755023276515573828) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10134560903) (lf 107212047581200) (lf 10134560903) (lf 10134560903)) (node (lf 15906218155) (lf 100061195714584) (lf 15906218155) (lf 15906218155)) (node (lf 64327672045651) (lf 8265069188806141919290) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936101522781798452) (lf 1062924286098374664) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1140973575) (lf 837764099630121004) (lf 1140973575) (lf 1140973575)) (node (lf 93694038668630720082395158) (lf 8264952078723155656732) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332555816989) (lf 1135030259721961556) (lf 53332555816989) (lf 53332555816989)) (node (lf 1139548161054703836) (lf 8707610881700160389140) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12282159251) (lf 1135024766928781398) (lf 12282159251) (lf 12282159251)) (node (lf 97926681079912863791333380) (lf 8265042159511796252716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 14966734898) (lf 7852597349) (lf 7852597349)) (node (lf 3424553) (lf 16375513148) (lf 3424553) (lf 3424553))) (node (node (lf 1319055) (lf 963849490866470928) (lf 1319055) (lf 1319055)) (node (lf 59929625469003) (lf 8043600170231632674868) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104396091621) (lf 1044946171204460618) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408215) (lf 8707908148962381332554) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4899151881) (lf 85764256006168) (lf 4899151881) (lf 4899151881)) (node (lf 1071952929991475342) (lf 1008916274136809496) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5839151175) (lf 8265069196502723313736) (lf 5839151175) (lf 5839151175)) (node (lf 2023655) (lf 7231790286609372577804) (lf 2023655) (lf 2023655))) (node (node (lf 1224996691971768328) (lf 819754099167117364) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 3825655833) (lf 85767544733724) (lf 3825655833) (lf 3825655833)) (node (lf 105181121531399715726983244) (lf 1004413776705437704) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2056415) (lf 8117513229723985657876) (lf 2056415) (lf 2056415))) (node (node (lf 3959644179) (lf 963849490866044944) (lf 3959644179) (lf 3959644179)) (node (lf 98531217821735768159698950) (lf 1135001672419541036) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040927463) (lf 15570108511) (lf 16040927463) (lf 16040927463)) (node (lf 3506479) (lf 134154512400466) (lf 3506479) (lf 3506479))) (node (node (lf 1319069) (lf 783712100156669976) (lf 1319069) (lf 1319069)) (node (lf 13893197967) (lf 1008905279020564532) (lf 13893197967) (lf 13893197967)) (node (lf 16175194347) (lf 6567671468958578475016) (lf 16175194347) (lf 16175194347)) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 1204359) (lf 1204359)) (node (lf 162731479318536) (lf 981879282806915096) (lf 162731479318536) (lf 162731479318536)) (node (lf 131956429357200) (lf 7896044233139708969014) (lf 131956429357200) (lf 131956429357200)) (node (lf 16175194345) (lf 91268592222216) (lf 16175194345) (lf 16175194345))) (node (node (lf 11476885643) (lf 117658683621400) (lf 11476885643) (lf 11476885643)) (node (lf 133603213615283) (lf 1008923970718318616) (lf 133603213615283) (lf 133603213615283)) (node (lf 1549291054145634376) (lf 119852807913548) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 8255332411) (lf 8117450174931155845132) (lf 8255332411) (lf 8255332411))) (node (node (lf 14161207443) (lf 963880284506996808) (lf 14161207443) (lf 14161207443)) (node (lf 33539064504365) (lf 7379481350381815316524) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827023) (lf 1004418175020449804) (lf 1827023) (lf 1827023)) (node (lf 3178765) (lf 127554758180906) (lf 3178765) (lf 3178765))) (node (node (lf 85837127663781805736280084) (lf 783705505100316688) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259970569) (lf 837765193303277614) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241481) (lf 945857083193573432) (lf 15638241481) (lf 15638241481)) (node (lf 3260741) (lf 8117513246216660074546) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 8633913990596238000266) (lf 98961147199512) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 133605092909203) (lf 1135007169977679926) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662515) (lf 747672308961034248) (lf 16443662515) (lf 16443662515))) (node (node (lf 86321394720907) (lf 819744752848519196) (lf 86321394720907) (lf 86321394720907)) (node (lf 11363716799950966136882) (lf 8855211860285916020764) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 120410684874907) (lf 1135020364117213262) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329235005) (lf 9932603412) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 99516339626117) (lf 1135020368882270286) (lf 99516339626117) (lf 99516339626117)) (node (lf 565315) (lf 7379517379178834346028) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1004413777510744084) (lf 1925351) (lf 1925351)) (node (lf 3490073) (lf 111063023042616) (lf 3490073) (lf 3490073))) (node (node (lf 990879889489035404) (lf 819734302656217104) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 99740291233316286277107722) (lf 1008901980485746734) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 9224444023324234301610) (lf 1062972120760156228) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359055) (lf 9002920942854914785348) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355835527) (lf 810737552788455440) (lf 13355835527) (lf 13355835527)) (node (lf 11142112669538808283150) (lf 1135007169977434136) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327135158293) (lf 8265105217603160948794) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936101521842143284) (lf 8707745983091911983112) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 9731956875) (lf 927836092177694764) (lf 9731956875) (lf 9731956875)) (node (lf 101717107957927) (lf 8264961085922410414108) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398229021) (lf 9298167937122211463254) (lf 51133398229021) (lf 51133398229021)) (node (lf 139104597410012) (lf 7453286327881157722132) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 14429905047) (lf 1135030262339436640) (lf 14429905047) (lf 14429905047)) (node (lf 125357748953282) (lf 94563637755948) (lf 125357748953282) (lf 125357748953282)) (node (lf 7852564549) (lf 778300) (lf 7852564549) (lf 7852564549)) (node (lf 3244331) (lf 120959433146436) (lf 3244331) (lf 3244331))) (node (node (lf 1826971) (lf 927820693713305616) (lf 1826971) (lf 1826971)) (node (lf 51132458639373) (lf 7379535397975390371892) (lf 51132458639373) (lf 51132458639373)) (node (lf 9298240007368016167084) (lf 990907373118521426) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3211609))) (node (node (node (lf 900799099506311300) (lf 94568939094040) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433745) (lf 5637767192) (lf 1433745) (lf 1433745)) (node (lf 135804116066455) (lf 1080973869248577608) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880247) (lf 91268860657676) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731940489) (lf 1080962877555081268) (lf 9731940489) (lf 9731940489)) (node (lf 1515703) (lf 1080949679992700956) (lf 1515703) (lf 1515703)) (node (lf 123709890977949) (lf 1004423672310235144) (lf 123709890977949) (lf 123709890977949)) (node (lf 137455464202462) (lf 9003074038853966594068) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 12550643867) (lf 1134986279256260624) (lf 12550643867) (lf 12550643867)) (node (lf 127008023109831) (lf 8855419034664868462636) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 16375513183) (lf 16040911047) (lf 16040911047)) (node (lf 3375413) (lf 129757942218856) (lf 3375413) (lf 3375413))) (node (node (lf 1843361) (lf 85767007469592) (lf 1843361) (lf 1843361)) (node (lf 8781650092016033906830) (lf 8265069185507607035956) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 7453115184498247565320) (lf 16040943823) (lf 16040943823)) (lf 3514795))))) (node (node (node (node (node (lf 90119) (lf 3309923) (lf 90119) (lf 90119)) (node (lf 1466531) (lf 1080949679992307736) (lf 1466531) (lf 1466531)) (node (lf 15101190289) (lf 1080962874132299828) (lf 15101190289) (lf 15101190289)) (node (lf 8855513644349823500462) (lf 81372987424776) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1006739467) (lf 100066497314840) (lf 1006739467) (lf 1006739467)) (node (lf 16174653585) (lf 138546787221528) (lf 16174653585) (lf 16174653585)) (node (lf 9076798001593970114710) (lf 8265123239698251857992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577896633) (lf 111060070252556) (lf 16577896633) (lf 16577896633))) (node (node (lf 1319057) (lf 1008906383028650038) (lf 1319057) (lf 1319057)) (node (lf 94905178124558541550665754) (lf 963856087936303132) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232520860) (lf 14966423564) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3187075) (lf 107763280150566) (lf 3187075) (lf 3187075))) (node (node (lf 14698111115) (lf 702640712344371216) (lf 14698111115) (lf 14698111115)) (node (lf 8486466154191170060422) (lf 7379508373079091216430) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266164902) (lf 990883183862710310) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522871) (lf 801731997163995174) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3506545) (lf 1597579) (lf 1597579)) (node (lf 32438747504683) (lf 819750793317302296) (lf 32438747504683) (lf 32438747504683)) (node (lf 63227623530515) (lf 8855337975369133785142) (lf 63227623530515) (lf 63227623530515)) (node (lf 1974509) (lf 107761266884616) (lf 1974509) (lf 1974509))) (node (node (lf 42332338626571) (lf 123158389325848) (lf 42332338626571) (lf 42332338626571)) (node (lf 8929061901273685835922) (lf 1080987063388209176) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398278219) (lf 1008923970718318668) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 8117477196528920117260) (lf 16980598971) (lf 16980598971))) (node (node (lf 29139004465171) (lf 10939433036) (lf 29139004465171) (lf 29139004465171)) (node (lf 68723570860061) (lf 6715425585324827770924) (lf 68723570860061) (lf 68723570860061)) (node (lf 843877) (lf 14966489108) (lf 843877) (lf 843877)) (node (lf 3440913) (lf 107764085456946) (lf 3440913) (lf 3440913))) (node (node (lf 121506572230805) (lf 6715425569931664982032) (lf 121506572230805) (lf 121506572230805)) (node (lf 128106595147913) (lf 8855337970971087274030) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742763) (lf 129749620613180) (lf 7315742763) (lf 7315742763)) (node (lf 3227975) (lf 9002893914660080746552) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221666949) (lf 3506557) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964941) (lf 1008905279020367896) (lf 59926403964941) (lf 59926403964941)) (node (lf 1089990970752647314) (lf 900822185693216826) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16309182643) (lf 8707664918298619166728) (lf 16309182643) (lf 16309182643))) (node (node (lf 6346382602072256233604) (lf 1008892084880695324) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101167217918100) (lf 783712102706954268) (lf 101167217918100) (lf 101167217918100)) (node (lf 9224371956933029675162) (lf 1008923970718318676) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 120956211920916) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 810733704834072708) (lf 131954482479188) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1630403) (lf 837764094328520748) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 1044916484390510612) (lf 1925315) (lf 1925315)) (node (lf 3522845) (lf 13153894460) (lf 3522845) (lf 3522845))) (node (node (lf 778267) (lf 900799095949033488) (lf 778267) (lf 778267)) (node (lf 981897982089117834) (lf 9298167915131978907694) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129722466349) (lf 1004423676470984774) (lf 62129722466349) (lf 62129722466349)) (node (lf 3162451) (lf 9003002007648207601732) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1122313) (lf 89619862028304) (lf 1122313) (lf 1122313)) (node (lf 11745452175) (lf 1008908577555300376) (lf 11745452175) (lf 11745452175)) (node (lf 5704818709) (lf 981894675969966152) (lf 5704818709) (lf 5704818709)) (node (lf 16443547829) (lf 9002920909869565952008) (lf 16443547829) (lf 16443547829))) (node (node (lf 7600842263877932630150) (lf 1008913530458210348) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669463) (lf 900805692481929244) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725987057741) (lf 666607518017028104) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007727) (lf 7453367392674450538516) (lf 1007727) (lf 1007727))) (node (node (lf 1677893641) (lf 810727101253746704) (lf 1677893641) (lf 1677893641)) (node (lf 1630279) (lf 927836086876094508) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 14966898758) (lf 15906676933) (lf 15906676933)) (node (lf 3457325) (lf 134153707094086) (lf 3457325) (lf 3457325))) (node (node (lf 2214830105) (lf 1008885487811330064) (lf 2214830105) (lf 2214830105)) (node (lf 12249124504285601153036) (lf 8043681235024925491252) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1957999) (lf 1044956066809110620) (lf 1957999) (lf 1957999)) (lf 3473755)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981531652258) (lf 819749693805658136) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16174882961) (lf 8265123228703135580212) (lf 16174882961) (lf 16174882961)) (node (lf 1657386792662171752) (lf 666607515668217864) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5033517067) (lf 10939367448) (lf 5033517067) (lf 5033517067)) (node (lf 32439284441139) (lf 1080977167783411736) (lf 32439284441139) (lf 32439284441139)) (node (lf 6510272585) (lf 113255335444556) (lf 6510272585) (lf 6510272585)) (node (lf 135256306679992) (lf 134149814779916) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 5570453523) (lf 102265520816186) (lf 5570453523) (lf 5570453523)) (node (lf 138001260109979) (lf 1134992876326518812) (lf 138001260109979) (lf 138001260109979)) (node (lf 794719) (lf 882782499154460684) (lf 794719) (lf 794719)) (node (lf 3285391) (lf 129753513033766) (lf 3285391) (lf 3285391))) (node (node (lf 33537051025421) (lf 774698305845559312) (lf 33537051025421) (lf 33537051025421)) (node (lf 57729259987013) (lf 7896017207143898185774) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161865) (lf 909820589593149482) (lf 7584161865) (lf 7584161865)) (node (lf 3506491) (lf 8707746001783609655338) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 3195253) (lf 1089541) (lf 1089541)) (node (lf 102816082665643) (lf 95663149137944) (lf 102816082665643) (lf 102816082665643)) (node (lf 102158438020456222141603906) (lf 963870381587398710) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679219) (lf 120955406614536) (lf 7852679219) (lf 7852679219))) (node (node (lf 42334217707533) (lf 131954482479128) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538661834773) (lf 7379472334386467536924) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733439179) (lf 1080987063388209228) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250171) (lf 8707854071681992327180) (lf 16846250171) (lf 16846250171))) (node (node (lf 46732801187861) (lf 123156241842252) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723570745373) (lf 7600869300864496861228) (lf 68723570745373) (lf 68723570745373)) (node (lf 942187) (lf 81370236289044) (lf 942187) (lf 942187)) (node (lf 3522835) (lf 120958225186866) (lf 3522835) (lf 3522835))) (node (node (lf 121506840682637) (lf 810727103401459728) (lf 121506840682637) (lf 121506840682637)) (node (lf 1044945627757707400) (lf 963865983540887598) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726091) (lf 1004413780731969604) (lf 15906726091) (lf 15906726091)) (node (lf 3162443) (lf 1098986069003108412) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4764803079) (lf 3506559) (lf 4764803079) (lf 4764803079)) (node (lf 1351139264859291660) (lf 900819985864507416) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 7852433491) (lf 927843783054819386) (lf 7852433491) (lf 7852433491)) (node (lf 68727329415221) (lf 945830694041911304) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 774704907278172292) (lf 783720904101576748) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134152768102548) (lf 7379508363183486566428) (lf 134152768102548) (lf 134152768102548)) (node (lf 53332555817045) (lf 1080983764853276756) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067245789) (lf 747678906030800916) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5838675991) (lf 1008923977362178134) (lf 5838675991) (lf 5838675991)) (node (lf 46734412161093) (lf 900814489111822380) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 14966636582) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490079) (lf 14764703804) (lf 3490079) (lf 3490079))) (node (node (lf 86441664369572614215221262) (lf 9298059812248247402512) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 51132458688581) (lf 7600878312461798129716) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104396091627) (lf 1004418179181199434) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293523) (lf 8707908146763358076998) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1677860873) (lf 1008895936393117712) (lf 1677860873) (lf 1677860873)) (node (lf 16040452239) (lf 109956800512024) (lf 16040452239) (lf 16040452239)) (node (lf 64327672045589) (lf 927851480038883400) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986798647) (lf 6124985642184786214924) (lf 7986798647) (lf 7986798647))) (node (node (lf 1224988445433233416) (lf 819750800632234030) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1107986125593821334) (lf 8855337961075482624028) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 51132995575837) (lf 882780300131205128) (lf 51132995575837) (lf 51132995575837)) (node (lf 115457138689183988937637950) (lf 9002893894868871446548) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1946378259) (lf 79169937670160) (lf 1946378259) (lf 1946378259)) (node (lf 98530627489893313900199942) (lf 981879282807242796) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274567) (lf 14966997074) (lf 7047274567) (lf 7047274567)) (node (lf 3408175) (lf 134153975529546) (lf 3408175) (lf 3408175))) (node (node (lf 6509830169) (lf 9298140877041540218896) (lf 6509830169) (lf 6509830169)) (node (lf 12322920488879339913230) (lf 927840484519936052) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584210991) (lf 5460866824533992112136) (lf 7584210991) (lf 7584210991)) (lf 3277149)))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 1335429) (lf 1335429)) (node (lf 7046897703) (lf 927836086473162776) (lf 7046897703) (lf 7046897703)) (node (lf 131955221397648) (lf 9298239976024551850036) (lf 131955221397648) (lf 131955221397648)) (node (lf 132507192107241) (lf 8559955857719852957704) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13624254603) (lf 10939432984) (lf 13624254603) (lf 13624254603)) (node (lf 92487031319405306755432466) (lf 131948912214040) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6510256153) (lf 1080977167783411788) (lf 6510256153) (lf 6510256153)) (node (lf 2056315) (lf 7305793435686459179020) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 1135009371618508858) (lf 12013707411) (lf 12013707411)) (node (lf 137451504287898) (lf 8855446047466539712540) (lf 137451504287898) (lf 137451504287898)) (node (lf 1843423) (lf 909804096918732812) (lf 1843423) (lf 1843423)) (node (lf 3482023) (lf 107763548586026) (lf 3482023) (lf 3482023))) (node (node (lf 51131384569877) (lf 6641611572038928285712) (lf 51131384569877) (lf 51131384569877)) (node (lf 57729259986953) (lf 9297969756748374245422) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257865) (lf 1062947375842844722) (lf 15638257865) (lf 15638257865)) (node (lf 3178821) (lf 7748542335944778924082) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 6862972516324592599178) (lf 1135002771930857496) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102158438020456222074355730) (lf 981884780365381686) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577896691) (lf 6272640657369000624136) (lf 16577896691) (lf 16577896691))) (node (node (lf 81000834017453136398098442) (lf 783715955829489692) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 64325524332597) (lf 7895981168451274506268) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510733373595) (lf 981897974504915022) (lf 121510733373595) (lf 121510733373595)) (node (lf 70926889492541) (lf 93468420816916) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 83418980840616371454885892) (lf 963883583041880142) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 516143) (lf 8264952087519248678956) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 891794096455729172) (lf 1990885) (lf 1990885)) (node (lf 3375385) (lf 12348522552) (lf 3375385) (lf 3375385))) (node (node (lf 990879889489084564) (lf 8855247882485865283600) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 99740291233317385855918146) (lf 8855364992568851546158) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846250187) (lf 1004423676336767044) (lf 16846250187) (lf 16846250187)) (node (lf 3293515) (lf 7748542345840383574084) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11208302727) (lf 734172510832263184) (lf 11208302727) (lf 11208302727)) (node (lf 15906218125) (lf 963870381587218456) (lf 15906218125) (lf 15906218125)) (node (lf 51132995624981) (lf 1008908577555513402) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936101522781667380) (lf 1098953083654209544) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 3154255887) (lf 900814494413422636) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407855654) (lf 8855247889082935050268) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605909) (lf 1135039055815114836) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105000128748) (lf 765693304540315668) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 14429642899) (lf 1080983768276009050) (lf 14429642899) (lf 14429642899)) (node (lf 97926681115941660810297348) (lf 8855337969871575646252) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 12348547128) (lf 7047258181) (lf 7047258181)) (node (lf 3522857) (lf 108864805060676) (lf 3522857) (lf 3522857))) (node (node (lf 1826977) (lf 1008885487811264528) (lf 1826977) (lf 1826977)) (node (lf 51132458688525) (lf 8264961099116549947444) (lf 51132458688525) (lf 51132458688525)) (node (lf 139104396091565) (lf 1062960569982378058) (lf 139104396091565) (lf 139104396091565)) (node (lf 3424599) (lf 9003074068540780544074) (lf 3424599) (lf 3424599)))) (node (node (node (lf 79791760533807327459983364) (lf 89620666875928) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433773) (lf 1080973869248479256) (lf 1433773) (lf 1433773)) (node (lf 103367511432038389123694614) (lf 963880277192114248) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023639) (lf 7453151215494289850380) (lf 2023639) (lf 2023639))) (node (node (lf 9731956877) (lf 837768497676632116) (lf 9731956877) (lf 9731956877)) (node (lf 3825639449) (lf 963856087936237596) (lf 3825639449) (lf 3825639449)) (node (lf 105180088500219139439820828) (lf 945830694914506760) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2023663) (lf 8707809040083765051412) (lf 2023663) (lf 2023663))) (node (node (lf 6107389979) (lf 981863889643962384) (lf 6107389979) (lf 6107389979)) (node (lf 118211393167559) (lf 8265105209906579554348) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577798375) (lf 15571083368) (lf 16577798375) (lf 16577798375)) (node (lf 3522863) (lf 127558113624156) (lf 3522863) (lf 3522863))) (node (node (lf 15100813469) (lf 810733698323546136) (lf 15100813469) (lf 15100813469)) (node (lf 16040714439) (lf 1080962874132234292) (lf 16040714439) (lf 16040714439)) (node (lf 16175194343) (lf 6789032397843495747592) (lf 16175194343) (lf 16175194343)) (lf 3440993)))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 1335431) (lf 1335431)) (node (lf 162734700691494) (lf 1008900880973791256) (lf 162734700691494) (lf 162734700691494)) (node (lf 1728595) (lf 8264979114614571089974) (lf 1728595) (lf 1728595)) (node (lf 16175194345) (lf 93467615510536) (lf 16175194345) (lf 16175194345))) (node (node (lf 13624369291) (lf 117660831105048) (lf 13624369291) (lf 13624369291)) (node (lf 6863008549520194945170) (lf 1080981565829988376) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12691792315561036808216) (lf 123151745450060) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 8255135803) (lf 8560172032700990390284) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013756563) (lf 1008916278633300040) (lf 12013756563) (lf 12013756563)) (node (lf 33539064504349) (lf 783720898263105580) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843297) (lf 1004423672578670604) (lf 1843297) (lf 1843297)) (node (lf 3293453) (lf 129753781469226) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663781805736280076) (lf 783705505637187600) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7047028745) (lf 837765193840148526) (lf 7047028745) (lf 7047028745)) (node (lf 16175145161) (lf 990893079467360312) (lf 16175145161) (lf 16175145161)) (node (lf 3293509) (lf 8560235103986494619698) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000343173) (lf 3375485) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695749628042) (lf 927840484519739416) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605361344659) (lf 8265105215404137693238) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880275) (lf 8560036922513145774088) (lf 16577880275) (lf 16577880275))) (node (node (lf 95118293049483) (lf 837759151358033948) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716973740181) (lf 9297933718055750565916) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003407855771) (lf 8043744299713359953998) (lf 138003407855771) (lf 138003407855771)) (node (lf 68726792364093) (lf 107762072190996) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 810733704834072708) (lf 117660831105108) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 581699) (lf 819749695282135084) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 945837291984273428) (lf 1990887) (lf 1990887)) (node (lf 3375389) (lf 115461069619256) (lf 3375389) (lf 3375389))) (node (node (lf 270363) (lf 837748700628860944) (lf 270363) (lf 270363)) (node (lf 99740291233317385788735498) (lf 1080959575597416494) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941613) (lf 1099000917779185732) (lf 1941613) (lf 1941613)) (node (lf 3408207) (lf 8117513256112264724548) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11208417415) (lf 819744752043212816) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594852390) (lf 900822184887795736) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6241820741) (lf 9298167921729048674362) (lf 6241820741) (lf 6241820741)) (node (lf 16980549875) (lf 9002893888271801679880) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892722831) (lf 94568939421740) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957911) (lf 7379535384781250838556) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605853) (lf 8855446081551400173658) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056891) (lf 8707691946493453205524) (lf 1056891) (lf 1056891))) (node (node (lf 963870385950048390) (lf 1135039058432458864) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 109964384813188) (lf 963864884029259820) (lf 109964384813188) (lf 109964384813188)) (node (lf 15906709733) (lf 1826876) (lf 15906709733) (lf 15906709733)) (node (lf 3309867) (lf 127556503011396) (lf 3309867) (lf 3309867))) (node (node (lf 1237135) (lf 7896134284241535614992) (lf 1237135) (lf 1237135)) (node (lf 59928551661581) (lf 837768491838160948) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080994218402152620) (lf 1004423677276291154) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3277145))) (node (node (node (lf 900799099506311300) (lf 94562496643096) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1974447) (lf 117653516156952) (lf 1974447) (lf 1974447)) (node (lf 1108007568553951430) (lf 1135017065582329928) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781975) (lf 93467883945996) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805715085) (lf 1135006073083625524) (lf 10805715085) (lf 10805715085)) (node (lf 1515701) (lf 1134992876326453276) (lf 1515701) (lf 1515701)) (node (lf 139103053766813) (lf 1044909887320743944) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067569) (lf 93469628776486) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698127515) (lf 6346382602065745772560) (lf 14698127515) (lf 14698127515)) (node (lf 127008023044231) (lf 9298140892434703007788) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911015) (lf 16376389748) (lf 16040911015) (lf 16040911015)) (node (lf 3359031) (lf 134155988795496) (lf 3359031) (lf 3359031))) (node (node (lf 352291) (lf 85767544340504) (lf 352291) (lf 352291)) (node (lf 15101190345) (lf 8855364995867386429492) (lf 15101190345) (lf 15101190345)) (node (lf 16040943791) (lf 7748263089678137262088) (lf 16040943791) (lf 16040943791)) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p31791 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8de10282368477081411d4239840a08e2261c51909850d761a2835c879b0d241e643c786920f1a1e2c34907893fb61038fec88830d2c22042138406084a107c203041d08f6102823c9fdf08147f7429f840e0a7a151c207054511261a5844888870d2c221420d840608321c3c347070d121e28d8486890b146c24244838a36120a153c207054d0a8610382a0854b081c152423f840a08fa1c4c34707110e161a3838487030d1c1c04383868e0e0a1e4c34907910f2e1a483ca888f0d2c223447f8a3611fa240c51b0901149628b85248997146426544c78a32131a262c5190989132628c84c89fcf0d247f350db868e436a85dc34b2175429e10290a6a043146c8105049840e41227fec0451ff943e60238ffaa1ef00fc85f813ea1eb1fdc39cc8390e711d263a481cea1e700ec1ab475590721d523c0c8390f0143c60be81b2a1df1964876c35721d71e7c41950e984ce026411d4753a0da1d4a873c0af1ff143960d9817f0a05438e3998832a1c3173c2ea854ea1bf061c0a150dd80ae018c1d742738dfa09cc0f150db80c616141c44357867a0d5a86cc44f08d2119477450d78d4a13fc36c44458696111286ac17103393efe22e8fbea1a707ac3ff819d0e8f1e543a350d18d4e0c52728c0ab20c6066a707cfdd1eb63afc22b8f5c86c701041b14e018bee17d42a74df9818606ea0cbcdf91c02065c0cc8dee9c0338540c98e009bf3383c6fc81951ca1433e02b803f00f5433613282389d570f441ef8eaaa1973bbc2288fc29fb33bec7e3845b1fb1432637886d4888b191c22250c782f602fc0d9444582461112862d04d2172153a3b0c7930ec137ce71e8e09032637ca861c119088d430601f8141217f007403d50bd80ae084a85dc5190a36110285cc5830afe1bf214ac201052942de1a58119088942d635383169fbb3f74236845b1ee142ce1a58444a16300fc04050af840615ec107501381ae0cd42f7870320b6184c3b6d0130ed942b606b8262a1571a9c18c50a982fa06e2853c5bb014208f2115c501083902ce04585a70166429c1154ea78c0617fc2a74353867a0d4a115c1ff011608aa750c3af07ee0e2274ec9c315ce02ac5a54759848e1d6274cce991d423a741e88eae9d433a6475383cf1d413aa61ce855706ad3a9e1ea8e999d523a9c1ed8e98a14f403c38e50a58de21a4a850c6ff0d8940061a085a9200242827e2c3d707a63f12851c039213d42860ff808f0455427e2ad83588eb30f7c2ad85a7067a07fc045803904561d641ac479f8fe21e7a399c7f10e651cd63c98734a13b14f429f86b2a13714d429b86b28e33161438c5099825e067284bc1fd067542562f7833701ae0982849c8411086207a848c50f0e0614827f1c0c3017e3f8c02d802ca11f156435d85cca11b034437e508b868e147428d8388a1131a2437e508782ce11a409a5085811e08a23bcc83b0ef1420e84185c50b8e32c2841cb610b862e0a840c54f0cbe176a83fc12308910b6619a82d8a0fb12242488a7ca0f700d41aa5079868e01740728388a0ef0b7438c50758912124454c5073812e0f1a838c17f02f60f1a837c51b0bca00b40bc81e2a0db21343b6506b8fea41a6421874081a31a8c350854e819b033400980d08423080c1085067812e0f2238cc2030e3141962db83c9078a0094354854ea0c7071407850618d4a13fc36d505f82e612b282ec5ef0c25416e2f7820b04c5416604b83caa0af157c2d785de8ff71ff43fd50558d42197c36b50538086405c01650518d3e05dc183504f8d5e41362fa86fca097146435886fc86c3011c1b050498c8e048c15141bd8c6e19d42a741bb837607440de50478ae601441b95045875a01fa821c03d01fa0322820c6a70df940fe35c83e10b9940f63838796a06b00f481a503b820a01ea81cc0fd00f540de06381a50356078a81ac0fd019540ce1aa85cd20631e6c409c837102540a635d865a8eb340a43ac502f807a4092816c68302ba0baa815c10500fd1ebe3d7902990761e5a813c01b002601fa812c0fd00f9408e22e810d026d4086341815d0905407e34286fc829301141b041438d4a131a042c149002a050a041c0850022020a80dc3492035407680b813ea03716ec05083c8a0331abc18a5017822a044c0f150158a3a18141fe4f1b848a3c6a7f1c1a5035602fc0f181130406032401681a503563f8a7f5c20705863faa3d5c7f10f55404e426881c8f4720ec3d7475b8f4a1d6a383c7070f45404608b8144a01f20ec3ac500d848a3d1a1b2c56706c91f363d287b08e1f1c3c3e6480d8ade0dc2385c70b1019402e08c8140a013008c0a047a58e161e921afc34506bd401e1a28362a00b0e8c2d05003868a0d92800c3bb0e261d7a7ffc6ff0c253ff62b1834507520d827fdc3450ad20d923dbc117028d1c4e38987b68ebb20dc3ae4ff983de143c03785211fef03d47fac7f90e53209439445e582ae056c01645e18bca14d42f04ff382b205540164ff18b9202bc1f3471980c6084a0e5c1cb038a1a6c18486c70f12213441f47178bde1c0c28880d703e214843f987f90e321c5c3f18729104612b407883d90c213fbe04c8267047d3fb615f8117054503ae05580ea9fd7045c31e82a29fd3074c0ec81b89fcf05ec0bf83ca9fcb07540ed81b89fc7017c0f14fe1808a0d927efc043028d3f76226845f1de9) (ReplayFast.packedGroup 6 0x45ca8b2d16501e1469e01e80c68e2b1c548d2c73902d9468e0f5913ea3431a64363519fa31206728cec03f00f91f063e087f8a3370a3c8285199822e0a7a8cbc15d09091e1e3c386ee8397089c0e550c58e0243128cac34b069213128c9c17d036d464633882d88f8b1bfc0f485c501564202397c72f0f89463e897816c900b054c3388804a31b440c079518b8e8e067a8c4c7450f1d20fe2e2883ea30f1d1c362474189d61d020bac175060d05be39087a0824f049c0b751858d5e08c418c5183a10e01ea8c0c04106bd45fe2c08386a2fb05fc27e81b8a287450c1f6517b8d4608f23f2c7e50fe945e60f6917780de03ca8bac0d901e145ce2f680d9210145c62e19144a2df17bc82d876d0c2145b60bc817b005945ae0bf81b8a2d318ec85b51678b1e01cc307872d01e94596394874a8f7f1f943df51638b1e01cc877514f82fa42aa38bc5ef01ae1fcc3fc906d0e52206c84a914f01e11a7e0bb869f0e2d458637886da90331c8440c515fa27a43ea8aec1190289456e33d86fca2b30ecc8abc5f307d9455635583170c83190437e51538be609828a8c1f52151453e1238610a29b00e405c514ba0da42528a4c6af0631451e35284fb0db5451606b85ef2101450e88180f0852b0c9c14a514181ae03c289fc4eb0e02148289ec7f910361ca43f9906d01ae17bc89dd05d104a08640795139899a1b6a89bc5b1047144d62b49006a26701c40795131808a0d7a897c7390e4d44b68368722a0d71a7c1d984ac9fc7036c1f747798e5a03c2337c4eb0b9517c635884ca82df05bc0ce45cb83d602ac87d906b0ff2071439480f08613143426442958d3605c419984eb0e0207ac28787f30fea1e24834880906120c1c0ce819f0d8e1b147f1808b0b4e18bc08580ad0b96204480787790ea208a414a866f0be2200a889c5ed2225212602180c88e9341a43a447478e8e2122895c057042143168628520a25315ec10851278ace0d72892c17f0991448e2f683eca24316141c3511f8d3212b288cc793108d41ae0f5906a8fc31cd43f0483f8dfe446487d41cb8d361b1c0e5883f223b41b4130511b83121ac4264461582560672307c6150dc6183a88cc7f50ff2202440d91178d8e44563738610a0d743ec835819ea22703641f651118e5203ca887c19f20d61482886c6a50991442e05885c704a14426843807ea20f1484882c7fb104d440e3de8722a203041404150ff8b1e4172414c5f304c51d5e3ab8828a1df03cc3968612a19b1c3c3ce50cb8d3212aa862c6c710121fd2856d0fb1fea03ca851c7fb0a41427e03780ab01e93fde0f880af1fee1482843c05300aa078a388c7110e991dae3b58848a0c7418c0cf50859fee43ea402c1cf1009420607886110e5b1cb4414507b807a031c832c01b00f5417e2ae90eea09b0ddc242503f8d321fc281bc0d901e540ce091864705494006008801d028d3f8e36285590d8d3f1610190c49d53010c7f14e5183d23942428c043206d213e2b29080909b0cf4819471789a21c5a059c2470165212e86c90ca908700cc84348418ab240fa075c1e901d520f61ec8fc490770f7c8514839806a3aa241bc6a3209920c604790009057080c8664825866e42b2411c33d213d203619e907a8ffb16a484247f18a22417a3f4c33f10191e561a4906484c30cdc130422d83fe08b2114c1ff04510efe1a083be8a43143c290436d867e0db21b9c33f06e50b6e19a82da84c70cdc131425d866e09721ddc34107750b5e19a82d685ab0cd416a425f866e097a14bc201052d0d5619e835486a30cf41a84359867a0d62219c34308650dbe19f836e86e30cfc1b84375867e0dd2217c343085d10de1a1843688630d0c21844ad8a2212b21f6c51507d912a628884a88e5f1e5439741118f2a04423c3c7950f0d1dde3ca87768ed71e543b547578f2a1d5a396c7950e59073e3fe81ce8e8b1ff43a247c38ffa1f0a3c9c7fd0fd11cae3fe872a8e7b1ff439e400f8f26003a3c8c7930f211c863c987208e371e4c38d477b8f261dea388c7f10e211c7e3f8871e8f9f1fc43e7481b904a208a3e0c8250f811dce41287728ecf20943b34635907218d23ebc8390fad202642188408fcb210c3f247bb90861eea3c5c8430f151d9642187649007213440147e3909a1f8a3e9c84d0fa51ef642687bc8f1321343c4477f909a1dfa403c81b10611fbe40d87ee8fbf206c3ef47ed906e1fb23d9c8370f651f7641e87dc8ea320ec3a8470590761c123e3c83b0f8d1bbe42886ee900b213c377480390961bba31ac82b0c6914c640285309003200c2984751900214c23a7c8090a611d364038530839f1d3c0e7474b8e9a073a397c751039d1c563a581ce82231cbc088400f8e2a003a388c711001d1c36386800e8e131c2400747058e0a003a3a0c1eb0a1e14843fa88430e8205c40ce88410d361b143f9884d0f120acc18350fd808e400a183c333060d0c2619983088957144425544778a2611da1f7c51507dd0ee61a083b8877b0d041de43b786820eda21ac343086943a610290e886cb0d141b250df8a32437a1b1c34506c5050e28c8142a17b080c85e4fe1868a3f82861c34b218541de2c29076a1f707c48485071869241c2839c34920e541fe323907ea0b30d2482c505186664142833c34920cd411e19f904686c30d141b04149868a05221fec51d07f9)) (q (ReplayFast.packedGroup 6 0x371a950c63d022e0b0c152529f8a321474839452d8e0e1f1c21984310a5a0ecc1b65267a3da145c0eb81dd0a3243e4933529d892e32d294dcc77092231ea94cc04506ca4a52386c70f0e194a5e0c68084a52b1bd428b85190dae140a949c6d325114a462b390fca51f0f4c1ac4841848e21021e6c5190a3a02842dd83cca51b18f4152528b8d6a141a944c5170a32140a943c48f148d4a1628c851d078e0f1400992838a6a400a93ec5170a3249f2940c51b0a3241fa93fc3dd06b12826504927f154613ac552527f89aa137c554527d95262a5426a89fea4f7075c19d52798c7a19aa8a9c0db22a549de0f5926fa4de148293ac49f24e71f743cc52718e0643ec937d1050c2549b602b803f207549ae28d851924c949a631d90baa4cf06cc28252658232110a83fc34b20fd498e28c851d24c316bc1e2525f80b20e0a92ec5012391496e35881890631495e2938356a243018c8904a099406282450252558af649628f7ce210566381a421c57907091cce3998842a047107c26691ee908701040238e068e670d6c1ae8041005e0434399862d08ba389481187310f8e210a811c2bb0326408a928c6a5098547be26184a707ae3272814c5b10bbd3d9e29f82129e7b189c2ef4f338b5e0f22760c6530b861642421c43300820e8423a8e28906716ec1e54733808238d21adc0450082011c2b4856706b6158c02684510e651fa613282108fa3140c0bf850c8f9f05fc2654733889e3b32026c0130fa201347038e6d1d9614d476687331d82492476183d9073e318a399c62d072e318c1ec8ec307960f2425283eb06e21ea43878475085d0eee04685a524a101362a8802f0026004402683bb1c6637c43998e24877715447b387cf0c5a04342a887e907760acc4218832877714d42998f330f921f2c3d287b307760f6479583c907e20fac79483718ade0e5c0278370877714cc63183971e520e1492483eb1e5602342d283ba9e6710cc21a8473094a0e1c1e58f2924aa3caa419c83324ad1fa63168f3305661fa441991ee8fd3043442147cf8a66086c10c87cf1e86496478747cf8432086c316810d0a6a1544299873320521fa478282dd04223cec12d8265070e492478984731e7a07fc12387fd08661f3c3af50298a66084c7824733857640a40c988330e66408a3f4c397009e318c1ec925b07960f2425283eb086a48143f4525b9e7a0b7478452578c5a47ba92ac3d9072e318a421c73310853d9e7b38e8d24aa495a92cc2dd0425495e41a90291d0549567b3810d0e6a210a929c6a70dad3d9e15d8e82809b0134747406b880e0e12026cf811c6a00bc00a80130022043429b85350a6601341cf83d91ede0f2c1e49249094a0fac7b38475009e1fa49028430809b04341a18c63124a0e5c7b38385070e0fc41f584731ede02342d283bb0f721ed439a800f0e1e013403584331e2204d43198f3505520a8c16e8f45056a3d52928c3d90775493e2e18c7c8fa314dc299802f002a0044764841f24a20e1c2399021249e3dfc086862d08661f4439a813505520acc1518f30a4a33d9492883951c614946537924f82ce38c2926c3df06a9492e33486d6a3831a0c8e052498a6a14cc1f88385248f006c1e452458046033a921c63b248312bc861523f8046032a91ec103019948ee087863308691dee369874f8aca19aa14bc2970ef61d3a91cc3f1012e12bc1e3523784ae032a91ac7050e6148ce00d80caa3fb00f48fe5231802a008c064522fa19a10ca814c45d0c5a40a2916c2870b4148ae2e19080a4530e641ab5025807a4092913c05900f9489600a80232447040c06448418b4e2102910c7cd0775487e31d90b2a43b18ec2a7521b8a8a08fa90cc53d0bb5485e8e9876d104948562d79066a427004400e8144a42316ec050823ea41f0054801520d8a7a0f22905c0112005480e08582b32406438e8718842a40715541599202a4130dcc2968432a40f10cc902c70f0f511c263d28708a40718bc8f752018b3e1a328ffc5af20b147f603e91fb803603228fcc629082547de2b7836ca3eb12bc82c51f38c4a17828f8c56906c70eac1b1502580b240928f7c4690cb147b62b48fe0a3d70ea41ae51e98ac60d728f3c1230c8e0a9a3bbc5af0bb51bbe3bb86eea3cb1dcc3a551e383623f7a8f0c095046d477e1cb856f23bb013c1b951db8af20e1a8ecc56321f9475e31d90c2a3ab015c10651d38bde18425eecacf17da0c9c5ee51d18a7e0e1421ec43d090d190632286408d8f1a6c36351cf8b62176a8abc0db22ad47360c486b1098d0c1e0b8869b060d472e38084d30a4147260fb8524a38f07c48ba51c58ce2054c16d478d8f021e327f9cff3005a0a6c17550838bda1842829c095040a414a76fce4b02ce3b7a671cce321062e02671d08319c6172465751c38b8a1b2a8e0c15d090d28262698a089fa705e40d94fb99d3220f47dc83df1fa546fe090811d03c546f61d58041010143d687a816ca37706e4854817b047946e61d59180a36f139c27484e1161d46d60be81e2a36705f418c50eba1d6194a8c8c153232146c62d8823aa13305f485a44d982e6136484c51af83d21bfc0569170a2771bfc0f884e322bd1d0e2f780d70e7e1d0c8368729103644ea831c1e90e561d1483151ab815a46aa8d6c1e90e0613948af51ab83d244fe89f91a99fea03c28b9c70303e2) (ReplayFast.packedGroup 6 0xd9c1d74f69822e0a8a7aec12d156902ee05d8f5d07aa3d6205dc3d107b63da205bc0bb000602da95ac3a700b2210a91ac3ad01053a1e7438f5907b23a12743c3df07a23a1a7ebc095019504de91a81369d673f2c7eb83d31d652d161908b44a567046c15152b183e606ca957c3f320cd4ab602c8384a557006c11d52a9813a08ea754c2031d51427e0f4909e909b156c42649258072249290bc5ef242d470e37f91c28e830c843a052a588ca4a9294ac55b25294a2e2ba928a9bbf07c46ef528f80724a3a26ac55709a949fe01c927ea2b3036c8ac506b82ee41aa337c32f0cdd416e19b905a8b4f091c2d3443d8cf610f2183c327060d45f60fb917c8ffb07fc3fe45a78116169c11452a78736119c1ab52a58aba0e6c1ab52a3895e0f2a8cbc683232d4a6e2ba85770df91fa62bd87e8a533008c00a8101035e032294ac3d106a14a4e0bf84c6a3a300740ab91d0a51716ac2af854ea51315f41c2527d8dee146c0ad8485247701740f1522fa45e125424d8972a45f25b424b89c6a41f46f46458cd509322aa28ded1bd18fe125c53c51bd892a126c54c489f8c820a9244ec89d113e153a86dc5bb014213fc1e550bb8bfa153a6efc0d7235243ea6edc5c50dfe18421f7c0d90bda0fba68fc1fd0a4933f604f84b7079533e604a823c9623134487d483980de26423a8c1f5067517362218537241d15c61598d5489ab0e3c8794081810249a426a857124ce377a2b8c4d519d20e4c2e680810ae211d42b4851b03ae077493390f91a4e06d441c875106c633f40b38a009073349c28d836319fa059c53f47519a3e00dc056875106c633f23a8c04f02ce0dcc3a8807689ab33a42e680810a2e146c0eb81dd0a32133441c847521f206d458884d5194e137466c44d58a36146426a4b118a2e146c28c8af7162213445894839899a173404092691a9e075c0ee85891a3a0c040928ddb036a20e402b91bc907333e40b3927c8f33134c54345cda3da02062c487990602341c85d85890f32349c9358ce91ac6353c1b380810b9a0eba040cd2719d2353c19f80811aaa35bc41c84750c66043c226922ea19f1234641483999da35bc2268838a1771e646938d4f1fd60b7437c85890d25422e16082a2a10b49a46b744d589d213546524799a10a358c6ed8ce90726155c01d83570f321c2c2b885910c12145c28e8105083142166ed8ce907260d9c28b851b0b120ebc94d8ce906ce16241d78ddb072629ba81cc09504ca08da818c47518ed408e00083569ecf47b494c4ddb9bb636ce6d9846708d236fa6f5c01d1ecd36ce2288ddb24d2119c6d94ddb9bd614dc85d85691bb6159c94a4deb8a3614646f5920f088537ae2288d6e9bb7376c6f5845d1bbd376e23784571bc933a628d851d19d11d661d287589ba7015c01e90389aa70b74151801d24b135162488c009a730b14698c1b1010934ae9358d269613045c41dc043028915c628d851d0ae1205e04a823a8eb3146c28e925e8ea31c6c3d6472f8ada341a2e6c0fb219d15b628b851d0c4e0f32253c56702910f36081841886d707c4842430186d6498c1b58d771af60c042e683cd1a56154c9428d3500720f7c2b684a706a917366bb8d7b06020dac1e68d2b1a8a17349428d348b9b0f842d382470aa600e42b68d3110990c066bd836b079a35dc6a987511ae60c049428d6286030f842d382470116154c19e80390e5e35fc9358d6f08a620ec3ac87970f421e6c18087c70e42204c95080b90b9a355426f923a8ea30f346a985a7048e154c9428d6300720f7c1cc87508b8317042c84751909a1ad494444a78b4e091c04583df0072129a397c33d08d62104818883a8e3f0aa40a2456d8ada0e3c69c416f86b205bc05c44a78a2e1464584436b86d6146428b84a70e5e35ec6b583d90ea202342d28d770aa6374c35a85cd102e1c7c05c818d0a09374e944836a9b8f04146dbc03f217e0512584c7a10f361c8440980b90b9a06349454751806200e46b191b919d91cbe2538d7b0492357a253c4a706d64a443a88b091b8e49ac6b78d77252236dc6af92930e5e35fc3ce84590c5a201c32c832b0ca5371e9488d629b6f155c6b14b098072358a3a8c36b094e35dc949929124d61d4412a8b088e5f35dc3978db71b9e11646ed4db7924a35da397c5170a3a4a3c1ab872f071634f608284148ea3146c28e8d631afe35bc6b58d53067a155c01c862d08b24a3c0ff85a90f2e1d442b8c5710ade33a66a790db1acd2c266b18d7f1ade35ac22c83d316b92be631e82c30ef524961e9839906a91cbe6e78daf19ea376c1a1845910711c160b78354885b1c142168750894f129c1b5456d8a3614741c5839d0706016467444a783ae077405181b30a2e1464282442b8e5e0fb21b5c36b08531be434643b5a4d636ca040c03f00ae02021b5cb0921f2371c2538db707a600e46bb855724d2377c04683410a36146428e8af919363274647892506b210a421583b50f2e1c143a8804b06d615b257cd269089a377a253cdc7094e117c1eb80a31a79129e1eb926901461bd428b81d703ba14646d984a7204632ac27281b915f1371e93480a31b9e374c6d783dd08a634f628b81d703ba146464e8c9f09aa06e457a4b09a4d2028c0eb81dd0a32351469e81b51a82129c6e3844b1611371e6e38d449a631afc6984dc7833234c22b6c56d2116))) (q (q (ReplayFast.packedGroup 6 0x4b4e0d8938c9fc717cc7f151d18cf64742952c03525494b0e35292f49fab1a0c7ea52af8b0a4b0a21ec5b3255d10b60ab843c86870d0c216442b8a2a10aa14bc201052d45be19b916e9d434b4c750528987ee4a229c2c61727094f0e73f8f52a7834d2412c530394324c0c5a745758aea158c2d053bf8966062a9deca1916e212445b648e78912125c50d48e18a9e2204473849111c14eee74282471e2d4e964a889590842251a73fce7f27494ebe2d983c49cff09241228e7ea74b4ebc74147578eae088a0fdc1fb08254e3e2ba8606a1b30ddc8cb484b909643649c752d9a5b2334a1b2c04106c91fb63f6879a9e334e9478c82431d133a2422c8e8ea77339f41218efea7474e8c741538fa71e3b32876c55d007611c4876865ca75b4eb49ca53b7832e06649cc4f0b9e1638ba6f9c0751be515fe2bf820ea5b34b6454b93b589122a7a96cc49725b14ece0a6814f187d441e38191070c214c36986849309322db29d6d3ad27554ec67a18e33042a3c3a9d7c24704923c529d6d37f048e4e629d5cdf1048e387a9cad3951c654ea62be83f70c0d4e9e9a2930ea74b3c5c1218e849e333c8478b84591e314e8e7a383d31e95437e86f8f32a74307e419d539f9be24e761218e1ea737159c98753999d16086473e4f0b9eee086478553979ed6086478453959e1e08647be5363859e4d8c1645393a72638c470e82171c454e4e9c9821b042a3c329c9cf0304323d029c8c55b0aae3df282fc57f04da084270dc03520bd117622e8e111c26116470d445d88ba11c422d8e6a88bb397c22e8e5aa71f116c7ba538d8086402a922c01524894e2e7af8f070432389a9c4c62d0cb54e1e7128f5104323c129c2c5752707157c2d053819906123453a526f8e0649ba9bcc6650d1949f61c0928926d24de4259927ca6ff3c7410c8efea6fb1bdc9af537b889a11947354fdb9fb63f2c2278fc09fb711342328fdaa6f34a249b4801d088d4dde01d847120bd4d4e3239352a6eb16d430353738de61b6a9b8d06d22a51f063e09156a6df2bd424b89fca6db1bec9b5d1bf0885033e00b8025019d4da637b857d26164d1a9b3c6fb259d3bd677a84591dd54d963dd881ea20b44143075363822e05029b0c6650d1d4d7e3328690830b43440c290b4a5a70d1c1a283aea3130f9c3dd87f4a0a315f496944d9863e41448c484d8a69b139c290510f8b660fcc1e24fb98df616d411f934d0132078a74cc1f1221d20f674c8fb9107a0f841ee8fbaa21f02b4274910e8c2b13c430a535d8b861b1a3c1c7730f054d6e01e80c898bf0cb462f53598b56176a9abc5d90a9d4d5640486c081db03b429053538246111a1bac4fb0da90146028837480fb00f403e5329802e009406451fb802247ea56fc32115bd4b9e99492e6a6a3074c176534f827606ca3a3c6f30dee1d1a9a6c09d26910b560a682d4a6970f4c7764fad8b864312729c63d054520c618188309c9b394c1cc839f1c99394e7d6839b1ca54d262da823ea68f15f41c041fb83f614929a2c53326894bf698492fc9d433a842be83aea68b14d430353438b660f229a0c0930122078a99fc0110026039a99ec05d07094cee2da823aa67302740f15337834a033a99aca05025e291a999c01304754cc60219009019d4cbe00d8384a65b139c2698bf2a65716d411c5329825204b456d53278b8a171c5fc48d9892e125450948d791b2235c2a74a11851e2842992c20b23894c8e2ba85a0a643007c1c24e3f841638fa98fc11723c54c7621c86489643035c590531b8a7e1514303531796ce2d741d98b6e9f8b1bcc37d86f71c023f141028207262d4c6617582e902b20842954c31525520c5a0c2c18504754c5e98b82ee833b13c40ce531783b20c6a98ac5ab0bb94c4e101820705d14c4637986d6a33f0c1c1938171233d4c3e2d585dea177180485d530d9432122c50d4ef79dee1134776530b890611fc0ad8384a6130d2c1a3847e910321f4440854e91cf2394473854ea60f06a406753059eca0e447af530389362dc2980c1671d694bfe7ae8a0d143204bc4f952fd8bca121297dc17f088d4be607381e2a5c31214970847ea0d7026411d47bfa0d61efc8ac474789960764243419d8d8a1d1c0ce52f789da194436541a18162068297ac4ff22494bce0568aaea5e3008c00e80e6a5df057417752eda5de4bb456b52ef825204ac60352ed825a2c32975c6f70d193d769758f5d15594bae094812b1661434e8698520a5d30bf434752e7959a04ac5e852e59d923dfc971c2b31e611e1e19a86710f0e4712970c157088d4b7e0ec82eea5bb0ecc5a952db8f020b6a1cbc39d072e3d5a0d0c12903414b662488cc8a5af405c0af52d58df61bdc177830b03c54b4e1bb86068ae70e4c7da43758ae60dd2968c3d110453fd60c48181088d3f560ae82ec9f93007403e40ed9fea03b2758cfd51d620f4c7e452cfa37e111a8c5c17323164682966c1bf1cc20e3472e41bf87360e547da41a3825205b20d0c1a1037e068a925c6f324951d063808740800300041aa52cb80be084a7b6cf611d1a0f4c7b652c99942171465152c78b8a171c63652c583120c6a05dc0bb1eda3d841e78f78a587018c10852bd80be4af28f7d1ef1c694b0675a82b31e014afe1e8880ca57b0b8c10952bba576389c1c68e28a5770e541cd8f56a5732cec2e18b2ca56f) (ReplayFast.packedGroup 6 0xa341478a630d4e42d4868833b03ba027413e933b23621bf434386d685af29540fc945d14820bcc16b94ab84fa28ba16bc5ef04160b5c12f424d849a52a61418a18a557092c95589fe849b0a2454b85c5049627fc1978a5504fa28bc10585ef04be1dbc3b2824ca55713cc53e47fb8a6614fc335424b84961fec54b4783841e083429e92aa84974fcc520824b1532182453e87830b8609dc50c85e1294f0cac7a9511d81b645ba882c32b107d1fee13f87fa9613441487d47fb94fa1e0e517824b15321e0c50c8283050a25cc54b80d70dfe170c8b7946b14a91e0e3c193f314811e0e1258a99065617241208f530ec7189c2f0424b83ea0cec9f98a41049625cc141827d051228645178a97295217bc53e85c70ec6298c58484cd0a022a5438191070c22070488e881c8ec717bc18e824d0ec641b412f820b294d092e9f98a4103ea0cec07483b915261fec142827f143228bc53e80d7015e1e0ca5487690eea092c130825d22a60c742f3820b1512298c52a851d21320b84820478381ae1cac3e180ef22b201cc3c18a888ff707d419d8a9729561feca5354ab94fa4fcc5208277143207d407483b915260cec05785c72956298c8a78b09044a1334280824f152a1da40f890a38e06428aa55c31d04a21d8c3c4919b294f0bf452a43b982fe4b0c27f9061036e0ee40dc47fb83ea2a5c0748a2f0516082c06b85ef04c629f43ba87fb294e2a4c0bf84ff20c2095c0dc54a7952e2c44a5354a9844a089c8a78a62a59f039431f92cea94f497454a5339846e026499c4783880229ba16bc78305ad52962748a7ca947082c06b85ef104a44b407954a185fe199434a549f85fa19e4349518f85ee01bc0f68129231e427aa4ec4b10881526e29e8545054a4c625a2c32b1689224e449888f005952669a29358a92f16bc1e552d7a5ae078aa4ac5490a76178aa49c2491d0152462e385c919ad523e2a4853b0bb552362a385390bb54f6e10293daa917465c9578fd4a91319e41755487a2da06ca9ddd3bb1ec152161058b26a9070fc495a40b9806e064c05c4ef79dee119c2288fc0a9032bd465184eb193d51fe04b9034a8fb11d48ef525f874a497aa3dc55f0c4a1772a3cc27f082d51de02280c8a8eb05fc0fb84fd036d2c2684c817d21522c240db516581ae4592a39c67708fd517617f833a8c07180c37e4187830e5172a15c03d285551c604d83c89a5f36946d0846d1a5d51be0948c04a8db15942ed546b85fa1d42a34c2f1212d519e17c9096a8c706242f8844528c551960c494638d620c5a6ddcde308b636ea8c3c6772099185627891870c2951862b4835ca87f0d242b2943ea49f31fc9278c62a8bf11a46a3545d830600b2a20c4612881516e21c867b26154fae9f5854ea8b34f3437e5457807e402aa2ac4651b71121e0ef8486a8a7076c26545f1831217c2a28d2d31b99513e35486ad0a9d5136902836ea85f1574a17544b802e00a40a0500980264022a24c5770cf6153aa23c5150a1e32e2a22c265255d000e28a85110005510e0ec8482a84b5094a16544188d2350aa1fc5af0a9d50f612b8d04a87700e4a0e87af06a950e632c87dd105d16a630d86fc811f1454288808f0b520efaa1bc5150a22144c2878cd906ee330aa1ac53d0bbd50ce33b868ca86300740a052379bc64b4c6a443b9812e010c91b40038f4e1c1c3d987970772000c1aa541d8a2a1444a0e44f58a22143c27a542f88b20d5c866942d8a22144c316842ea857025c01648238a22144c22c862d2856208a27ac6b909e950ae866842ea8531c1c1b754278a26143c0b38451093e5064a12c7c70fb5508e3ef87a8876f145428885a5076d50860b3849ea3ef145428991f6a83f1f7c24f541d811a0ee21a9c03b08b60d4c8669418a837065427b54198a22144c0868430a82f0ee43d187eaa82b013c1b743bd8b4a0ef293bc5ed09ca49da9ebc0db27ad504632f86632175503e33c86fc90670284419406380c650422ccc5990b26153a91fc015247d4c1600b802501954bce05792f2872f503c1cb9304a82728ec03789a8a82316141c2540f9c62389c1c78e28a81b01d40398966a81719fc24254099d7e0acc79354078c820a8231fc6430c7e1bf2a02c46b08e23b1aa01c57b0425136614784d8a803079c0f4896ea7ff29ac03789c28c6f18e431b86fca7fb07a419780ab033d4fee34c84d70d8120a606d8828a7f317cc9fbc20b10494fd633a86730a9d4d5e2e99356a7e70bfc3a850e1a1c219cc32f868ea7e3167c349429185220b629f6c59727d94fbe35286a10de21a3433192e106f603421e1c3c307f94fb62ce80d0a44f0e9491353eb804a0f2a9f4c65f0d194f9e33b8484887f10fc26551638bde035c8b153e58ac6401a9f0c53d0a8a4f829f1c5330a6e4c2c97093e1888e00741c253df8b021bf29eec567200d4f6e1018274a7b3429c13a53d78be6455c9e582628ddf145419b85f30dde098a990c54326414f56299853d0bb9462e0f4832f0156462a9e9c04706bd4f462db83c4a79f16b42ee53cd8b32164c06853cb8f861dd209cc0811aed04ce09c800502650e9e2bc83a70b414f262d69088a78f095481452778e0649da305c3b30bda1bfc2e184db0d32182c41387930f8612b49e2c1c507d94e6e3e892b10a194e362c7860ea54f00cc95349258aae249297ac6192735)) (q (ReplayFast.packedGroup 6 0x64449503f876640faa6dc6790d215366140807ea9af077437e54d5858a04fa174c67905d1534e0be8312886f144c2888436a9a3003c3dc83bea99f189c2ed54cd8c4a177a95fc55b257d532e81e8356a9931bc434854c78a1a20f29a8d3510675531637886d6a98713443df54c183e246a68d48520a97f189c12c41cb864a072aa5ec5ef220d529627d94a4a95b52b40d954bb8e521fe429054b985ca084aa5bc1f1220d52d61958e24a96716fc30846c78b8a1b1aa58c1d1067552be2e294a68d7f4e5478586bf270d52b60be82a6a9571cac07954a985fe425aa52c3490696494214ad1a30e820a520cfc0ad033d4c2633b9308a8b304bc328819ca32b13f48ca544d8e5603baa0fc0ad06d5471e0ec81d3036d3de60ea82749e373d3c78d8f78a32b05fc8ca512d854e0b2282fd1c7225a454a80ac491202a19dc49f501589224c2449f41e181ca40520acc2fd0cf20bac17481e102b2417c37e54098b3e50ca7b6c5c3220d3a1e7438f6ca7a313c457d53918aca177a9b8d3711d9a0ac475c5371855e0aec79a535d941a126c59552f98dfa12ec76d52f38da21bf2977c6670d293cce1f88f328a13142441e50c589d607ac86252aba8123d8a90ec34706f64874294527f8b5616b437e5249a6824be2915c63b0cd548169768a07025e29222b5c6670ad5336e24b8cdaa323055c29451098c76111a807c6f70d253e9e9c88f610aa63d7a772c65f0cc6153a770cfa71dc211947724fa788ce11a47d74fa59f4a113c7d34fa39dde11847754efd88ce119477e4fa1847608dc2dc83168e3b160433b83888a5319dc24143559d920abc798422984b64aba05ac039011602d438e8721201e1e84114852906a93e7e36987769f3b1b4ca364f9b8de21a321adc35f06b60d72306c6c1212618327cccf9900e601d44b14f99931a01bc5094f978d064bba3c6c321051e466c3c691909f2b09641454f2b84fe1062794d2f313193b762db84b507953b6e31f84468e17507c3d445c181360fd41e34373896a4f42026c1050c5210742919108801b0f7c793804d001a4f4c75c400d87b23cac0268eb907520e2c76d83d907c243e402383731f463e842ac800d1f3a046480185371f2d0dce87c83a921fa154429b92411e620e2c76d8f2d1e6a003623a856f067e113c316870b001a00241b987a90e0e1e94403880b100217043294edb809a0f6476d83a11e513b6e76e8ec127a63b6a76ed3d31db93b0692483f1200e0044009920d07091c2e316856f0ab211d421987c90f8e1c2c4168ec08f5b0fc41c240778c521072026c3d907c2013400a8023200614d403b8f2f25463caa03bc04d002a0d7c915838b2006158c1d08077086b1144796404d9f3210d4026838b24560ea41d0807780ee3cc238dc5690cd501de01b81671e523cb4027847523be04343d687350e3604c40568076809b48ac03381250b7e028c8f4835d28c20d7c0268f2c886b3e6c21a83d91f293e6e1f08f2e9f3310d41ec83e108a23cb47cbcf2f1f2b4634795443587b20f8429b9003002610d423484511f2a3e5c31d8f9a9f2b15141e58f2d0c7612bc7d144358a6e400c009835d0a8a18ac91583d907c248141c583a907423e847cc8f9525460f241e5804f1f3e0fac252810d08ea513421a5205a45614dc1ae90030026151431583d907c23cbc79583cb07421294794920525463cb2902c10d086a4814a3e522ba37238828f5c63b231b12bc223419f82e20c9c0cf515b8c3a51628a0c5350a8a19aa885c56323d52a268f681b294c711ac93f4a558a36456a44bc641054d1f9637f922a8efb14dc2ed467184d6084207ad099062e1aac33540ef81de070407a44ad81b246341f7424d8a421f94256424b8ce22a5c531910b151209344b9877d1432092c4ff80ab112e2a540f480d722821c8c394906d0ff214843718263293e082c52a510b912e4aac54a4a898ce218a454b4897849a25cc3388a9704fe28bc06b81fd081629bc28b824b13fe01cc041877d143202ac075872320da033453e84050c4e18845448e0527f2454c2e48a55112e2a623bec77d0ce34d7454a910b1432092c4ff824d12e607a413b8a2f212e035c17e8a5520b61dd4395867101e14d761268973049627fc0f4910b14324aac848870304ee44f451752ab849652944ff510b849a25cc12589ff015607a48858a99065e1bfc2e2866f152a459c53792ab20c60ffc41390831511442e12589ff26ba2a540fe945d14820ca453e81fd049a25cc12589ff0156442c3b48525099a418a9aec24d12e6092c4ff8a7d0b8e13a458485cb0b120ca4a508a4094c709fc5174897844a089c53186a720820c54170833a8efb0a1454b4671815a29f215ec6a70db509360fc945d04fa290415e8a990506286412589ff0652093411281f9145e089c53190ab21a20cec0c082fd0546295429f820b041e3c1215ec2bd29510b5e37f935c857b0af433882d7295519c62e286ff1482092c4ff832d2556093411286c72342298c92d8a9285af17bc422881b1bb5093612681f905fa0cea126c24d057b0a2454b424d849a2a641418a1914aa07e412589ff28ba290419482f3295a0b5c33686eb0ce22a4415e94ab0416097c3a9821e857b146c44b88990b12163c53793ef0dfa1a349f494110c96198c54482bd1d4e1df49b88a2ea95b07e4a2e8a410506) (q (ReplayFast.packedGroup 6 0x2212140c85b11e20a0479548f38b12184a1a5c20506950a0642d88f304fe09dc14048b3840621b69cc8df090cb233c0a293708d8f007c00b807a85030a042a488f1004a0f2429d93050bbe1b1c432886d24ba246448d88b5015e22ca48dc8f1015a07a445988dd11c617b406c83b32285246642c8857016222ce2e38e8c90db14ec00b84fb200620f2432c5490a76177c9828025079221c449c88e9015e1534014853b040a005c8018945107a4eec22684fb12ae111c45946c78d8e21c4474895f015e172474646c7923624644788207040a248443288730bda1bfc6ed8827103e1e4c404886d10ae534c433886109da0c94363486d8dfe13cc81f832f0d8e21b42a58860924302bc7464919923623c42a6853b0a92150c42c88dd11d6036437f9083104e1cac8bc888085031524478802507920a0413c81031231246e2e385c311d524662a4853b0bbe005c20690071d0d23ce42d853b0a92080c2a1820511e60a0413c85df11b6040c20681050b424eb2479c85b11e223cc48c930504f6105a48cc91910c6007c10280171236536413d88db00e64eac3138e32923723c420b48f390c6216c490932911e6230442d854d005214ec2a48205002e182448d89331a3e09dc0fe8927200613ec2ef88db28ba4eec22380ab028e119c2268e789237216c47889230bda182406c82050d6a1f14a47891a924323c4491853b002e347c27e8501125a24cc4939003081624c4a4785ed04ee1bfc102930511b617146ed93bb103e119440493fa9237096446d48f3881624c2478c0e50c0a4f6a477c53b0a923cf2476c40b00fd0a1e2eb8259050e4ca2467c54d0a7619aa441c207040a534a42dc883116e23bc42d82f51e6e216c17f891b11d922de17e820704060ba2361c6ff0b8a1b0a42dc8b710b60bf4477485b91e623c449088ed063a233c141828f10b5248617f88b7840e22dc47682c70ea2512a45bc8f311e20c7c3a888b6923b07b4037816c90b7216c103801f002e220c03d806f1c41246e47988f1040e0bf4477828f1e4924460378e2491e7081c10288f306260744a2e48f3840e0814a6990d111e622dc476832d0052005c441813f0dbf04a475e454b8312152a365c2fd1fa91b2636586df0d91231617c8750918700648ad48af83ce13ac0b4919e914f1bc4a588316914704ac0968ad0913b16e440b48999492171452548958362224e04b88489117186431b48798cea161a435cc79188e31fc63b878d1845213600c86ab0d5e16623f2c87300e624823a4c035109915ce230845f08963f0a2a5c207040a1ac418d40ed83d613a405680ec8a8f132c26286a50a1915062af85da8a7315741ab442b83e24512210c1d306750d2e9d58e3286931bcc36c42ed8cf20bb21a3c6f10db10d167598eab1f7a0f64751433383be0ff20d0c329034106fe3e1879307664f1488f419f864e4352026c1d1063100ae9aa87f480334c2400c402185e64c9200cc0210fca01344a791c9009a23142a385410a72152c44e802100560d1400c834b127e05040958fdd1dd6112c774404d8042347c4534027a146209a010d30910d6229c02684110042009c00c82850195013601080270032488c984886b0692067c445887924ba5234984886b069200840d48517068a00641a389471296246c2e1842b066606fc1c68fcf009a39821a4c879261221ac010802700321034064818d0362465492e88c307fe2264a46834506963bdc3a4834912b6170c4ac434986920d2c21083b30ae6119c7784879a61221ac43c818d1186537243cc021004e006491148699f4a11942268fa88043008498487e58a3e152c29c85470a82229ca70893e81bf037c1fe402190d200842a585390a8e150498487e5127d21a64539309129d215684a822504b11d2649e85c3127515ce1a2834706920d2ca6f442b868a0d1c1a58fc108ea3ed2199c345068e0e642b940218042102c199402180420cce756819f891a124c48d4021881a0ffc010814f091a144c2668349069624a44a388c310d224d40f480ad01b217b421589410be25294488894b066605c43a4819e885705cc1d98d150855008620683ff00560084013801906920d2c42a8893112a2264457925d294a21e445180ad084222ce1d98ea4915f226401080190056009c44988af08e60d141a588b3291a250c2e181411ded21ae2a585390a8e150449f8fb1129e1f963f288c510d6102c48e8499113921ae92e8955232a253434c892b099a152c29c8547068a15041a4834b12a252342e186ff1fb6192c9fd8847113a1e4c88884a9089a3eea3f2cfb1129e24fc2a585390a8e150444e8499123a102c4a8840d10d624ac3f283ff126d1f960f480ad0bda03643f280f112aa1c8ca5287bd129a0ecc8914fb1927e152c29c85470a8253827d7cfb1089a3eba888c4970932253c48e919507fe253449583b3126d40560f68fd180de528a7e6c0d922213ab644c888b8916222a4a1d19508160ffca46894311460d141a583b3126a24ec21085c31d5a0f4c7e04943868a0d241a589430b864e9475283df1f6d250e1a383490696250a461c34706920d2c24684931186246c8ca925d1282102c49483ff1296251ca4689350b860ecc4a1cfd108ea3f32453c8a71286405444c48a78912123445354e1892e2272a6fcfb708ea3eca6efc0ad1bbd53760158021004e) (ReplayFast.packedGroup 6 0x8140bb90d1122a232c18f892711f903b64558703050217bc07688810dc616fc883886f10c623040cc914490df03b44408283050217bc2df9107099a095c38184e909a2228442b4287850e03b2371c0ed116e21bc3718207040a05dc8688901117a05c4141828510be24243818e991205218e141886291572384076488183e207ac141885690df22dc48386e38502080c1058f0481db03b4472854d0a7615242a188df092e2202130c1eb212103b607682610502089c01280170dc6040c06346e3840e08140bb90d1117e3a0c058890c84c3081c102817721a221ca076c8ab050221bc1428289116a239442c80d711da23ec3ba82610dc603b446d48fb850a0a2442c88ed0502035c45a81eb295523b62a6853b0a92150c037888091071a9436d486f840e08140bb90d111060a0c4768913119221bc479c31f11f523b6103820502ee4344140828311da245443085ef0e064254836881d29662382476c01f002e01ec1028e1f0502081c101820511da249c45b88eb04163e0c147885d00de2212475c8bd063e23d2470c283119f081449a4287840a0a1c0bb48cd840a05dc2eb893491630c8c47648ab8482220e103820502ee43444768873924e248a438c2051e3d219610283231d2202ac058886290a74f0c08193048a97080c0829386869714ec2a1840d24590b461018629270d05de14082070052080c102801702ee0a0c1a582d111d6082c2a594d3116a249c43288d1065a04a409f8ece8a9705dc14182d105020d2c105820704062354493892111a20bbe1478f8685a30d2c177853b0a9205dc14482830bba0a0410182d10b8a082c78742d185a20d2c1408203040a245c10582271dfd0b461a582810406082c782834b02ee0a0c29d85490512177417782d1040e0814a6988cd0652249c47f42d1840e0814a6982d1040617142a589371e1d152e140820304163e2a1a5c2ef0a7615240bb828905061774103820510a6534c1a588bd1216234c197854a90a70bbc29d854902ee0a2414185dd116e242c46989390a9717147a942ef82ee0a241418281040a257c47482ef041624241a58915044e0c9478a434b840e080c102831506261bc496f42ef840e080c10282ef122a534c465832f1e090bbe1408203040a089c1928f8482ef0a041038203069624b4177828502ee21cc4af81f1116201bc24894a312a63e5c48541778d8e0bbc142834b125a214c438817712ae152c48a8207124e22ac47e806f05ee0c84721892b051e24220bbc1f10502035c28782070406233c49388ab11fa01bc17b81771c760ba4105890882ef23f44558281066e081c01480170d160bf48f78909024a04fc0a68715110605dc48a48cf840e081448c892711fa0c84196891529a6232a429c34b125a0bbc36388cf11c20a042f7885303de3db443148e189ce218a467c2810bde1c0410180d703e244f487d91a32396133445080a3228a03c42df872b0d7e209c47948a18502035c2f7820504b216fc30888270e5645e4450887708bb07d48b542ef8502096c145834b0502007c1018017119e0bbc03d845d11a61f961058e1c88bb00642a682070a76152410185431f2e2382177c8cf003e005c49988cf0502007c00b82ef124201ec22e88c50fca082c49cc90b064a24023f2c2031c3911760128017018e11746f883250fc90bbe1408207004a080c102801729a60c5418980c70de207649dc82ef126e082c485493785020cbc10588bc919f081c10288cf10b221cc49b832f064a24e249bc85900ce0a041038025040a005c48c88ed0c4a089c9e1886129a6031a467c06f10ca24dc46788b0926f019c1408207004a081400b89190c4a4f0c06394d311da089c44448ed840a3c52467c32f064a21dc103820529a62222432c54d0a7615242a188808fcb22fc055886088bb23ac4398025002e233a1a5c28104b6219422e828b11d623b420587e50695233e06388cd015637c21a5d305292a0d2a22ec86510e614ec2a48205002e0a144af85db04b2028c363900308ba01bc458445d92920a0406b854d040e00a4101801701de1c8c836905b12163e5ca3390b3119e051422e486592760a1443281fd212e145c140825b0a9a00a400f853b0a92150c10285db126e096436389190b420bf43448d1f09fa06a41d183ff25c2057c924493b90ca0a0412d828b11da2464140825b0c520a2a476c01f002e23b2432c281004a080c102801710ca24ec063893f065e0cac9dc88bb0416519c45e493f90ca24ec45a832d127b249c468493b90ca081c10294d3124e2482432c93d124e24ec037886511091d4e105905b0ea6088249ec285212e0a0449382fd1276219444288fd11ea07b4a514865840e00a400b88649277081c102885d06420cb449cc86129a6215a49bc53b0a9208142ed8935a6520962496c95d10de24b447dc92711f524b6103820506420cb448994d3119121be437892d003e005c499c07b1c4924b603788a492570bf47244929844e3c5242dc27b08310a0642d827d0501249e9f989269167080c10288b2924f081c17f944b058d22ce459939f04864dfa491c923124e235419488be924f0c7418f88b49247234447b83231175248649088d111ee0c9447f492192420c8419588d4924323ac18e891692371c74349491984064e1a478c207040a534c96193f328d6228444488872336))))) (q (q (q (ReplayFast.packedGroup 6 0x137c8c548c9815a418a2ddc4e72121028605085bb047523068ff83cb0b6e1b6a45fcf5505663c9245ec0e3005922ee06280bf0a9922ce31d8ff5216922c60f890ac8cf711fc8cb867b0545102604b80450196159c2d784090bbd22ae2a1857b0af2019401648a18d4a1b5a444c093266d06fe26d85ed037d221e37f85c3234122162738f6c9103011c8ae487d8afa4f7a00cc0191dc921de00c935690e70064a1548718032513a437c0192891061e00c818690cf0064a434865803245b2431c01927d9218600c93ee90bf00649e6485d8032438242cc01927e9215e00c94108b3300642cc4853803242ea427c0191f891f9600c928a8f1700647f947878032414a3b7c0191d4d1b8e00c8e008d8f0064754469f803242322f2c019109d153e00c906e837b00640de40d1803203422a6c0190bc900b600c802c8a9300642a745018642466a21fc4fd1a3d0a5e085862f052d10ae215888705ee23d2215c2f505e62212208d37f1c3d0d2e2cf82ef8cee1a4a168c6ff22e10a461e9943a850f14fca2d415182a20a420c1c643293905de2ae8a62828f025ca3b40ed830610fa063c67327d101fe1d08ec080f715f493e402983d6434a012c5130f0d007e0bc934e802f081400b8029048203b43138852802f03b401284090052007c10180170c52100403f9386804b03b41428177018e152401283c9258603b403d828111b6237447194c311ca07dc28084110c4e4c1414340ed80f600a41408203040a051c076822704163e12076c14701da0a0c03d80290502081c101820b1f0e0a3c49e4147818e51ac076828300f600a414082051252234a076c147018e01ec0148281040e080c9f988fd116e03b44844147818e51ac0bb80c70502051c0fa83b900f60d2c00c854d0a8614ec063817703ea0ee42a493eb028e0a0406b8177018e00a482d87750ede1cac3c5917911e1051e03d80c700520a04103820327e622dc42e885f01db082c177407b840e08140bb90d101da2184014801f002e01ec488888881db081c102817721a20a2448a890d005214ec2a4828311aa177c2e38f52805303b40818019028e081c102817721a20b4446a842b0606236c2a4853b005218242ef80c701da07cc140854d0a86005c14384cd09fe400c46f93eb11c61efc46e840311ae0d3c7498f8f07b23e32215c14705a2236c2a4853b005218242ef8207040a05dc86888d5018e03b40f982810a9a150c00b842b050e133427f900311be238c3df88dd0806235c1a7854b9f26003474a442b820603b2168c0290c12051c07682810a76152416882270bbe040c1028e7f10e10b460148609028e03b4103820502ee434429d85490bbe24342e3810310e2090c746402981da040c0a380ed005224c408286291166236a014c147018e03b40f981770a9a00a429d8549002e0414477828709fe111c80182d1028e031c10288e9128a1d44459868b1e310b4614480ec850f06ec0dc8fe7107a43e436e4147850603b60a380ed018e0a041018205050a0a1c42c8227063a2174462885f04163bfa143c0ed018e0a140a3801f002e249ca35807b050e234c18e88f4850f0a04103820304160a1c468887d051e01bc71c42878502089c18e82871109051e0638207040a05dc8688281003e080c00b886128d6222403d890100de1f92076c0ed0502081c102817721a2218406b8915116e240482d87750e5645e444440ed924e031c076814705a251ac484414781da0a041038203085622dc42f828f028d10ae07680c702ee07d41dc82d1050251ac1a5c90512061a7c92e890685a30a3c14082070406051e1058f0081db0a0442e80d711fa031c3a882f1116e21bc47a40cf8e0610aa063c34b019e152c06380ed040e425c168814711761a2c9b8434b819e081c102817721a20a0c43940cf8a9603b4067834b019e233406788cf0502031c465885701ae152c2c485bf0c1e209c395917910ed033e06388b50a9614ec2a48205019e53349e1454b8dc6152c37182030d8e4e1a371c207040a05dc86880c701da1b8c491814711764dc41418d1f0da624d2371c207040a05dc86880c7117e0a0429d854905a20a0c14488b5019e177c73f822710e10b460638857040e08140bb90d1117e03b4140820328ce1b1c45e86e310ed051e0148017028d031e06382d1124e21744318029002e219c0a3812f1d79218e06382d1040e08140bb90d110c20c7c493885c818f0a0c07680c710ca0a24431840711b921960768177019e081c10290d10502080c432890d01623a0c49193b90416519c48048658502089c458486391b6081c102817721a22354140853b0a92177c8a388e309ba1efa063c2d1040e08140bb90d10502009400b885910c2031c43242d181d2218c440828104b60a2c36382d0910303b484b886301d2145c0bb828104b614ec2a48543050a233c36389190b421a2468f92f307fe181a432c22710c9218e14080d702ee03b4103820521a2425c178892712460a14431831f11fa22dc475886fa0b61dc43c08281041603a400f801700f62214143830305a9218e0bb8207040a43444938863116e2402431c177040e081486888f7050200a410180170416243c0a3812f1d691b8e105806f050e0c0c71c42878502080c102820b00de38da076c207040a05dc86886e301da244c47988c881db03b414386e3040e) (ReplayFast.packedGroup 6 0x204944495f84ca02824aec05f00b6078a4adc46313fd01e602a80790dfb014c37e49598aba43ca22ac0230289114e4ac84531df211ac774445388a6115477749599dea3bea4abc09d03c5255633c92e892a707d4878495192a22d5c5a585c316b125469638c6b0b923232467c8cf02d6059c75d48cf9c4605a470340818102233a4a7c081230523f604088fc90fb020443e45a9810216a2445c0811115230e04088c2929b0204a03494b810249224a4c08124fd251e04092f8928b020476d494381024bca4a0c08125ad24fe0409338912f020444b46038102180a49cc08126d5227e040889e926f02049a0463f810218fa31bc0810c6d24ce04093c8925b0204a07491981024a6a489c08120811906040864090a302048da478781021e1a41bc081237d1ede04091548eb302048434273810209ca37ec08110a11be604088368d8f020485c469f81021b1a28ec0812111146e040869e8a33020480f45178102413a214c08120390ed6040901686d3020437e41e38102078a0ebc8590d2104e604088cf07090206040892b03ae04e423a86f9210a1a320ebcd670eb2020209cc3690102145c28d838d0a3a146409c8c83075a145c28d81d7253e0ed466341d786d2145c28d842924d2373c2268cc682730da41c680810a361be409c8693075a24ec63b41398a3a146409c851b05fe0bf45e9871f171e09fc13e8c0d03ae26c238fc20b27ad147628b851b0a3a330494e8a8a876b0da41a683b5089a36cc93489128a33146428d8c9b0f6e0da41a686f9076a11346d992691a820b1438f86928f6f04e428b851b0f6e246424b8c0a8a33146c28c83b31536146c28c851719b2125c662436986d2020428b851d075634f2485c53f0a6e16820ebc08100ce075c496436992161be41b4868c925b0364458436992160ed404085170a36147495a8dab075a24dc1b48cc709362a421b4c5170a3a123c1b48cb8922b05a4548490b9272358a040c08105e21be4676816b12162454349824b089a442c6b1490b99da02040b582f10a36242c6b78451042a24cc548408199da356c040893e922b34ac6b7408181021a2c48a43b59b660ed46df8d4b089a49ac6f243b59b66119422783b51a69246609c85170a36301460084910f6d245649681391afe246448a8d2724d635bc2278e1b23b2358a48ac919125a04e49bb83a91ac5020637c8d770d1a2454040493f925a24dc28b851b127b4e0449dc489092e29c249bc5170a3624d663d8c77092229ba496c5170a3a0e2c1cf91f91aed242e37c92690d211ede09c85170a361dee5208a47079b1224521430180de26ba09cc301121624d46aa863d05521edc49b83cd0272075c6b9877b125a24e60eb92671ae524b66b784510a36147492f8d6f1ace35ec6b1838d1246156c01d94ca921733b43db8d7712160c023dbc3010e3f1a2c93d43019afe357c49a82a903ae35cc15d8d551a4e045c38f830123c6341a38fc9391276358c22c82bb1a4e24d46aa927b0f6e1e5c383892d1a9e4954008871e8f6f157449a8d550552075c6b9851d254a33b401f92b50f6e359c0d8838d1a0e00e41ab492d857624e449d8d270e3e004401f892d1ace4aec491471f8576349c49a8d55022e1c7a49dc2bb1a4e075c6b98f671a0e476418049399ade0f3620f926924d60f3249ac9350552357c15882af1afe356c345893783ae35cc69383011a62341a49ac2f124f524ce6b7847519d124c686e8212925b146c28e8579071124ae0829234827f00fc09f49298af61682493c26504a60a2a491c475208d0f3628c851b079a41fc6b7492188ea320a48cc62d0c5e24646b7465b8cb614bc8474919a502355248bc0112861245610c8cec92270c0468e491181b217b42e29080921f2dd42698b6e921b138c2678b7e8e5f279427189ee83af075c397851b0f3341f453f849719351cbe28b8a830a36329c2468c9e8adb15b427184cf195915c63cc8a808adb328c2698c9c881f23a45fc43cd9a4e15c46bf41dd8a8a14dc2ef41d7879a15b40ee81d70752103c28b851d0825075e2b681d7079b0f5c39783cc9217086409c43cd879a15b6931890a83af075c0eec90f1b5e37641ee856d1a31075e20785170a3a104c1e684cd0a2e075c0ee8519075633d42b68d19060206540928167036a28142688a02879b103c28b851d079a2432479c5670bbd103e28c851d081e0f146b5862707aa35ea207c627081d1bee00892328deb013c479440f8df61bd448585bd121a103c4878dd9079e36f2487c3db07aa36ba207c0450a6a052420782531fad24364868d2307ae3762486c3e107aa3462485c5190a3a41cc942890b1b7a0f84688490b87b60f746914909888e18ec35086d8920f0d7c1ae80110a660e12453c6050a3a4b3a210d3b91e090bae17c88a708420baa482c4212911240e24a84991505240617f93a091ff004c83248fd807a460a47dc6670cc2152247bd2af232d23d608b82c3028923ce23a8167021a127c3ed87070f8e4822478d25b054d19ee33d8157090123b60c486b124b60c5c05088eba09217c2474d32d17ea136c60748e7815644fa472c6ff0b86474a471c6770d2123861238f8091bb1c0c30948db89d2377a46bd06927f923562b0866a8e9f1d3c346859911a7157c2ee48d1a77a239c50f848d16ed233e030923a919b16742cb85489197)) (q (ReplayFast.packedGroup 6 0x26bca518b8ca4fb1cb484145b38b6616dc28e527b94de2f940948aeaa4d7159432f8017119a214c85d5269a63618da6e7c5b31b9d46fe9a191bea4cf12bc221526383e643c292fd14128d909ce30192bd04e549563678f9aa49324b4748523b818e1dbc85d5233802e146a916cb4b24572d8424d8a1498cb319463452238b7216d46de521d85ee092a90dc679129148662999218a42345fc346468f8bb21a3a906d1110a8148268888ef8a40b0fc490692aca3f3519441951e3818e21da8dfc79506d146de2ec90baa36b4d0c1e483c70d5a36f28d0d0b31095467e9a18edd06d1466e4998ef8a32b0c2c90d82a68f1719e43c551118a7a14d42d050e198ca438454149039206444424d8c9e99b7336c9da8aa699b7123466d518b82fa3efa5bcca2116f212345b94ddf90665194908446d9bbe50142368ecc960f2c2c583849113fd460e29b85dca2ff15944a485dea17f42743634ef18a6650d23bec5450ef939e600a90be8e63119c2268e7907a63bc2296c52d0e6145c659b8b330922283214cc29906292ab65568b3b064e2ca269ec1d3036501e600d807890cf005c4334887a64e4ae2277c4e909dd185e30b8d3c89b7136c443516d8c7a23c2430c86310c10a76355829c94c717f4531508b8c7a422a482c2fd12093f9e3228fe681db1aa4076516b895e14d41e580230a6e111a8adc58306d120162898804a2ab0d04a685143a43a4f9a89fc6ff0c1918560f386149f870cb4a2c40f582fa03d2499c5ab12651e2e989878a9f4713b458c4f2fa1a613bc5854e7581ce078a6efcddf1f4524ee1588f2e892b125449d445788ae39d47e151238a7a447e00d8210a23318fc241429d853a0c52888c90314f913be27784f319a943ce36e88a10a0943862498ca69fb3281457684991615399642f86d69bfb39946fe83d11c0939961ef83d31cc93efe04e823e9cc33f647308fbf08a5434e28f91b721a5435641b8944a1a7520427184e515fd00ae380802b0a413196632848f093629fa632cc6514d5432e14683069c9339241b44fbd8d4e1b5c36d82c11f7a42d285dc8591dd242e63668368a15b027c1e350a392ba08422cdc59b0a9142368cb8b76a1134d7459b504f9686082c5924b7796ee413a46cd30311b2287c24c8b54a10b4abc9c9507f8d4a0da25bbd08520fe124c5bb5085a10a287a843ca2309ce285242ec85d1add04f609d813d0059421650d848f142541fe827848f0936286a83ece25042a3c12837cf371ea2086c71250659e6e414e78282171ea1413e5098b5509222d42820c63d0dc5217642e867526c140fea30868ca03f125c5ae4f978c3e1a2442648f791ee3e5a80ec4d716f5405e50a8b5f09222d82803d3871fe74e7c9bf824327313f9e187811f054d060618c818119d20c527eecdaf03c51bbe06d86ee9faf52b41664a9395262a542698a989f9f252447d4fc79466082c52c4fa5841620a271ec5451c7919fe7d28ba28b0f19fc2c34fc5842e3c1a7e0c01700321b5a70fce1f048a389278fd3971c553a369e18e8d04863c7a7dec1890a093ed6173815e9f633c4c7d4c2451e6d3e961058c2098cb12446324f8f8b7208e27c6c5b906d13b3e1858ece9f173d0c74082471e253e1e9c39395049221b27c2c6c7041d3e0e11c82370a7a4cba7c0c6370c820b327b6c67702bd3d9e0f689889e574aac1cd91ee981f303c5044f1988f20da277fc09d04793bee35786ab11993be62af85de9deb212c1254ef3812e0ff2444c04311113b7e71c8ede89bf171426f4eef8dee1a42775c57928153ba642c868c9dcb25242ee4edb954e04a458b4ecf83c6046c6744ec18d624b12445c565111619aa6d7c01b1b5d3ace31f90b29d5b4bb49028a969d57171463e4ea992ba0832753c1f3036919f633e83689d331e6464f4e958cf20bec9b04e93a48a3f7a748c6c7042539de17283688cf7412433d446d88da11c47bd4e7588da114a730c45308e23f62724ca550cfe1522721c545047938f629b85e29c7711ec0f1472f8e5e133c26989ea9c7305ac0b48e189c6f21c498e4e1d8c7e386e41b90b29c034d2c7794de59cea39ec1e88e769bbf119c23484631f8d1a0643e83848cfb1a0433e85488993061c2644dd984b60a0434386030031373e2db83689b7f3fec34a4dbd8d0e0da26d9c5b10a9136be011815e9b5719047f64d7f802e03446b14b5980c22d626bdc8fb0d1f21643474d77816202bc4c14d739292250c2f14d6f9ac61bc49b04d6b9c7a059c7674d678b0652e2049c093260d102620492149ac7199436b4d5f8de21a3a6adc1af0352078a6aac9132096140a6a7c0451fad352e42c851a9a830ff420c4d3da6361f9269ac2b91ea934ae49b80ca9a4f1a4c34a856510b1348e08b802c9a3b03fc07b81e29a3315a49154d159a2a34644b3812f12c13466095812d130134564b989af0252261a0aad28d0542055417644c7830e131a688c11b02bd15362a684809a0f508c24e4cf58fbe1272676c677261533a632082a2995b187c99144bf897e535a623c3110479303e43884c8981b0c4411f4b8f8d4a062a426c84d06d12dfe0c0802c96b311f48bf47c18f82468a545d25b26a522fe45f8ebc94c70f04356945307f90bae14c82ea89bf05cc37f832f09be468488c90ca874f188c2af83a6940713ec29249ef88f212c425989e586d2) (q (ReplayFast.packedGroup 6 0x27e4837832f27e63f624fcc65d13f229761d79393293e1c624fcc65d02aa234c76f865d21f21a52469c69510d319942f0474582aa197434a866519aa12341778cdc8cbb05542c4865d10d22a9c5548a9527e61714307881f101228143a2832f09e211a436447458b8a183c413872b0e8a28142788e51274225e2452caa9152a28142788a832006143405880451d5d1e2e8048141003a1e2c10948698cba21a4888920f11a627e42e288a514be2972452c65d10d2483c4fc85c52222234c4528a5f8cee177434849f99912126466948a5914a392c03a90cf18f521a632e81550b2e21a40b582f50bc2297447189f91c72297c62185c51881297e7ea9197288a387a4fcc2c3205a163462189f9188129760b588a51c6521a6434865d19c63d0a52dc09525f9229666d85c519aa123466e465d82aa4d7c33b865d153a229453a8a5389162a52452c65d114a05549af86790cea19cc378866526fa1674466890128ba0a2c0e881d51afe16c413a83192492007489648698bc219760aa935f0cee19e432e82f51872123461f465d82aa4d7c3788d6302aa4d7c33b86730cca0b3c33290b7252221a4711806f2742279a32bc65d0a56195a527c0ef148344bc48e48cb8b8a1bfc465492184fe4aba45bc1c1110922661bb84188ef7100c1c445ff812a1206134933a804f009c3074159941a01bc4c5415582b20554215c2ef11a10556215868502aa165c2cf859d002e120432f8a5f0a3512060ac8155090210aa2c1c76f051510ae0ac842a8903234446a863b074651ca215c6910cee23420acc1550b0605540ac8695214a527c9c987191d220ebc0088ffa82b312040aa85890b3a165c3bd8685116e05642158a4f148e29242ff87510a36290449089f68bff22dc24081550b3a165c3bd868502b2293c5238ee511324ec42c685fe949f0bd45eb849717a127e62e293b0916f1dec34281550b2e16742c4848105e60bdc0ac842b14b2296c45b865f0ea2146c429921d13f249dc52948b794b63b94a578a5c82b31dec45b81550b3a293c37981590c7a297e3b78a57a7420a2a527c1550b3a22dc2cb8638948744a400e949a8ef71204a648eef0d2224b433b8a430ef60bd45eb849117a5290e496867705e60bdc52c8a5709124872490d27710ae28fa2ffca43091229022c6c71925964f9a240c1550902160e2cf82e88903055424085831c46005c9d0828b0bfe403c85293931e82527c17786930c6e099492487191e26007486e8f3b03fe487c1518569067e15bc79f8f2310b251f423a86330b461e9454f858d100117fe00b859d0b2e18e413485ff1e2600644698fa91e8518e634286388b071204a648eef1e8a0da433986770496113c2348f3f216e3aea240c8cf0ea20212224d0210e3211fc24085832595055646c892118ca4e4c8208155250e28ec852900f0d2618dc49692490d8e19dc527820f0e32007453882651e76394c23a8f231e7e0a3c2248ec114bd4a1e0aa8e2312424104037928726aa272a943c9212082124424b86930cee31da490d04102aa319431486850ac24c8c48585a10af2177448c892114ea29dc2e28a790d4a29bc9708494924315e479d88cf265a45a494389211e7d4cb62bc86850ac23baca39815723ae19ac4a392c301094a1e24b849118ed41060aa85628c73146c31b88d485d34e4c852949f04fe3e120aad28705d2055484482f714250ba6a4f9339265905569438c65002e4d2c17982f7149e055431c904082ab1584991890b0b42177453b85190af617141748a790d4e0552943c0772672527c3498677250d4ce6a4f86930cee4ce231cc63910be235203bd3a100ed4d569c990a526a917762b08685264616841b4857b0bba4ec29aad49f04fa3e12820c5610a3241040ac534f8b8a183a2b1ce230ac6388c1cf8f408ac718a42b1534b97d228ec24b8be48ac70e6c1ca8f391e76158c9a0c5790b414a1e9a0928714854d0624982f517a54ce617b82f3149e295c2478a58a66f0bdc1798a0ea65f047c18c4b27941a0bd4593532d97960bd451d42a582360a92994d3a10ea20332632d3a118c94c7615190492321319603b86948ee71dcc63253098a1a439687281ba846b08d418a4b7f81f6380211ac317046a2dfa870cefb06291dce1c590e084bb035c105825d0ee61cea74dc4511f6e0f6474d53058cca3e6c6b152cf8c6e4b3a549d30515254c1e22f84611ec54c162488e60a30715148c15303889e11a476252f992921502979c489092e2a82974ccdd091a2aa296fc14d18694b6686092d7807e06b40d3894e9d1b2c4c2468a049cff39fc74652b5825e04b44fe4e99a56a3a62967c6b31b7915f68f1857d21754b1e7b182b11e4d46de2e991b6a1eb07bc87a9090a5734ae47b152c5889e3a6a95cc44f1eb53eae232844f1f5522fe9b888bea56b1e64653848d150541d666a907519954aae38186ff19a93b9e75e84671e8d398666584d3198934f60ec8d3c830f061c2654e01807a23fc065446f980230142488a4088af0ed40a244539cc2114c23784569bcb379470083d907be3b9a2eec56512921b342ee4cdb99b64b62951c9b512ce12444d843c59b9e0f128c6d2a30a8a463294fc4bf21a94a765fa849b14794a6e729811b823e046c0f1528b96622ccc2468a0ca50b14cc29f92550cd54a066e783caa4ff26bc60381ed17a2) (ReplayFast.packedGroup 6 0x5c14e83130ede29d2549cf2f29012426353894c91d3122c20c445385fe114a3c6cfe726a5114e13b8283205a005c2df82fd08a615cc3c685d90ba61b648198ee88f1b486410790dd1525103e20788e909c230522b9cbd1180a2e3460389af04161c0c90b445385fa0ce412a82570f1a114c45f893b010a06e40bf81790ae624243be90c28f1b0bf4141801704aa095c178878d0d124be436c903390c610723c6c68d1f364bac33986770db2060415088bf12761e3422e808495274c1c785478da0ea2a4c3c64fe7a4b640ca49dc93b1e9d2a2e1078ea91fce1b1a229ca8b08a6021485491989e2338d47bf82191e21459671a82b11c41446619b9164a05b4464816920f8d0e347c4a48f9ca3cf02b407751e393562fe45fb8b89179a45b637f80d722dd44be5fc8ad1064e2f7a896cec905763dfa891d1230da244a689482a126362532894c3190302076c98d88a4a2471df4285925b0541446617e8277050640b468f923525b239e403382ff21df1a347ea86730cee42cc77a884b24fd43961e98f6ea1bb24cc2a04b1996320c845724f7b972e26e460b8c1520262f6a49dc93b1ef5433e37886f71c9141f61418082a05b0bf48169100a0df122c38c81e0a05b041481690c127e636da816c2ff20592a2e54591e6a05b09dc19c83ad020a005c12b8e79083240b43468fd50ce619d433b91e32166212c872904198122e345698c07135e46bc5f8502d8d0e497c4a4926a9fb33d3c75e81951d05302e605848d148d3f569758ce9117d1e3661c8cc718ae1e346664aa394b22a745548a670f1a2a8a14cc6af05313ec60d58d2a9d4b06bc0d4894a88b7116c1e883df1d492e3e10786c70d4e083c1068ea90d8e006c00e8b8e9f532c2c05589e6988f02746234f8d90e2132a49ec993015a2aea473c1f111cd1ede86993d1196111263db893d08913e2e06886d69e5302040f1813901c200b24abc09912ad11263db84489d3b045c44f4d779aee3a7274fc381070614f49234e039d3e380c1cc8dfa9d3f0e6c1cf8e9e9aef35dc7944f7987ea078a47dc30d11f53c6ea328502964340dc59080f29c3f387c719484d802e213444f4f139b9e4162779c0911de53b8e7c68cf89dbf07a44bc4ed783e207ac4b04ec194f63f8c5154eab83b60192730c82927ae1dd41ec944c85d318a41744e5181fe09ec80790a5125a3e1271cd2311fbd032649b80c890df3bac2a4886f2231385631f8440846708cc064493d84621522119c097046616f249ac93d1269062e00e818a9a9f263c0378a1497a701bc0f685ed01b21bfc8774ae38da6178254fc40d1411297652e80b1015e261a52ecaf50156274a504c40b019a27e692e85e091f716e435948e18d8e428a467c1b10199229608d82a281ff425c07f42479dae39cc1238ee28f072d641fe442b86d2246430341558c0a078407293d881ff055407f842a861307b4256415581fe23641d1859d0b2e03fc00b815511a219dc9f388e326be076433088fb27e64b846e7887106111776814930f04e9122e30280e504e911268a48548823b09943bd82eb0472448c11b40ff81fe0ba431480ff81fe527c07f88a5119e4e4c3c181550cc21994245877b0e32177433b844927ce4b8408e916d058d17769f993550bb9229607f949f02aa03fc3c193930e321dec83782c309164294332831521f20ebc8de832f064a0bbc24a93f315c521a619d81d121551e0e07f86948ef709943c14563803600749df80808a0f1dec1d7418b8036062c4ae40ff93f2122c0aa8869002e297454f85610d0a198428393b114ae1dbc28c88a5012a234c47d88cd047a15e48de830d28ca4b8407f450782aa2a7c330856113f2297400b88690af615244698a5704da146443893f30ac6122c0aa93310a0e0b1c9a9844911c2282478d4a9f82aa21a49f98bd3059d177612584890bb92386248849702d605a47308e1490d3158c4fc8868914b4e8419d8f79051521a673f8869276241f41248df1042a39f2434c26514ad1e2e74788e11e4101362d8833b2436013444b45dd940225d454f866f1541158e0aa878b0bba21a44528d4f1e8638e41d78d6f0ac538e69c9906f1e8651141228f129a9f41bc7a182451e26040c6a748a58cba21a6728886902a91776728878b02aa199445285630bb922961d488a50f1638e479c4e51914a0b3c0aa4e4b892a092a71cc24b1aff119c75d4cdd919a234e2da85b90a31229645288d302a931967d88f4297a7010c9b148a582aa229432e93f32661197632e8f428ac7158c53b85c514f129d60ed8274924f040c493478b82aa1e2c469d39320de234c7a1865d048a3c4c9aa892694bf090c789478b8f16233a153c11b054d1e2e24584970936297c53a878b0bba3aac8de4a758916125c248849b29923bbc3c58c770fd319dc1b4478b93f21e2c00880431f1619743f493b08f1727e42cb8a5f0916125c0aa93f3201605043c59191276241d407fc5c519b503de07b80ff0769297e4fc815514bb4d7c33294c493f3055445285e10cca0b3a452c5e10abe05549af937d0cca1bc433986750cf2005c36c82c91a96045c2d882a724b646cc282474599ea1e7232ed4931e6d122e32e8745152a229453a848b05de2a72452c1550cba1a5446986650e8a4bbc52e8aa727e62aa42e288a48e8b055432e86950cca338c3a2865d02aa)))) (q (q (ReplayFast.packedGroup 6 0x113476247339fd2120a2edcc5d091a299a2e8c20f0afe42748ad44ed847e3efc04c8fdc858f0b1c6028c1509da2fd2163c2c717e2138c5fc42c789c2139c604404d809a0a1416382ff0d0e483c92f894924d61062163c04d050a02d42b38017058e174c1d48ee8858f0a1402690dd0d1a19dc3be825505fe02d42b393590bb63c1c78082fd04ee486410785bf2522400c00a8eb3117e478c163824b180e30245c689af03da0b440378732858f4c0c0208f10809b01342e880170b2e3eac3428fce809b189c2e890090d2a09dc163866528da16b42b29359009a005473c90031f5d40262e8869521f209dc9f990c11f5d17467d58565002e174492f85d30d9a006442c89190d2517462e886251a4d3eae31380171f56174c2ec81d69f570cec0ea90970efa1a542ce87771f55050e804900b0286525a207c40f2251481626884e719a11a3e2e9868e92231bfc48846f588a21bd2439d1fb10e5465604e9194a36f0e9490246018e0643fa1bcc60106f1466612b923c9a47030c93142718b6a09c2103c2071a4536ce1028db29183025c460429785660a5a402c3351009217600b885ca253300c6025123a73a3892877c329065a2dd2875cb3115a60cbc60450e581562b5286fc2a3265e0a82855c1171ed249fc14f4a5f94be3cda7d5c0170fca3eaa842c0ad132141462d88185226d410652e886c88fb11f40f1502d883207841454fdf8b6244dc83588a503093b5e0f78ed6823f0a8c150811f215509c6138906a88b311649c44fd792ba084a7e4c4d1154934d67e48fd71a6a3af27ebc2b7056a3b327e4cf371e8a0aec75d4fafa10a0eba7d5c4191ef30e8c1fe4f7589d2507a7b7c1db0a8d3d661d783ff07113c9e06c8f269c5b046c14f473380821ccc7164f57a6063c42796d05108fd21ae43593869e57449c05a4f2783d202b48404a2d8bda17bc5164f21a6063dd42288ecc9e033c041504f078b5a40640c08f0185c225226a0cd41083920c638c81e110611cbe1d091968c93005c1d086490831135e39784d69a830e846a04e75802a3f2271dc059074a4a2271bc8371c7532b60fb81b290e7005c918887298bf3cb41588f7491d723ac1504c5380ba039a626cefb062d302e14782d496331b9c88349f183ea219a26bc4d713cd1e3658c831f18bd135e4f884d713d9161e2c3878c97bb3eac7d7475b8c7e1d6a5acc9490bb52bc622a88be95c31df490c8565287e4d641fe40bf817e031401640f79fbe03dc71c4adf92ba0b8c73a493383b607540d948bd87f20eba187c2df05c20c3ca6b81e290ef2f7443b8adf15e121de196831f189921ae78882b122ca3c0410c8f3090634abc106857f00b60ff23c6caff06422b82324c57d07f9161e196831f18a5007e00f8fd68afb038445e45638236225a05ac0b505fe158c92f868b002e1b4c2be81fb83f6105a2bec857236d158e17f80b50d1640b42b1925e8ae709dc9344563875e159400b85d30af9114e86f926086f30df42c340b584ee40b41bc80b508a6158c90692eb1f36486417e82ff04aa0a0c20b83390d1a060433b92470ae60e5c79583f916b2185e0d680848ae750341cb8387002200740a290ee8ac7005c2ec85d31dd22164656894286f309dc1418339016a0bf417f845304aa0bc420e85630ae61df49068f9b25d61a340c08677248e0de445f808509fa0c044354573802e17642e986d11dd232b428e4563970e28ec5f589a9202a2f2a216ccfd1ef10de63c690b7117d02d613b80b486034ae422684651ee903b6076829e816b02d417e82ff08a640b412a840d07fe148c1bc84fd24ba4374a4c83af1f361a3489486770e3a3854008801d028a43bc45f8ef510960c021bcc0b5081a114c29183ff05fa0bfc816801704aa448c04288bf1266005c1d78f9b25d61a3418a91b70e3a41042b1884a816b0de486e801706f2165c43b862b04aa302c8a7845309fe1b4435a868907460bf4857858907160bfc266902d04ae09042df851d0bce185c88783eb08060ce4923864908e6413421681d90366051401780b50ae62f2441889d3193e49c465048319c6e439205ac0b5179211949438f551e423cd44188f6e97934b1c7a340b59e0e2f2405a4f0797ea125c51e4bc9a50e3c9c9d18f071e2e082c1818bc898170de42cb845305fa0bfc00b82550a1a14142e986d110ee496c605851c9c6f14e42ae90ea9817157c00b85bf0c2e0fcc20180ed053e38dc04288bf0ae60f36605849707990de622982fd205a005c12b83af25d646dc19c828306f139067988f0104323882324c01704aa176436884ff1286453c1fd8853248e24e43244d4b8abe4d020d6c1ad034e078a499c55f1266165c86e86171a95115600984548ffb3c9c181937f1c810de61bc93088eb7430c2588f1923310de620c87d106f20ddc1fc8940816b1d6c7b192871d1e38d479a8f211eaa0c0c05a806f14c11d6e2328f571eb23c1c78b90470eb61ff2943c46521cb4394747493ba60e24ea71dce3b0dee11e47594e3b92924ea4759929f1c7549fe32291b2861f078c18782a4a17f42fc10844539a3e114a93bd3b71e15491e14f894d0542046c1fd931aa33318fc85b4ff5857e0212601cc0909a6300a608c4cf09c6304271bc859119a165c71b4fe794de01bc4e34f2f86fa104a53ad25b26a60c5418986431fe913160bf84c4853b) (ReplayFast.packedGroup 6 0x1a5c266828912fe10145598ab1083e12c455c83b309523f343f3458393e6160c5578dfb89322ad22c1c9f31576102c55e8dfb157a22d44f98abb081a4bac4bf83ff156603642c18abf202e2ac22c1c0c70cc6160a80bc5e70dfe3f962e18611104e1cac8bc4dfb93e62aec6fd83ff156537ee4f98abb081a25fc03781ed0b12179c06c90370e461cac3de882707da183c91a83a9019a2ac41e88dfa95772aec24b8ab487c7170c37f861126ca0f8a78ec5af27211ff601781f90ffa115a701d29d17c51ff67f280848c8b00bc0fc82ff028a03e41da4617805e07e422b45079c0639341219123073e3c72059c2ff028900be141803f008609f400980110c2e4abc01780b307464d1a059c27d255e0a0c14480b324c2401c6a58e7e816709f495782831cba1a041fb851d06d24e1c34190f6805f09f430b828300260044017823b267616e41b480b3070719dc72e40b388061c72017c617002200bc05983a323b502ce01f80430c2e0a0c0238013002202cc5bb91950a0e405c201853d07923a1a059c40d070500be33b86170c8a0e8c17f8047007e191407c804304fa185c957938710da0ddc1c58283005e07e414480e905fa48448568fa7272a4a5c208808b01661ff41ef87048c8b00fc02186170506011c00882ff05fa1914294904926724d5a322c2fd05fe00fc021827d0c2e0a0c0238013002207e40ec81df0c8a279499c868d11b201ac9428d1ea6730a24997868b1a961eb4203908917924d54915839b0981185e141803f008609f400a8013002207e4144861703b2077c99c82ff05fa0834322815f1f4251cc33b934b26ae242c042844722fa23629abc68d23ae23648be8084a697401c73f9111121651ec9c2907f25c14ce61418043007e0a2402383af233609f420684030026165c2ce93390d1246fc73f934b1d0e2d729a5ce8716c2125c50a5345966e125c50646178c2e010c01f8403080e004c008828304fa0bf49f3820d268a4e1c87b8b76a68b0a248889209047639fc5bb4617850600fc021827d008e004c14493450c2e444411d934b24120f2495d93559d0e2d2a9a5c2890506482473f534790da4e1c803824923624e5230bd345050600fc021827d0026004417f82fd27ce08349c390f716ee347c07c8616a68b00fc02383af27ce0a0c144919b081a010c13e8013268a4ce473f53458506234299cc23b0b723032997c3a310854cb64818c62a647521458d442b9b9e10aa8a6c8630dad1c1601c870522994c2604180fe8f5b15e41d187aca3d720dc8f5530786d20b844a6441585121052981c10308394c062eb80b4a5f323a404152ef80a6039a965c05923394b26313841ca58b497449852c1a4ba107295cc8f327ba25240088d66a547013479542e585ca083a94fc0cd13f327e420e4f699aee21b2751ce891ed23a8a943d06f051549fe8918df0a4d7189c05a419b83d202b40cd526984324c02931c95d1acd391e38c8ea903b24f9a714ce291c8e38c28a9cfe32796454a930c5b904753fa67f490a9127d242698889090dad497e05881291ce5491ea1988d0a4771ae463f520f9c62059c764520d80c2057a8f7d4912591478e69e893f1a7a2142721c2df1c86078a897c1ef29792cce5958a0d09262cca035c40d00d5391e1ca8f6491f7190447d83688b0f161c8974df58982059c6f2400d9bea003472351958512100c1d78ef10711150e88885430abe4e1490688591285456e6038c090b862fc278dd0991e3544a62078f0a9f7f09e47df42b3868a379423882b28707101c1c14f699d124b12322ce2d1ed219142a2823b0631448646a86cf0a3144668f792e504324b0478850f79f0e46c47f94e5d90fa0e1a6fec44f1cb530362cb93750a3913066fe8e5c813f027c26094d68d1f1b4c347409d813a535c2dc8c0ca1db02341de4fbf9f7e0962165c4450595150e2a1853b0b410d862b48360a1bf4d1499150dd84923892260c4c1079500a627280289cef09b473b4e43813a0c2c72182a4a16718f408f50ad8236229498d8ce886ab0d547a8506b84161082596c86b165912de25b90aca0973e1c5a55041a24209d424593468ca71554329500984923a2a7c3ce7f0ef63e1a714c39f072638a2784cf091e1e0f6473e4fdd83c6046c8ca4edf914a41ac86f4eab83ce3b7a0c3c4cb1d56061a7d8d2d721ed3ebe82582e128c90ace159854a9dcb07b488c4e8fa72a104412293869d0b0f4478f4e5d9cba39646fdc3d91bf519ee8cb867a9a5703340d78d2a966b155c1a84a119422283a594cb2f165a2c6c59a87bf165133e606680431f6123a64748a9f809a167c8cd48e991d22a7c02680c70d9a1a1c2b28017129236f491d86e305152a7e02688e90d0e159417f888b1dc924c620585e091d33f74346895505fe19dc06386b5009a0bc41c588e900ce23fc73c8db7206a42cc7ea8ef510963ebc5f88bd1135e05340578e8f1d0a03bc8768a4091d301347ee868d0cea255449882ff0cee031c1d788e924ba2a7c7ac81fd010a007402e8e1b1faa212c8208fae91d3189c20c88bd009a3f74346867512aa24c417f867725d6031c14583391d3223444748275114a14d443592a3015e21b4066909919f13f763138fcf809a17827d7c84b16613eae1948fd891d324c46d988e89983143c28985151981180e00c88590c05317633088cc8efb)) (q (ReplayFast.packedGroup 6 0x1a320ebc1e110b5030e0eb82570c52075c06181f324ba005c342841d0832218c42b836883e707cc2f2c017229907ce0eb862924ba4c0a0ebc1d70abe14d42998fc10d4e17940f98fbf256107ce0eb859d03e517960eb855f10dd075e00b81d70ba6216488593010c521a4400b86cd123217920ebc1d710df09643a8827727e61a2c22a86d724a61a8c11f41f38c524b020ebc62924ba06ec0eb810510de07cc345875083e7005c45241d78376442c314801703e6174c9808f9d03ad07ce88580491a7a24cc00b8259118a07cc9588d23218e3f4c7df88ab11a63e2a462c6290ea2005c92e868b114b40cc36b486f809a150a41ec0c520051fb614487ec9007020c17447ed835e06a447e82e88f0741040f0477d8a26144465246f9809a105a355c7ed06b1191e206804c8227044c68e43498dee0d248bf93728b3316647cd438783be1e0a00fc3870ace02cc32388e905fe007c31385650a6e16fc2f0841d082e07f430280e514060c3c4538085117e212c5f88c07135e2b4c5f281e9015a459a34bd08516b9191e2b2855f0d290e1e313828b0167041405982ff01fd02ce08280b2820f3f7c72190508167007c059855f0aca189c2f080f9020e00bc13e81030ace14dc29992eb293e4844187820f1fbe19dc45f83870036191c206934722e1191e0bc850716650e1e2af85650c4e1784059827d020e14dca4f8fdf020614cc10780f925d60c3c00f802f117e484433b8567232a0e1c1cb8179a00e2caa017c02f085102ce08280fe803f191c0f986270ace159429b85bf02061a5c26685e124ba09f427f80f90166069c0be8179088e212c77a801f054a22fc6028c07225e2e3200fc8c5003d02ce3a881f3256200bc1da80b28d2f191c08280ff03760bfc3fe46478c4e159c3a888e913f10c3e18788a48b1b14dc2998d52882b2fa45f68b2b17c628ec4d483e38e02139c87342d385a6119c3be42d39eb6114475f428781f623f20fdc6231df1056e4968f6c80f70b4c91e828707c60b4c1c588d9261a07ec291815b0c1610549f3852913de01ec2c6850a8c1751848859432882b19dc1c581fb0a461bcc0ec89e508fe055c20b84150a16111c2c6c90b018d10562918a03095e178408292cd09820e541cd8fb307b23a5a0add30d071623641f1828703f6148c33b841503be0da429f815b08fd14fe25890d482b7056c0ec8523071611ec09c932f1236191c299853f0b191056986838b11b20b4c1f1828703f6148c9f393210a5227bc305850a850f0f8c169838b11b24c341448017019a0a1c20a84fb0c4219dc34b93e708fe055c4a246978c16191e676857924aa21f2305c67727c611ec9f0867706d221bc92a44158cee14940e993e70a521be448386210c7e0da42cc86a528660f14366883c850f0b4c14480cd002e0f8c1c588d9261a19dc143852503a64f9c29489070c16188420a460b920e4f8c1e293e10bc620f220ac3690c7e12ec356883d0b321d3c17f8d26850f4c341c582d307c619dc2858287082a14a423f8ced02b614cc2bc891b0b1b50cc17f866a882b19dc258862106d10f8e16984a90716236420384150932258c2c68405144602b40f483e3144116361c588d9080a0b4c1c588d9261a101c066858d1f32182a2c6c38b261a236420382d3019a3e6433b858c882b0b4c1c588d9261a101c06684a90cee28644c881e700e21054202860b0b1b0da400b86770d4a1a8435192e106fa0fc400c858c8c17005c33b88570bfa0fcc2c6c68d1df247a434b44158952101c4c8840516ea02b45b983e38b86459a169c38b11b24c3433b925d03ee472421f84cd05a612645ba83e30de6182c202840713e62dcc2f089910b8607b403884150d564b841be83f921aa408432380830b1a4e52323c991071647a404191670146130220ac4050de6105431b890b2865105621f925d2136427420285a10829182e379843f03ee497433b838b0c164274985863f21aa4cf4970460b8cee10fc1c593e324ba237c35586af25c215242bc8415a8664fcc33543e389322dd433b841506d20e2c33b93e3262e2d9c5b788df0bce0f8c5b986e30bee18748e8930b221250ca1f1c60b07320f8a20acb750cee10142038b731322170c37f81ed00e20da42f386050c222c8c41380d729550b4e1c588d9087e472492e930d0cee28645118a1d069e1a644bf8aaf080a101c51085e112c6170c37f841506d22874288860507ee184450592e108fe465c40e8337242e14dc3238a0f10060d741698f92955f28742668a1707660da42f383e30c4228824bfca19069e0e2c46c843f143a497451191c9261a19dc3798aaf142e4f8c1b983b306ba35cc7dd897f0b8639645108ab38512020a557d30d155e2ac60ef83f927cd2abe986838b11b207dc21f925d1446101451085c30bc21bcc50c834f21aa2abca1991e91fb52abe1c594611ec127ce37985c107e2435423f44158bce0da2209c415082525fe1c5839f0c1628841448f98916b40dc2c1c3b30e461ef488944a993e62aec2548ab7091a2ad2254c583116a19dc2548abd1bf62abc20683ff12fe2acc06c836910c22afc37f8ab10fcf170c93e91788b270bf4a4544a98cee0a244bf81ed08162abc03885930952347a2c9c58306d112a614480cd156210142c1840b0cee0dcc254930b0a66164c6b9868d28c21a5e04184c08953) (q (ReplayFast.packedGroup 6 0x1f60598407126a0a0c13e80dd051201f42f08387020619dc73f80a10a763a1a1c3c283080e236203ec1f9067602cc081810504fa0a0c14482ff05fa01f474b8ef12706077408f820f242205e4343886a80fb07e419d80b3002e101c07c83870d0e215c331907f0a36435403e8934870f07e419d82fd05fe02cc081827d0506494c48483871cfe2cac32288be8a0f0bf47c34387814224fc7c7932b070e0da2059c40705062364082828301fe02cc06e810304fa0a2417e8e7f01423a1c2838f868a7740fc283d11126664f92059c4070206041414182891d2e3bc49c181dd11de02cc2a4894901be449c28340df8cee2dda06ec0dd080e4e8417f80df1c050376141827d080e48b4081810503f20a2474b8ef12706037419d9007255e4ae41cb40df850609f4203922d01f2040c08281f9051239fc2a8828304fa028407c810303f20c3c06f853b005e1ff422a81a71f41154673f86f3265617f49548e431dbe242c7c3453b880e03e40818105050607e414483f7061e22fc17e868b0d0e48443458903209514de0dd84cd256205fc49991e321e23f4c144841324ba178473f8b29117e44248a09369259d14b615481f908ae22fa131c26305fe0bf45338ae517c204a460f827d1742082c7828ebd20020832131cae506524e8417f8be081d7053410580d700de03ac39387230f0241b416d86eb04c5128e864868c888b45ac8018013002a4632219c2530199044e0228119200614cc29b92bd216e33e48cb869f23f6084a019cf6b07aa3ddc7b583d11ebe00cc8dc8e3080673dac1ec8e8b008a044c7b58ec907b23a2c01984a71ec904d68c89021054500ce1ec8e8b23da04d47bf853b0a6e1544022836700663dcc89884330c5e3cc4091844526a61cbc478867714b510ce033920f1efe0e541b3846908661114239867b09460aa4a1c443388d24b8c79886590216438a019c3951efe11a4086862d00660aa497282b91e820d9c0338e2908ea10cc3e487a512461634786413587b23f847454033821a00cc0b384750a5a04d2763c38d2061352e310841c82830e2c02941158086044e0d88141022a044c9184abf8b6a2afa3c1c0e50f052abe27092048deb0e5437a46718dee2aba1e1c3a51a95016e02d8670870f1bdc1c340e181c20f0a755c1eb1d553a5e1448e96989b0aa47ea4c11a4ee4e1a119c233019918e62b086389487290c85745ab8b563c1a570d48f15c1112600b84489807005c62645458a8a3c022b9c2850ae524c66088c02846b005c11a47f1802e4382323c64712611e1e17d948a86eb1a941ba473f82fa06dc3c38b9c87db03640b983b303361cfc3de87e307da1b9c3f84e9784aa399600f93c685cb0b9472cc2830099222636686028cff02d42f042e581ba020c1728627241217845a580dd1cca19fc444925d1ed1222606e92c88cff0b943138b4b01ba399414582651cb10b9614280dd138616fc6358f2b05ca19fc3a88ae68cff425c63484e518c50b9684b8c690e0607c484887f91036474c083c2771745037614181f905122d2c2f081dd274209f44808be305ca46c406e810685cb0b94194831d15ce453c62242e584823bc433f8e6503f24e8413e80fb23364e1c85182e5041e22248bf82f905ba22fc5f14e6584824a7a33fc67f010639669ff927e8cff090477893a104fa19fc17e88dd841e108233fc2fd0cfd072e37f81ca8e5b03cc39688dc9bf72d9c2e28cbc9bf3094c87447b78f6e2a4a6d7d0a5201e16f26a9d1f5095e15142e08447253220da6a5c3f12559102612b84089a4f00f49134d23803e177a475c51d01fd1f3e13f823a8813189c2f081032332102492e841d11d21d42076d04911d617c40764709809e1c248ef44878e8e1f3c1fe86f1090d01f61be947280a701f48fe805300aa356a02fd1fb00b6017c6ad4ca5a12e10724f8c2e9051515c62b884e71f9124368b093730a35210e3a890c08df3243480e8b828d3b1be414541758d3a0a4c0ba416f807205ba23fc01b13e2210c23f4be9813209c4930851c973b05f4855831295a73f1479c4abf84d24e3a23ec47d06d12af632291e28c8319dc7fd868c861f19041874abba01e42ea55cc5af11e5072e2f785c503952ade7b884511d8d2ad637b86f1002200540ad49f19b5e255a363c6f10d8e0b92032c93313e234f40324aaf85c233a250ec2fd29b526a602689a893e7082c5ce49a98cca17946b7497f89322b9a4acc0170cca399248dc3ff15cd241e33290f291fb4294807924891bf1bec75280cc91a7433c23f48c588e2256245dc5ad0a3122ae2b293cf262a36f2324c6251a95129e1d091308813189c12b91990bc201142538409247e4bd492e8648914b015c817486f812e3cca431c2a91d2622fa1b2c36511d1216e9408023128920f622a90c689070fc41d742798906084600b88bb1a79075e2eb8041016a1d42020c04125220104893804d0ba617642eb80c3002e37e47ce8ee8808307cc0208569107901060f98279037609642b490030026005c499946121b6216c0208011074206ec12c886321b61b3c00b925d10de0da445281d7018608fc29e82110d0e4e4a452c1bb0d9e0da412c8231802e08c442c486f8dc61dbc20c8d232691218e31e8637213209a49a4485b8ad20e841fe81e110a64d2431e909884f343e40f941d784f2075a0f9d4c50186) (ReplayFast.packedGroup 6 0x200615f81170ce236ac74e8faf11f5187e30f884c8c2f0afc1028be905fa0ce430b8e2d1f2e0a2a117c22f04d23a723cac1ef03da079c4eb925d1309153e0fa80c50a9d1e360c6878d14fa4ad451e478d825204ac5f8471f87e23a7a359c46508ce3b3234bc249211d196e88783f309f6104a2a1c6230a85192600f82d48c8b16bc6914631805e0a2a155c2ab056a3ae22f9ca5d0d2e12a22c5c9eb13d2170c4e9456d8c424ea2064c0450191151623a85448aa316bc7ce4545a40e4772122cecb048a3ada03ec07d1ec114ee31e871a8a6f0ce44a7408b811605ba296d3ff00e601d44b740b987b202e2284d1f9214d141e1f8906689bf0f7c26f40b984921694046908f103202e226fc249070111fe0a792de8857060c425442183ea06ca1c0c6bb0ab2196a16ac5af1e79098e257910f10b5024e0498d1d1a55091e082823ba04e46da10fc10511fd08761238245049239c2107c33723ca416a0fcc2e31d5103e649991e280fb403478b4065865a12a2024d2db0ee100be13e828303f20a2408280f900fa10342018901005e23bc9d38065041e4e8418786170512466c77885e1003e0ebc2ef80d1255e252433b8048841f4e8403e828304fa0414081802f00ca0a248cd8e97075e4abc803406580fa0a0c144802f0bc209f420193a71de224044778e97081a03e408181050752159c47980ff0c2e03444a485ab0a8a1b1c33b9007009345c46de9118805f01f40818105050601241d480ff0a0e0194141802f203e2852032c1030506041403e804901fe0ea4201840d04fa07e403282fd11a219dc3208e470d1a004c9ca886d236a02ce1ec8f1e80cb040c141810500fa012407f83a90a0d01269d082fd27420124032810300fa100c082827d05060a247d38f8716c628545ad8b1f01662cfa032c02f120201f420180f904fa0a0c0fc828905fa42b434583810bca2fdc5f78b89179a1c0c443911c8093040c07c89012742185c03e8403081a041413e828303f20a2410783a300920bf48578065002e42b4344868b0b3a165c45f85e5043a30342158e7f1bea283210ec8710f2a1422107c10300fa041413e83af255e4e5443683df271500be141810501fe040c07c89010c2e01f4201840d04fa0a0c0fc8289005e28cc5d88b93164a083c92f8ac90376478c10e8e7f0d8e17849d38942843b040c07c89010c2e041413e828303f20a248f18e7f2336401a107c329063a2b248788ba0805f0bf403e840d0506100c0178b69192a040c13e8c330416087c73f80a10ef63c22017c0f91202185c03e8403081a09f40fc8289005e0824105820f05fa191485688bf17ad083e017807d081a09f414182fd209d00be2f982f1120201f4206827d050620a49eb877120da1e0440e802f166e2d8450f83b305fa2dec4768b4318162d22017c283020603e403e840d120200bc13e8ddb043a08ec17e8505043e083c15e8cb10766338210fc2891d2e087a107c07d081a098c13e81f912020a2420180f905fa42b4141820f171e191436e423b81f20a0c13e81031202185c0fc91e305120bf473f821f9de2237210ec10301f2240430b81f9043a05fc0d9421d820609f414181f905120bf410e8e970bc22e3c210421d80fa103413e828312020bf4476826303f20a2420180f9215a083c5c786451141083e6718c43182a1e341478f90805f07e41448b81195e0ecc66f802f02fe185c0d9402f8512304c0fc8b17005e3b6c19480b11ce505e6557856c81670bd410e407d92024e8407c8617043e05e4059827d03f20a2403e80f905fa42b40818105050622fc16a8507224e083c29b8396841f0bf413e828303f20a2411d820f171e4f5216ad433166508ee17e8103020a09f4141855105a9087e13e81f9051201f417e82832222437c344821f047208ec4768023128a11fa1c3cdf121ba38ca10fc10301f2185c13e81f9051201f417e90ad01660e04857828302f2041410f82d51cfe449c32492ba85ab12a49918df31419087e08180f90c2e0a2403e827d21be1474888890b12a606ec20984fd24ba1aca0bcc0b304fa07e4144807d01f20bf48568103050605e4857821f05aa0e0630b88be85ab2cac5c3906b1795087e0bc868905124444059827d03f201f407c82fd215a040c1418e97047208ec92988ed08fe107c55e802f117e2cac5f58bed17ce137c5674179816609f40fc828900fa03e417e90ad0206041414181791d2e1dec7c3886b165505e6059827d03f20a2403e80f905fa42b40818105050605e4107820d002214b45958ef10a0d05e64358178843b053406d820b0e3e416c1a087710eea1d543c087c3043e087416d82d5238a3f8c2c586e10c6208048ef916f0f4a169440040b385060a241c088ab0d1609f417e81050ff6083c9ca89510a7602ca1c0c1f904fa040c17e868b07020a0c03e83870a7619145a68b1d11b22cf4501871f25ba2d2a322c2830d16040c08285518a0e3a5c803453b85060a242c7839f0a7601ec5b1453b85061a2c08181050a0e3a5c93f43878d1607e413e810305fa0e0407c8617051201f485680b306aa0a0c3458103020a2cac0bc8e970a0d02ce141868b020a02cc03d8645241e28521c0cf85041a2e3c92a9213037503763fe93a0816701f407c810504fa0a0c0fc828901663bc48938397070238dc67640b38206041414185072741)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x362a0fdc08b003e090c6be8257224e00dc09983a70eb635cc2c081771a363a24a1681fb0f961ad43d98e3d011e36cc68443a79a6605dc68142438c324c3a0fdcd7d08ca095c316942d0e1e1f1c3ce882d254a194c67283a71a4105de2ae84650c5504ce01b91270c92022c12b8d7d0a26345c6d68d3b007204cc6e881771b82007c23282b71baa188c8f983a7261e39943688cf30a3a368c6c788e30736090c5a841dd80b242c20bbc6491afa022c12b8d17224e36b401b8d3b0266374401c801f08ca0adc1c68dd5285e188c8f98dcd03ba4c3c368851d11c642da099c5110a1e05dc1ee846b0f2e1e7438387c70fde50b427b8dcd031a04cc6e0839128ae33ca099c46b0072007c15b8dd50c464d0201bd1270c92022c12b8d7d026607ec01b85ad1b5a11c415bc5130a1e0ada2d6cd7d04ae022c324912703f604cc2aa86591ac1128631390288573144428783d7283507ee0998d0f08e200ec2aa81fb0f3a48a20fdc627100e11c42f086b51a1a0aec32b41338a26143c23481331a2e34842af862303f640a498785ad1a1214740478d0b0f6a05a43ef84a0826711a435e8dd50c46157c0fd930f0b5a14746cd82b90266368a35ec6bd0aba18aa35ec08d1b72188c2af85150a2247cc0fd930f0d6a168c2d683bf0a3a1ed46cc88070572195a32cc4710c55192604586488c570f4ca0e87af251d08ee1c7839d1b8a08ec67d44f9a07a47da15bc39904ab1d1429c408ba87a35f4141804d0116449c12a804d0a26143c6b08d511aba157431380b51ab2119415b81331a4a13e424e839b220233aa27cc7db0fba1e8c3e3882f011e50b432c8d691ada18ac92041338a26143c0c9816909421f84099408b809a095c6be91271ae2118412a8241011635740cc943c811713e46d08d0d1b1215741ee808a89f3144428786bd09f21fbc3ce8d0502ee358212bc2570206189c55780a30b7e46642f08ab78dda14440e181cd0dca143c92e92c319be42044f64aaf8c4e47fc2f090d701992a761c791f68f27189c3c9470da83204343864a918a2a143c144840b080201345b44a67875a40aa52dc55b24990e4628a8513009e0e441b743b787a20eda529c403009928be91f80cd087e25124d4c27b129501260248824933f0d2c74c48ef8816020a461c3ad0839123e24d848f1521221e4438b3917ee172460b42a590a20a92347c68f0cca0d1c9b048af9e720f7c7a147938206095c94f40b99cc639ac7348e131bfe02e472745cd8b9a1102370cd6704e5110e49c8e1507f6105c2fd936d25e2110a360c253231606ca1dcccbb22b2333a1a2c34507b20f7c2278fb6851b450496741a191de23ea0cdc19b145e0a0414681a1243a0bd45c68b990cf2230c74a41a1805e0a2c14681a128ba07f45de819b05e200bc51789a9077106860cd81a1145d0a360cd82f10ea22f041788a2f158e487417a8b8d17320bac5cf9097177a22bc146890483430bdc5c6419b83362ef451781a10773126c5d241a183422eb213cc3291d7906860cd8bbd145e00bc4cf81a1158e4fcc0fa8b8d04f22f043a882fd07722e645dd806f029a13443608bbf050a2c8c0578ff701de1b84393878105b20a341479099173d1b060cd8bbd03ea00bc13c8bc107722eec2688a2f0ea20bf45cc814d133e01bc458836b21ea124406c80a3024a2ee45da8d3d230d09e60cd8bbd005e267c51781ed0e02139c29087f70ff21ce4394806f1ff2124481b80f301462ee45da81c9230e05b40928d3c8343066c5de8a2f005e267c27480ad03422e3413c8bc10e023fe213cc2ff2942167c4d4828a834300bc4cf819b177a28bc0d0806f23cd0686517802f133e13a40f687250e5241a43fc81a1212209e4591419b945e00bc4cf81fd03361b045e0945d24ba2e345638bad0252347c50184cd07da2eea360c19b005e267c06c8a2f0d822e9440c872520d21eec3c947e786ce052c9f34793945e00bc4cf8d1f099a0fac5d68417050a2c8c7f883b3177610fc56381a129522e32360c02f133e0364517840b175a2efc37f87e683372ed40cd8bac84f30a145df419b805e267c1ff8ba5145e01c42028bbf03362f0413c84931771066e68f84cd03fa28bc017899f28ba49745018b8d158e2eec09491e702e61c94834819a84f3347c266802f133e28bc03886ff0b8609e456391e70e56209c88a86c084f3170c68f84cd087e2eec34c86c10f2609e2360c6ff104e211c30786c10b12192ca1942798cee00bc4cf8a2f00e207b439e872b103203bc0e281c9015e12ac0b68b23083e049413c494f9fc20eba263ca9528de2c2a21dc02d0876131a4a3c78d15e9250e2e2910682af19dc302904d06ee07840ab894728e524fe55b844b08c63b1233ec67d19d123c64788e8091f72b4c7af48f3850a3292477c8ef11e20f7c7be82171e1d23c674582171cf923be7a183df1d0123b649a88ed0932124c66348ed94a62a7246ec3ab01fd04f60d2813d03560202455cb751446125c5c14205840a337242dc28d0c960494166463fa63618fa426c31f1d7920660f691329003047c868461fa426039c22b4617855e0ac476645e38b623a5c02685e2857f23fc9ad422f900208bc1348616845f0ce44008117057e19c430f8abf0b6a08bc9d483fb0cf620647ee82bf24263442400c2bf0a3a3a74353880090330b7c16e92d51f71) (ReplayFast.packedGroup 6 0xeee6be803719fe113c1c9811319e10e9e28a8513282907ee9698dc482270e849e9408b9ada00dc8dc8ffd1afa4f4c1d0808b006e4f4c1d08ffd1aea086c10c8d5902263532045ccff19e20e4c23092d319f500de6be808b006e07ec2308db483f70e9c01bc1fb0116358401a80371afa35c41dd8d7883f735846be8465011635c401b8d791afa15741ed83d703f61fac3f787a30f3a0edc1a8838d1aea33ac6b494831ac90eee2ae83ba87af0f6c27a43bb87b61aac27a408b811635820bbc097012a05da12ac253247905066738d491a760e441e88002811705040458d7d07ae09549698ceb006a0e6ca178d6c84ab11ac6be82b704aa33cc1dd8d3a856f00d401d8ce684ab04046be84650a26143c15b825502730e2c1cd838d19fe33c41f88579096e04e21ebcd7d08ca0504045846b07ae33cc44a8ce700760adc67f853907160e3467883f10f5a12dc2098523010114e66be84650a26143c3a288c487af35f401a92a507360eec3cb942f0e0e0e441eb85391a7648e469f4539912a5142235cd7d08ca00dc675803507360eec1ac942f246d0f5e6e088951a6d050604580fd02820f5a029c0fd00a50f5e04580fd1afa11941eb81b123fa0eb41d28d65072635d21ebc3d71afa119401b8d4908d634ec1db87af252911ae6be84650116005c01e8097236e354c69b8d3f0a9a0e4c76383ad1a8d0f5e6be8465011603f401b803b285e0adc02983ad1bda37841ac8d531ba90eee23885130a1e4a940b3839b24e90d661db87af25a1022e682807f9afa150c2ac83d700fe00e41ef88230c56022c3218dcc83bb14542888c6719260e341f88dc281170f5c03f8d7d0a8615641ef862b01160eec1ac846b1a76318c2ac862b07360e3467981dd1b810d6601c855907be0d643ce87ef0a7235c21ddcd7d0a860f5c1dd807e88d7144423543bb807215641ef83590f3a1fbc29c8511077635c4235c4af19390eee01c855907be0d64315879b10261e7440383bb09be368a1ddc2bb1b4501fe1dd8d6100fe35a420f846b07ae150c01b8d7d0a1e1ae41f085390fde20544208d511066328c1ba8c9e80ff0eec6b48d6107760f5c2a1808b1afa01fc324851323d246041ad8de10b5a33da324c7a90e1e1fbca16853908d5190e28a85131936323c2c0c3f128e50eee1eb8d7d0a860f6428a83bb0f6a1fbc27a808b0b0236d4288850f193a327c27d8ca30d7636822c0c3d9221646046318d75073e33aa1ebc08b1afa0f5c2c0846528824f4c6da45818a86022c6be858108ca19149e981190c9236b4257924124ce443c3218a548c9314542d283d907761e8c40886971b4119162348d248b03160423286448b034f4c23485808c8b113c6d846198a26143c65340518a2a144c02845ada3be370a2c0c35b1a7d0f5e2308d7c8573023428a851107ae505c15c43938a26143c1c98d0723ed150e01b8d788a730f8427a44a18a2a144c29c87a90a8612846e445438a26143c8fb849d284a370a29cc5130a1e33d2045c0371af2022c1c58d7d0a2a144c29c85431ac20ea41d58dc919fe013c1b787a90f4e1c3c3ef87b3077637542c085ad089e118487e8de122d6379a2d6c3a9285a3784222825707c2379a2c0c5130a1e351ca2f94208a870e841d18db88a73022c29c83a11ac114e66be808b1aca0e2c28a85130a1e47dc3d487a70fbe1ecc24e83bb08d2113c23085390756041469992d91b6914e62c483af08d735a46b884451ad9022e6be803908d6022a27bc4f914b5022e6be8465011600e41c580371afa14e43cb870704ae0f7c6f68dcb075a0e4468042578a1e04cc1ff8c9e82671454647408b81160e2c6be855d052200e401b85150a220e8c1d3853904ae1e746f68dd50fde0f7c27a83f10266379a1d3c4651af9095e6be8039056d04ce2578c9281170e2c6be8039285e00dc6f18a5b0f2e1c1c0458dc3074611ac6f0408b871647dc1c88de1075a33da01bcd7d04ae022c01b83a7026613dc313838b0a26143c00f8e650bbe342423285af093a345c3ed87a3011d13de045803709ee1914297c5150a1e0a2454884010816325405789e089ef35f41d381330aba00dc1c582911ad111ae23282b6874f159c01b838b0116095c6be83a1075211ac16a83a688d70ea41d085670716145428885130a1e11ac6898dc9011a13dc24e87db0fba1e8c417808f077e363429785e30d6a194a27bc469252234da235c56706c61454289846b23ee12861b7804f19fd11ae3d487a70e0e1f7c3d9880b011e11ac2508d9088d715bc23544a18c4e3992235c5550ace144c287849d0b2211a43049291205234a21d3c5130a1e37546e091f70f521f7c24e8469252234ea099c0370716022c28a8513003e04cc1d683a319de36a4027836f0f4e1ecc311902920ae05de6c5808f1b5904ce01b8133081a05da099c037026605de4748694826700dc2019433198100de099912704ae35f401b81770aba11943158d0483f7144c2878399093a49cc59a41778a22143c6878db507ae1184a0e87b50fde13dc0cc8da0806f022c6be8257224e04cc01b8d6102ee007c2ae81fb08ca0e341d3808f094234221d3c5150a261ec43d187a50f2e408c1b741fb8aba18ac148838f0a8651520bbcda902ee344a01bc08b003e090c0998037224e095c6be83a70eb607ec6d8844f285a1f2c3d9808f0942)) (q (ReplayFast.packedGroup 6 0x15943698d950a1a3c6c6d1819d082631542f183031b1d067607080b502ba077401b8d0500220f4c1ef8dd70da61f4428684f9033a0e3c0e3c40308023f3a0cec0170aca06747c6837d090d06762b280170cee18ec258885306d1057601b84c50c7642dc27c80e1016a14542878c95125e05740ce910d2586071c31d88530cd202120e3c1db0a2a143c64a83fd08f212fa0cec0e10a1e13e405a815d2236314464f8125006e192c37481c703861b94658819d006e131431d815d01c2143c28a8c95216e13e405a91250de6072c55883fc839700dc262863b216e038428a850f192a0ddc0d6c90318d10576070850f125e145464a8037098a18ec85b80b50996143455881ad02ba11ec2b28ae10dc60ff20aec037098a18ec85b80e10a2a143c64a892f09f2132c2868cb1099a02d40d6847b02ba07841fe8feb1762214c2fc9465195e314433381cb08aa4f045b044cb898a13e425880e10a1e24bc28a8c95006e18ec85b80b50da64b0c3f4885324960212262c4f901c202d409280370a1e186464f84c50a9a1b3c26581d90a51153609280b501c213e42878c9f098a145464a86190a1a121c1bb8a83093231a2262c5f10a1e314401b864b0dd2071c0e186e524a21314658819d833a2bea27cc4f90a22143c0708515198602d42018401063632aa27cc5110a1e0384666801108fb321c1a78caa83bb004468283d307ba3742070c0b501c20ffc205840d0636347c28a85111926077401b431b8022341401b83d307be0f746eb85411ba1038605a80111a0a00dc07083d307be0f746eb8dd10da6368c18d845387320e4c6ea431b806e1b4c05a876315f236542b28d050a2613e4202946d239e2d6480c8d8f0cee0c0c62440e181c21444633803722fa114a070c0e1006e347c0eec4fd08a50386288854c816b14440ee80b50cb6038418d83ff08fa327429cca810932319a23ec0e122fa038401b845388a6021218dc0e1063600dc229c2c5212d0c6e042803701c249748a08455079103860ee80b50cb6145428780e11929050e22f8d9e81c30fc41f981dd016a196c30c8011069a00dc287814323ae12ec070892f0cee146497e803f09060e5c634414387e2077405a865b28e6186205ac0370b5e15940ee80b50c7642dc8eb84bb097a005c72483f30dc64d0c98793590026075c0a140b5806e077418d80b50802107e5298f1c816b004401b81dd06360fcc05a838f0b5e159420f86cd002e39221c7c5130a1e1914641431b8b5e159422994ce816b00dc008834d080a101c78e80b511e5077601b924306360fcc1f8847d07fe10140ee85511af10776682801107be00dc321844d03ba370c25a838f0a32378223ec31b006e490c0088d050a22144c287847d194e3364663864507be0f0464184011f3a195a23ec31b07e200dc921947286370494319803724860c6ca398538863714e41b984b70c92148c18d85c1221e11f2324c0370022341428a850f082632541d183df0c921b4c329c5af0a5e51b218dc037096e406c1b9831b0022341432586e90a2a071c0e186e50a4613f427d80810d02191c3d6864907be323c5798c4f19320676193819c8c93341400880391bc6365c6f68437089a43341eb45398022341428a85110a2632fc6608cb5192213f41a7853918e11916289850f194e0d3c66346338022341401b85130a1e3fac16192a10c6619149218af92022004c324865307e20ffc8e08ca7198e0f7c32bc44d1bc5194e25b83c920364522324c037248614542898649204231c2324c03724861444289850f07e247046408c8309fa0212322c0371fd64a8431985110a26192432991cd0cb2191464046538cae00da324c0371fd64a8447a80130c7a192485b86830ca600dc7f5863d2542192486c90b68cb7004468283df07ba37a2324c5110a26143c8e6865907e20ffc32d46338c6600dc00892a1058618f47f588f5002600fc33c86490cd61a9c4968dcf07e60f22324c0370aca15846f6839d1a0118ce01b8011069a18cc68283df0c91196e8e08cd88cb314542888513204232fa324c03725423fac32486578cae004c47a46578c7a3fac85b868302ba194c1f884848ca7373c1e446498a2a14448e6877d192619161f891c08c670e2c161863d1fd6490c808803f0c660e5c810871e8c67235432d912089ef001ca14438f9a0a004401c838f09ed0ae66b882b91ad118ae05689ec8b5b188c9c1407f8da601fa2a6cc9d09322a022a0c6d31f9d00460088d608a731454289840d07fe2c0c64880ad13bd06d627e817f03ee06d2008c4a10a7234942a080371ff6005400883a90742143c6ba8d6502261bd42318d6d1ae2442490f84b10e5e08647488d4c8a87118c0894541806e15a41b18cea8a73518401b44f98a2a14442878c7318ea13f46308ae9015a0a0c4e244f58aca2a447cf44d587420d82025c5150a260e9c1b78cef009600fc53344a19ac243e401b446ba3ee0e9c67f44378c66043c21b441f806e1594313877687af0e642ab835687770e3c04543938aca188c9ac807e811713e426a407f8c4622ec2a0403780fe34146be808b0c8a022c01b8ffd008a46e41af83a107ae0eec67f839319e10f5e6a383931a6d0eee6b281138a26143c0b383950e160e9a045c103006e3ff46ba80371ffa46e404583bb1afa044c20f844f073e1282089c113006d) (q (ReplayFast.packedGroup 6 0xb0c87c8d928013001c01b91ed1a65001628a85110a2611341c6804f086210bc0028008809f145428987c90e1e1e943ce836d06de149c811403985864c7a003c00700d601fc6828011007214542888513089a0e340278431085e0026004852b29960dba027c01100d601fc1c68007089a341401c85150a261f2438787a50f3a495c1b6400780d601fc01b804f0332001c291808b016a004469f846702260eec1c68cf71bc20eb4058406b806e013c0cc80070a46022c05a80111a0a14541f884b706e6020443e8681078601ac2058541027234fc67b8de302ce0f7c53d4139806e001c02783f103320dcc29184b701021a04205887d00d6150405a80111a0a145422681391a920f7c6474139806e001c02783f103320dcc29184b701021a04205887d00d615041c583c3002234141a9942707be3402045c4af0b8247aa03fc011016a34dc233807f009e001c682803701620ffc205840d0116372c1ef81328163144463c8199009e144c257947318ed01fe0278199000e148c05a80111a0a00dc1c583990272091c69b8dc908ce01fc27d84af0726190c1ef8dca80ff004405a804f071606640038523073204e41238d3708ce372468280370162443c1ef807f1b95066668f80068117013478e404f816a0044027808b01c3119c22f8d428117341402780b505723492027c007011613ec26680111a0a013c1e9941d0f461e5c49280e108ce02d469240e19a0a00441e98007007200dc32586ed0dd214541ac8c8f194644fc2028ca0809f001c04584fb016a06d426680111a0a00dc32586e90a2a070c0e686e51a76013c0708dd707be2bd46478ca3032610141ff84070d8a493c2c58847073652aa070c007009e022c27d8011006e145432380e108a631ba070c007011613ec01b8565009e02d469d8011069a144c202867f16b2366c33b89148117004468280370a22144c04580b107a60f7c6eb85650da633140d6867716b102c62888c9c8117001c68280110a2a144402783d319260ffc29c404f816a00442338d3a800f022c02785110a1e0044003847c81171444287804f1999001e288850f000e013c58a851519863414201862b1955013e00380e10a26143c0278ca70162145464a83f702ba022c28685470d4a19dca6b415d89623c62058c5150a1e013c64a892f01c2001c01b80b10962143442b850f0a261fa465340b181161454287804f192a144c65380070e8e3dbc1fe408b8a1e013c28a8c950a26329c07084af0b01013e02780070022341428780ad01160a240e5840113960d3c4f3408b9a0a013c056801107be038405a834d006e143c045841d0a820c6c6a484af1b76279a045cd05009e02c400883df01c202d40458413033205746a481931b4d057627a803681173414027801107be144c287840302ba06640458c828333341400883d3016a34ec0c98da28117143c48f80e1016a00441a68037095e0f041f88f9d1b96352477b88d3011615846f6415d9a0a00441ef80e1006e06641e083f11f3a05720cccd0500220f7c1e98007006e375c369850c809f001c00885150a1e2bec582804f1312100c23c404f9a0a0044287800715f60f7c28a8b05118e144c58980e1016a00e41a6833d006e03a40538199083a0c6c1c5854106ee12bc6a48de31b9636ec386808b009e37b41d68d0083330044003850f0a2a2c14200847881c3001c0088d050a1e038414481cb080208ec0cc8afb03ba2bb211dcd05000e0a240e584010022143c4eb89cb03bb0f740ee865b0476188c6f341998332341405a8011069a143c0568d2f193d072e28a850f160a325405689e081c3143c07082410396327c287800715f6066405a8011069a34ba0e5c03703ba3c7432d40e1800e004428780e10396100c1c78afb08f32bb41a78b0a871f03840e58403016a34142878199071e2a0c6348479032a041403a8ce688f306646d2438f802234141ee8da48397001c05a80111a0a14542878b05192a2a34a2383dd0256350a070c1cb000e3414287841d0522013432d80e115f50a4649e8b608397001c68280110a1e0f7c57d8199039606546d241cb816a3af20ccc0b51a0a064c0cc8d4281c302d46828d49032a37a2003c0b50376038401b80070da6071c01b8007016a00441c781ad0da64e6c20e41ad8da61894445819d85fe0bba003c0e10a1e001c0ce81ad016a00441a68d050a1e0f4c1ef8dd71a920fc42578dcb1b760e3463d419d802214442878cab190e0d3c666415d871a372a003c0b500223414288850f000e32ac1ef8d4908ce3332003c0e10802100c1c584cd031a004468280370c961bb437485130a1e13fc003831b194e32bc658837702ba375c89f855705210576682801100721454289855b14b6171414887970e0a13dc6e0400789fe0384200838b099a063405a8d05002200e428a85130a1e0fc4257815d0ab60f7c52d8ce30f2e09043838705000e0dbc69b83531b85057605a8011069a00dc32586ed0dd21b942878d491b9636ec0458cd30c1a3352070c0b500220d3468285150a22143c66180e1192a104c1ef815d095e13fc65c819d1b7635220cecd050ca600da0aec4130a2a143c64a8511198605fc05a8d050cb63a9c297841881c3143c28a80b50022341464a83d31a76119c65c40b58022341401b85150a1e02d4070815d07a60f7c0ee8dd715f2) (ReplayFast.packedGroup 6 0x39fc003828b018202f48018036808307d4830925d008220f401bd281006d023e00b865f0cc6023c6de407f802e197c331807f011f215c3b786e30c624974141841880ff197c830868725c21994331801703ea1a2c92e83690a361b3c430837d06fe00bc03f808f107a039c86a854f0e65023e46c8f830516001c73f407f84fe106a03ec6e111c10006000820e80d70004772406180021c5202ec0010e95015600081ce80a7215c6de404f80aa467201cc1170ce1004692385e511b1002620983f90c4e0a2437d80cd1a4e001c13f9329067251ac490889d0e7e002420a938701762d146364009817648ac03e839b1c3d001e1448663002e197c3718627000e1a1c28d8011050a36f43528f1324aa00e42058861129e002401b40398512005c37186270a3600444898ee324aa052401c85851a3e012e74788d880731a9492a839725c2347c49a403781763a62003d0a5000d00466e98d2710f1001e31386630512005c32f86e306d221643a880070b7a094c04a91a705d1001e144887305d100160af88de80070c3c45f4001806e35d400880030076119c002839b0a26143c0b3849f0fbe1e741ab855b0002001c6bc83a30f2500160028cea806f0014001803702ce33aa01bc0030022119c01d85130a1e0e6493a83d6800b001c002800180023592002c0fd1a4d000e0008007006e000c0028d331a6e15a4004c3a1029100162508003800a000c0048007008600e49698524807307dc8054009800e010c01c80090356402a01cc007002e04640218001012215f4016944700ba117c0fd4009800e010c00481a52015002601b863b216e00040f1847b1ac9000e0038103000a001c0048ce7073600e402780511a92014c266804b0005014e0038039009e01446a483ff01c2350c1ed813280a30134504404f8072002467380011a6e0d3400385150a1e50dc0278d4911d201344378d2d019a05ac96181c71519013e00285150a1e013ca23845f00060f4464a404f800234dc289850f07e20ddc69d83d1194d012e95f87af076d00e60048ce7073600e4025804f000234dc01b85150a22143c63a8c8707e20fdc69d80511b79013e0048ce7073600dc0008d37000a001c2888513009e014c640843f2462487a029c00919ce0e6c0008d37000a1454288805318e631bc070852313dd014e0048ce7073600e402580011a6e00dc28883f107ee34ec6de805100de2722028c005096203846a183cf18c5013e28a85110a2629cc5388a6d07ee29bc0ae80e08097339c2898d2d02d60bbc53840398012339c1cd8017000234dc01b85150a2215842bc83a3007234b40b58a7314da21c41fb851880731a2c01b4009800234dc6938006800b000400380051a6e00e469380051a7e1134289850f056e0024673403580c2007402181a503563ca2002c5130a1e35b4226800519d600d4004c39b093a144428987db0fbe1f1c3ce842f0a560d5a002c001000e03f46b283a5259500060008d75000a35b40088a9d0f521f7c1c680091a4a001c289850f25a635c422f849c801300440008467077635d2000c037001218ec0008625002e1f94025857721724862025c7e50ac222ec2a440398206001a000c0011af1002600080051bc618940048039000e00dc20f921480131e4c00340018b12002400280070002013c6d8838d075a012c1ed80531bb9013e0008105006e0eb40278e75243d013e1d68105204e005c003803d06ce19dc97e4003800e34ec6a98d428003000c01b8009000a001c02780011b6233bc31d83a70f4e1ecc0288db51aa636b404782051b1501460048007074e1e9c3d98177000a36c4028854307aa34cc6d6843d006e475c25d851880a3001c01b825708c6040c69980510d16360410a8d988003013c0018005000201ac058845f07b6095a035c0030002156c2df8005000e00dc1c887070f2e20341ed806b1b9a377404b843d1dba1462035c07f0af6080c1c887070f2e000c01b8561000e18ec2a492a700d600dc31d8203000e37446a180970b6e010c85b91d700a210ec25e810112b901fe01a800307221c1c3cb8357000e00dc03f81091aa602d2084c0371b061a2c10a8d9a80ff0e443838797000a001c0848036809f000c2df8589000a001c01b804b00220f441ed855b01620e4402787070f2e01fc084cddd1b0a4a9c10a8d3f1a72367203fc005016200d400183910e0e1e5c1ab804f006e4a9c03f80b59b0e1a2c10a81428163001c67b8cfb1aa633ca027c0370ac2013c1c887070f2e001400380b11b9a377495388951a7d02c61c887070f2e001c953807f1ba2350c04b805080ff000c003806b9aa64b4c0a0405180860464424869f0195013e14489288097001c05186ed0a2a070c0e686e50a1e31a46308405080e31ac4e187790c25000e004838d072a33ba000c5150a26156c1e883b700061e8c1b78797000100e600381030146378c3c991990c4e2adc7e74009806e15a47f08006800b00140038037009e112c2288009009610dc87c8db50072364a027c005000e013c3e487a500a2012c03f8d331b02044c0358cef23ee00f407e8057208a36e203fc04f0f921e9400380370ad23ff40a48363071611aa025c7c90f4a001401b90f900a2360403591f7009636e2035c00707160e544528cee809f00142888513283210dc2188109000e00dc0048043028a)))) (q (q (ReplayFast.packedGroup 6 0x14321c1c461247504160828e7886ff02141bec03722810dee2fd85f70bf2447c9a143718f1a3af21b7c01300361154433436d8c7e111a1b2d2f1106d0d8e2fd85f925e104de52f8e808217042c157813686b346e4832810525f10d4e92a86d6869f189c0d042ad9d7a3cdc1568f2486973d448048f7c868f01341459097067a0d1c2d885af243641ba1a3c04d0516005c18d83338aca222218dc69505ab0cec0ea855f194a013416a831b06650b56652833b03aa01342af828b0c0a0b547bc433d805e1062199c5dd05150c6e017831b0d3a09dc77890bd05fa0cca18dc33d0a6a25241a38d6724160c6a1a3c1cb0d390cf634e82770bbe159c18d8333a12e106218dc8e9082d0c1613b823f01950bee05680af095104d609a927a85831b4c34a862501a21b4448c85ac85734bfc0428eba856f189c1019126850324ac07f425791d239fa123d07103ee51d483981b284871f341de423ba5da08ce0428ebc843b0874765421589864a4c0a3420f82424bea001c2a9000634d2101ce5907422ae4028802f205903460178051009a10642a0801f0bbe090c2d780d111d23504072828a81a31a5446180fe80a301442068365212d0146206804d01fe1034026801f002e191c3138ef101a2177c1218051258a399410188e905fe16ac9838d1f03fa4a4457184fb28660bf445f818b270e3fcc9454203881a01341d68a9f01fd07ee37c890f16e1017e02f92588317062c10941dd9d5205fc2e841d79492170c52541cf83e21cb20e6c0d701e6440c8ab41cb84ee03fa028c40d00a1071e91083708387194476641418416209437582da826b04d40a089fa836b21743128958835f00dc36e41ad806e0d1a0ccc6cf06d105de2718a7c82d700dc86b415d84fe02820a4d06d27f1050e9b78afb028627f4205814915cd050e57d814315f9052624c8af4828727f40fe814315fe517457a88a315a20bdc0a48af7005e26143ca806f02ba0ffc57990370e4e1c8c39c87bd123a1f9c1f7415d92fe27f20a4c9fd091a2bd20a2cddb0656424c8e141438286051425441438dfe17140ae8149108a206c0a1415d865605720a4c14915ea19440aed4a915a105268e184cd1a3d05161419097130a0bf413b89fd15b240545624143a1064e3448d8af2828304ac0978a3a826704cc22884671cb504d6095812d159d04ce708844d1c25032e0268258818b15bc2a240bf86ce0782048ce1b109501ae2b88aa2805b10f408c4007a8e618ec9704005850a18a40358005005a0a2491f86fb000e0244817841301fe3bcc065804500860e5c05f86370d0e36f449a947327ce4b8425d8332817f25543468f9b286633a47488673234244645f2409180d60a2491f80cd0df6001c00b80bf075e012c022868d1f36032c43281f50122056c0f140bf85123802035c005000e0a2430e92eb1a962dfc025c3af0ad2253a002c289247e03342058405087e4724984804b0c3a4bac884800480970a24066840b261247242028a2f000b001ca398289247e1bec13f82fd000900b617f802d051238041744035808a3ff46df402d85fe18a401680451b7d00b617f82e90c52189c2b5802d04a6188417f828901064fc433a90a5069600f43138289002e35ec6d7823320e61fb49498e791d6500b617f82890802200a004ce852715001e144800700860024200802d23f648c438e920129aa4fc2016c0090802001c02181ab034a023c040920127e20b1401681df08ad00b614489a919f100263148289000e00b409a8035002e1a3434982c51a6238e40d581a523922794040841307f20ed405f8008805b005c33a802c806b005c1d08ffd02921354299868d005b04cc01a91fa800f001c1448285247d001e314804b074a0314200814102861c7490080070ff60e2431384a70512005c05f914127e200b4310949f04fe248419c8e5329a64b3c0bf894b029611ec74780a3270e1044169819b168e092c4c8830500d5012e00b8141018a02fc0a1802d02661a3400387fb070a101481286271242012a062c289050a0332016c2890866005c04a802d018a0514200871d2402001c8a087ce828b005c04a802d018a4a24099836904fe22720a1c6290282050c09982ff0d25050e0a084a70c4e0a2400b83a507461004205871d0d261a349bc82fb0cc2199c38c86e31b7a050c281850d1aaa21c40d7837b241a3a946ad893704f602d474788d08287050c1bd8871128a14a470791c715263c2a0a1d21f1c1e1afc83a414185120a1437d4139a2063f8a09acdcf0a0d04ce3788382823725243a7404fa04e013c37e919c82330da44389280822739b476583d91d850426020889f004602d408d41018d4e0c5407ec26906d10386331865f0ede24b2060c155051502f61608e43253502d61338236806f198c01b86cd002e02d42e788590b5102d601b86cd016a36f43a840b5806e198c0eb930e8163005c371408f81021c7203fc25b05021dba020c269265500de01b914f0d4e01041298095206a12046de80fe8083418401b909926a6199432f8135229e1a9c00b866324ba01047f59011242643f4496884f007e215c55f8ea1082501064a980378ea2198c03f808f0d9e00dc351925d03ea09dc4688041237639fa020d25d20c23a644608fe1017500de04786a30d9e418403f868b0d0e198c332925d03ea51ac276804111a2) (ReplayFast.packedGroup 6 0x14fa093cebb1d92085c75a4109854e0b3206ec8e505a22074051906d10a9034647391a3038a235c3fa40c389ce3eb2052c701269900a6a069412804b1d6481d402180422a0c0148a8702ee009450a8021150600a45438311150a00bc4b7866f028644140614093865e07ac27585c512861b9c8624025850600a4543802115060c444b78a8504ee28ac89d8a7c804300940a1809314d61034a00896f06222a140148a870dfe223444883ff1a3e29ec26685ed01b21f1450a94a9147a0cb484b82fd04ee2944515905b0e86528c3b8877520da049c03687810f86418c40e802107de02943848ffe804b00a45438a7d004a1944061d3f3147900960498a6b07fe29ec0148025145609dc50a8311150a2a1c37f85c52106207c4048a7d27f610fc5404025812629ac206896f01ae0c4454285ef04b6024c5358029150e1bfc1ff8a7b087e2a0434c909705e20bf4528905b04161dd483686ef004a1f0c40e866d14fe3b0482e83670b12001ca19409381860c445428029150e1bfc84b802f12de09dc0498a2b0382163c82e881d20da416c17e8a50818700a45438a7d0186050c2788a15065e0c4454285c501a2207c40486c90ca252a451e40d186222a142c78029269e2a1a061c311150a163c0148a87142a29f49f98a3d0ca2030c40f934e818700a4543832b06222a142e287651012094436486c30146133434d915114c1024e1888a8500522a1c37f827722c628aa03ec371028500e60a18085078500a61888a850072163c0148a6a807301f419c82f106222a14014945d05fa00bc296803914a225bc13b8a2b01ae1d4a03ec07d212e2a0c3a8814306222a1453e93a112de46b451582770cca00e203ed0970ea20c449d0831b21e500a6049925d00fa00a453040938126034433280c281a3024c20680d1120200e2068c38b05ca43ca049c09314c20374068805124a503760a1940112de0c445428665147a29f4042878d1d7a0ca450a82771456035c06e91ad150503760498a610cca28f40a180850f1a3af41948a1504ee28ac331865f06222a144478051228e2a040b9909705fa294440080012446052c0a9914314fd024e049802881a30c440148a6100fa43cc15b88e9068d01f6353803723661b5c36c8e97056e23a4160402980524fcc014807d1505030e141803880fb00dc44787990cee21843468369018601f2014c311150a2a0c381814302e203443328a3d0f1a29f418f802881a343cc0a18a8314fa13941c58311150a0b9450a83230b960ef2049c05101260dd45408143081a50040688a3d0bca4c12068ca7d0286136450e8a508127050c3328a3d010a1e344264039947a285403e8093044e00e41e980d102860ca474180ab01ba25ba068c1f50ea22854188925d037642a40d681b90ffa0da40bd86a3047a095c20e4039844e01f451e8a15099a0d2419c80d106520c740a18a610d4e4264878803906d1034650a8a3d099a0d2419c822700fa09f406886a70da239fc1ac810915e1034613e8311150a1b5c8cd8f510b1e0344535434986222a1484b875127422a0c0a1896f0652172a113c07d26520d24113827d8d9e36f2113c34900fa28f450a8409298a494c5308ee3063a3c541138a2b04fa48fc467889f117d0d261a484090db90d2651e8a15006e050c19483da812701f451e82b706924ca4022833901263fec36e4093808a3fec04981df061e000c0d8886286930adc03e8a3d142a39fc1a492530dae0d6453086a30026006c011831d105640ec44f938723b222fa1a4c2b721f20d241e9c1bb1f56050a1acd25322f61b5a1a4c6cf0a3247c4a4f8f8680fb285403e82b7262247b47fd8e7f0026120203eca1507ee0ff4741807d07a6050a03ec3f707fa0c441a486f30dee28540fa875107ba0dbc90981a7090201f473f89491df20d649c343fd8de628f450a8329063a050c53081f523660dbc24043f78de628f450a83f706520c740a18a610bfe46ca1fbd32908124c443798b7f0d164e1c13682fd1f090f7637b81f514fa28f450a831106de254c2408a61063a3af47a393c308e245fc7aa43db831a0dc6042837087a702ac1dec02f12dd0c4631383bd079e0a1450a827f14560c44144896f07b60f4c53082271e2a07d48f0836f046d0f6e1fb8142877b0a1450a827f06220f3c51e888f063a0ca453081430d4e46cc1e9861b0baa173c1de4311879e28f4144896f150e0f741ed8285142a0cac1fe814303ea1d442cf828504fe019c144938706221bec17e820c8623019c9c386c705121004310862706d23e1c73f8f8f06222b7c171895687fb06341fbc0ab019a3a0a1edc3dd150e0f3c51e828912de0f6c47f827f050a40d450a832b23723a0c055814303ea1d4447493c301f24b5c7f443dd851214b404183db950e0f3c51e8285296a28521ebcfbd07a700dc92943d1856e23a21e7c3cf14d60f44a548a8287a3147c48143cf88162a0c2008a7b05fe0a244b780d9050a1d4450a814304fe02ac4738a2b20be2a1c112822710d22982063c6772812218406386630dc60da21e1c78d1d750ef689b91b120a21a9c011867c8093082c02443bb84b644aa15fc0fb057d0ede6fe8e5e876b0fe41cb43a78d3618521cdc4ef1f462a4a1ccc8991d310e4e2da85b90a390e463318602871f16542cd411987e604621c6cefd1dda11a47e543858dae)) (q (ReplayFast.packedGroup 6 0xcd403080d7033609dc11d832900e10fb60688c0707722c34196823b152d0f0e0cd860506d10346a548cd305fe034466b866505aa0f0a068d4a919a600bc4f483b9161a07a406891a316e61fe413b87290336102454b43dd8cca0b521dcc3b907ba01c21dcc3b918fa0fb46698a97005e27a484b827705e2066c06b88190e4e1c8c3c0906d28d6101c61d43ed87720f0e63e849b152d0ee654b802f13d207b41e18cd300de0f745b982770336035c07987230f7a00e421f83b887870f0c65d851f005e27a40f6806f206e1c8c39487890ff2336c1f68521099a1d449f98c07002e007c17e81ab00e601ac61d8c5919ae140466743ed8e021d4466b801f07da00dc2f243c3a7e6301c01783dd16e6013401c89e903da005c13b819b01ae01bc90e80f30e4e1ca43c087f9014a335ca3583c318764c94664440981ae45da203c14d02810a5606882948807139c7fb43b987fe0ee21fec70109ce46a21eec3dd0ea2007c01780e9006e0fde36b86dd0bca49521eed3f3180e00bc4f48039015e335c8f7832b04a21da4395802f13d20f7454b43ef810a3ab475d43ed806e50ca1eec06f01dd0f4e4f4903719750d963478d6e84fb20e450c4051805a3a4a00fc02f06ca09f43138051005e105c904801f1cca48442ef86790b5e4a1a1b2c6270bc2189c0288f2a84070b74545405180a2189c017841d04060d921e8c02d01090f0e33b886106d20d8e42b93108667291c17a8bd685ab4e841a386d70bca357a13cc32d0dbd08ae7558ed71ecd07ce16a801703e60a2c11585b1129216bc33b8783082d08ae00b81f305160ccc34a41f38ba6176455d40e981d24b020dac03703e503ae074822b035d03a631480370c4e1a3401b94c480eb021468a8eba80e7218401b86d4807300e49969469004201cc01789d280e700e40398c6300ea03a404180eb04f20d8c05181b486c7189c4fc427981d203ac01c8c6300ea03bc395882704f203a4041807316ba06d41b18005083a49748f743638072318c9c68005194109e601c8c630b7e189c9c68ca0836b01cc1c38b5c81d700e40418c6300ea01cc5ae80cd0be606d46fb82ff17e101ce010828313a609dc0cd80d70072318c1428ca10b1e01cc2f781cf193e40541ba8c2c8073008401c8c9f03de00bc4e9806f01d60a1413b8ca10336528c2488c2d0b26326a075c02f007203ac1548b5d036a09e41e883c31b6e2dfc47f83d3084239fc3e88363090236f41ac43c3805e09e41e880eb16ba06d401089d300de38941c38e1f06560254651803706b109e60758b5d0ea206d61548143128e021413c403987ba102c01081ed00de03ac90e82a919420ffc64785ed206e1c9c3958739104e06d4651925d028600e40d182fd029a30b20dacddb1ffe2d742c48277293e066c80a8c2c81d700845f880eb05060a1413b89d319420fbc0cd80d7295201bc64f88b127e604ea075cb5d17e200841e183ef051209fc4e9819b01d630b417c81b481d703ac1f643efa9520fbc48089d287df03a41edd3f306e2241a1e1cb5d17e2328c1e18ca107b6327c48089d30cde0fb69f9814287b7328c1ed83dd881a274a1edcca116ba008407481ed07fe4fcc64785f312210f0e2058bf105fe267a1decfe700ea01cc4b9438f802e0e3a1dbd06d0efe05021cdc339061d0e2606c85ed039d06ae0fa81aa84e709cc4a6437585fa425a1b8c2ff05aa5282068c4eb01a103ae17a80ea86db09dc5d4405d81e61ca402e4273853e09cc7164365805e23a21b1c5b9188d0d2635486ad214a2334984433fa18203fa165d21f05950b364f98c18842b30745268491183d06c670384711c6901c60388b78835b13cc464407180e228820d2d4bb23cd01c65b98071092e2e02038c071035a0ffc21f8b6b16c62df41d98677078a06c43468007074a069471541b180e22dcc92e8b8527e62ce432881ad087e0ffc33b83c516fa2d8c5b583b307460eb400381a51ccd06b65ab849916e5069603a806f16ae10344ca4071895201c45c281a516720cb411d41a5a9520692038c071167219dc33282ff0d2101c603881a59702125c5b9407185520214254812916c601c402883ff081a451c5b5899502ee2df2038c4a9005e2d5c4ca80cd010601c40d28dee835742a40169192834b0bec0558b62827b086c10c82da8277434c1cd87b6820747bc5ba85c316b9038e1b2836c80d707d40bf845d005a06da021cefb11d500b6081802d0356069414381b10086028c09282f12392001409e8419067e0ebc1a490f90de206b4339867924c63fb418b80e303c6052c9f98881042a3c2c320806a81c706ac0d28287002e06c4021857d01c60fd409d84c905990cfe0d8833e869306ac0d28287005a04f41d790f90d1904f61a48017034a06ac021813d010220ec22b915d07f246441c4808f0d1a00dc3fd402d8d1200140d891c91ffa0d2400b8043083a2a7c1d1859d0b2e4bf474c802d017501ae20784d700d601bc527434985fe115219fd1c9000a1072117c22f21550c6e9bd83b6862349ac12c42e59d5205f40ee42cd90d644a2160c3af25060f22153c4a521d906e693181b884fb175c95141f983b207e204fcdcf013d02d607d907a8133026405a427385120d8a12bc9551899089e19f870882b7056c1b441c18dee3cb20dcc27311c105ee767856282ef13741f641538de6) (q (ReplayFast.packedGroup 6 0x346030824b01a20bf4248847f186a300480a918f033609dc5b640d184963aec248921d1801014e042805304950046026808500e60004125801100a72c2c602812900a6487475d405382520bc417e8c39029a247475e8737065241b43bf8b710282079a008c0730002092c026822b002e0184008806f09362bac029819b02ae2c0406c83891162162426682ef003e434c43086da80a7014c03dc0d70bde01bc0e7858905dd014e17e8fd115b5004603980610022066c46d80388023014c03980610cee013404280010496005c13b806f00f6007c17e849b01a23af406d8329063e2d1c00886a7020242cc911839081b719dc5988be5048a218407e40d19eba04a40558be506d6218489c407b849601cc026808500a609dc0378061002e01ec7ae81290156126c1b58be5099a21841a386da80f7092c75d849b243a0bd45f28bd110c2038416a4053809a02140398001049608ac030807b03ce1c0c029913d2345014e042824b01e23024037921d2946014c75d407b80f619bc0788c0921de3af203dcb3104f22dd2039c04d00e627ac03d80851a2a034475e407b8002279c125807b0922278a03dc00113ce0184125807b132209dc0cd85ef05fe01344c3807313d613ac11582ef0b1249ba03dc04d130e00044f3807313d6024c030407380e61a9c03d83711ac501ee03986a7009a261c000824b045601840428d15135e3af4194899104ee066c90e85ef00ea007c17e86d720aa26f47c2868b100205341058ed3044a097c93491a50ee101ce0268987138201cc00083da80e7021468a884d135d01360398751003e06d4026800113ce0184125807304ee066c2f781ef020627aa039c04d00c24fcc4d789910ea251ac00f8073031e27aa039c9bd135e00dc929890900e62702026c1f527e6092c030807b01b601343a882f1003e068c08d84cd00d606bc0bc411b80de43ec458836b0fee07240518739123a049487881bb037e30245ba811b063a316a0dfc0370bca0d4a0d1c061049601ec06d804d00020a2c3a882f100de07d49f986b5034643ec458836b0fee072406c80a30e72247409281b321e23f4c69e817f023606fc2e28dfb02ae23420dfc061049607b400094b70dce179c0158945057614a423741a38d6a1d449f984cd00d607ec498818f8b8a0cac0c7411b80de1c0c87d87f51012046c7fb803882372dd45a382d7007101ce01c831d051e171c7c8404d802e09dc02680730335040e442803880e7035c3a8946b0e0607b40379015227a12444588c35099a01cc0358c3d239630da06dc0010496018406d827728d6066c80a8c3881b700049f98c0500c22dc406d80370ea2007c9298c5700720c742e3818e81b700049f98c0516e201840d18cd480f7018400080e90496005c037808300f6036c081827728d6066c80a8c228207092c0308c7b27e6124463b8677169e171419a91830235036e12593f301d24aac03d806f03da458c2c7819b04ee126c6028b71243a1d5c9a7407b99aa126c63f40018496018400080db27e601ec60489eb03da06fc0cd8277243a01bc11d8c7f0b1e088c3aa882102064e3211dc3ff007210fc65e88b519a106fe12581ed037e31fc1ff8039087e32f466883b300de07320dfc5ef01ae092c40c872320da20941049015092630f43658cca80f7036c12580610dfe01ec84b827728d6007c0cd85ef037e0ffc01c85c30c222074836823b03da037211dc9bd1f4a27720dfc2770336425c17880610dfe0ef40df89bd138e082c2c782210eaa208487f41bf84ee066c12581ed01ae03cc0cd80610e56209c472803880f708ec03086ff01b6000401c85e1020609f403d83ff087e2d9c5b781bf104e420a03dc07b169d09f601c824b03da4fcc057891104fa020c1de9167066b2f941958e5484fb4fcc1ff843f17f632dc19582510ed6136a11dc0db27e601844d78991034717141958751031f007c7a940dba9520004125806101b6345407886ff031e068c57583ff160200e42f680d91fc9068e12580db1a2a018400080f10dfe07b48b1819b0072170c8b3827705f5063e030824b0002036c07886ff1a2a07b4094818f1662068c5f2916303cf09dc0cd41a380c20ffc5fd803922b617b4793418f81561714488916717f60ffc5f240f1961e04a460440dba12e0214000824b00c20bc40298ebd029a036c5878c0913d643bc48e82770e6e066c83685ef27ed036e75e814d01a2247439b906d0efe05040cd827721d609e419584a881a3261c19689ae80a70bf456d8c3d04f22f42000c1fd0496018492e945d010a00e484b82f1003e0bf406881a320aa09dc0cd8b8f04763af4078800115b602b44de4001803e005c0a69015130e26bc0f3818f063e00044e080db0d4e494c02989dc8477345480a92e681e33af40788987135e26f418f820b138239bc129880081e307b406b80f10e4641b484a8225023e434480a8adb18360c7c5e841a38be6264413e8f5d168203bc0a68a4081a3425c00f803924ba07f4a2e8085049601841208a5d0b8e033473d828b1a2a01bc702892b11fe149473f925506b2488c6ec406180c20344603802f13d20ee458681e9002e2a5c90e83ef00de007c17e83ed1876335c450814d0d4a36f40d188570e761ca41e9406187722c34667817301a2301c01789e903d22a5c756921d07de01bc17e8c3b029a) (ReplayFast.packedGroup 6 0x4e84479404380e64e842cf80e10516396400c80430ea2425c88594c9070a04ea070c0ab00e700bc00f8109022e0964084801f05fe01cc13b910b0032010c2cf85e505fa1624051810301e2046c0a78a391492289452580e122d9046e4dc89b7134e265c4d6811b04161db4414414f85fe0bf417881ed00de03bc393872b0eaa209c110814f02362f6ca518b96829f2e541058bd882371bfc7ff905d0bda2e2a078c0730b3e005c07888cd0b66442c00c80430276046c2fe81df0a3a461c215801081e3442c00c804305fa0bfc039859f0206028c084801f04ee04ec26685e50b12053c1ff8f7b01e200441c68ee101c2170c35b89b71ff2304a0a7c63f0195045e8858019021201cc2cf801707262334021814f003e179408b414f84ee042208bc2ff05fa0ce409d86c1022d04ee2368010822f0044425850b2092519421c84ec821301cc2cf80112216006402182fd05fe01cc2cf8103003e1794443838c820722fc82480cb90960042039c2ff05fa010c00c910b002e00bc03988bf20920ce442580111f2e09ca039d10b003200bc88082ff008600a403980778362389a039c02f05fe00a40399101003e2cc40088e1f070e09fc1c9881680e700bc17f82fd0086006488580732092212c142801080e70904017910105fe007c021801922160a1403b8011071a3b840658029020601cc3598e5e80e7156435d862f0caa20d43c8833108d201ca081c6b31c89032e77086170d663cd415d8ed880ef00bc17f8043003222fc0149101003e442c1298285002211b4425868904c6130413b8ee10672444436080771fde054c48c8fc10b0d01dea3292530a15010e00c910b00ee0bf417f892b010a1154909802d03ea08bca018629005e004402184172222242c0658277062208fca3290c306362f7408b8028819718a431880e50c0a122c28e91bb02a60c02021c07705fe0214017802d0c52004417e9213280608bc22a892b0d12007c00c910b0b120e8c2f280cb0c62010c0aa81091cfe01c4081813b165e262c59d8bd3141904ee5e4916508ca395a081ce7f02b2040c8cf893a820739fc0814117a58e113462f4109872608f2065c07705fe021401782fd045e00b422a827701960e4c11f918b180501de00c8751067602140e8892b0592045c03b85970b3a03fc50e8eef0892225a03bd09700ed040e7438d4e8087005c02184810fe103c65e68b8917ee26ac8098bf481c3075c01040db9c4a381c15d8e3481a322bc740407b8b86139c58440198c52006203ac43f01090066345858900f603c40688283212e01d400c80db14b23f1c4bc8aa714660bcc2f78333104a19948368aa9103a1bfc82e40db803201d4345833b03a2425c03d80f10ea20a0c00b80d10c96036c17a82f718822b745eb866518ba310c00891850dfe307c0b88327074d036e00c80750d160cec0e9909701a215842d08eeb05ea30942498c3e803301ec07880190506125c00840198d16425c03d80f10506005c08180db01c2165c00c80110212336a070c1031c95036e345833b03aa07440f2909700f603c43a88283002e1a142b085890a7a25248888dcf230a046c070890d19b6133406d40e1802e03842668c0e81c3036c45680e0823717f47bc41038d160cec0e986850ac23bac802848480eb1a2c19d81d303a2425c03d80f10ea20a0c00b80d1215e1a1432580750cca00440818c5d230a046c1d184848237336c0848e8d0bb64ba40b886ff064e1a6c7c486151f8d0426244849712ea2a8489d8a30820715842d08eeb020101d6345833b03a6425c03d80f10506158403a85a11dd60044080c49511d901d62cb868b212e01ec07887510506005c2c48085002218e403a83ef1d76179c231927101fb4cd4095812d15a9038676b80db115225ec5038aab052a29a206dca2d24dd034603d86850d164c4c0688597263218f446680db0d0a1a2c070935081e31a2c52b40e18d0a1a2c8958a4301fe0cec0e8918481b71a14345931301a201ec2cb93190c7a23346e7820529161584332829905360b0c16593a10ea20cec14581d103a6032c7c682ed23f642fa068c6850d1615844949350819b03947bc40ab84ee0a0203dc92b0d16072a039ce0d1c160c0c75e4055848203341c34053848a3af2026c2f90211012600b885f0a310046029801105fe01cc000824b00c201ec5b88277033617bc024935f00220bfc125800100e6014c03d8b7104ee066c03085ef00921a4434980d7066e01bc19d81d1009a2c2c1158017255633548b18c7b18ba461462b8055198e1e1ca518c3880ab1a6c0b8814f100a015461c878f21962412024c66d0cf219dc61c93b305ea012203dc001009a014c7d48b0b00220bfc039824b0456018403d867711da000402680531f520904008806101a233542e280cd0155034617f83dc815704ec28685e11d5d01ee120801726be4aac66a88cb0b8a2444666914519720d241e1405380220bfc039824b00c2014c33b807b033609dc140869280a70044039800104960134115801700c202ac0cd8b0700a60bfc12580d70bde1c0c037913d039e468c2c488d106ca41d2055c00104ee2344000804d160e014e039824b00c202ac029806f06d5014e00880730002018426680530cca0dc436e40538cde41d2008c001009a00445838001009a092c039801100a6021406881291a89))))) (q (q (q (ReplayFast.packedGroup 6 0xaae0179478854f00bc91f429b802e218214cc01710b10a5600b8856851f00bc99f428b805e47ea144c01710a50a0e017922e837b005c0de40e7805e039a140c02f12e509f6017897a84f300bc4d74273805e26e2138c02f1361098e01789b484bb00bc4b34249805e262a123c02f1325090e0178962847700bc4b54239805e2662119c02f132d08be01789a4845700bc4ce4227805e2682111c02f12e10886017897c843700bc4e74213805e25b2101c02f1319076601789c283a300bc4cd41cb805e27420e3c02f137506ee01789ac837300bc4db41b5805e27520d8c02f12c906be01789aa832b00bc4c04185805e25e20c1c02f12e905c6017896882cf00bc4b04155805e260a0a3c02f134504fe01789d8826f00bc4df411d805e263a08ac02f13b5043e01789b281f300bc4bb40c79b7a0664258850a817b04bc426409d805e26dc1ff8bf71cc22ffa02ac2650d8e0ce417e8ea90afe027201ac285006a03fc144803511fe39e419d81d104fe043c00c82850ea20014313865f0cca527c09f82a303963e8473f81b0806b0a14087862704fe031c19c80bd000a39fc01a94611ff6102c00983d7046d00d608780050c4e18a413f80c7067202f41628e7f01f20be408e80a106960a2408a8039079e050c0958ebd006a0c8c10c82cd00aa23bc1eb41158c4e3a1a05ec627000a39fc05e922321d208e41878184817b17d40208271017a0612063c0c7022a043c0028289006e1a1c32f8663220212a404280b11f3206640cb40c78c52005c20580c711a10456332810f8c4e005c36b86a10d461662086c2af1c41020e142802f01060bc49844083a8d60a1417e8005005e020c7cc813704fe18844968f8f061a2412041c2fd005e020c0028d771bed040e05783fc81d702140d740c581d6031484b40eb94ee055464440c594ee01840b894a9021a2fac53b80c515de007c01780eb24264674a3580731f364bac9248dab10d503ae030810301d63232086ca77018a2bbc5f5801f005e07d44e68083021e04340168115189605f4544814716ae0cac01b8c8c828f01841298a7500de04ca08ac31d064201c40da8c8c821b29dc0628aef03ea04542108fd31a7a05fc884810c822b03145778a77021e00bc00f80eb005e27340308beb025a031457782f1191a0cac190946b00e2312c6138277173a05345d3822504ba2472087ca77005e020c0628aef0d1601845f5812d003e3af490980eb0ff651ac1099386818b2fac062832900e20ce413b8ba7005e2734030812f031a043c1018ff514ee41f40378e0904160bf4613410f97d603141968c8d003e0c7c6259253216a22cc0ec8a77021b01842468529190903160308beb025e0634119408d805e107202fc02f082d00d676a82491cdd00c601882b71ea500c68dc8e2500620e7c8858f50806300c4a308031006a3d349e9910b1ea216247aa862d089e46e47128ebd048e04340628f48806b00c401a93d31d7900d6018808d28c23d542348125006a129c7a781bb1fb2017a046c031021e3af40468045226a3d248dc8e25021e3af40b380351e9e0e5401885bf1eaa1b7435c8a78821f3d2401a8f4f237238941ca80310b7e0d847aa86dd070502367418f49006a3d3c8dc8e25072a00c40928463032a06ec5754035888a3d2c01893d32262518475e8e831eaa0f6411040318b7e46e471283a91ea200d474183a11e92086c0178f3704461d7c0a38609037200c408a8f4c806346e47128e8300623d4423a81831f2a046c7928ddf0402043c7a5808d044d060e8dc9386822b46e471283a91ea200d474183a11e92088c3af81b9028e182410d8f37022a00bc2228f4b07b202342d281c707d61064291818301c6477c25282428373096c2d382191e2a09947824183a37211cc2e68183096606e49c34223822a46e41d483a11e9200d47418f511c4a1eac38991df28fa11cc7a684451e9617341ec82a6828f0ea47a883a11e9215bc2a9838b101e164208ac0351d063d3c1f0822b21fa46e47128f4f006a08ea02fc5bf0c961ae436e8b0e806b0ea42df8045005e0e8402f8f4f1fc23fec1158f550dba0f5435c8f4b006a051c11191c7045e4f9c0ad405fa3da3d540178f51237238947f08533022a3af434a821924063c1402f8f24845715a41158f54848f3d547a891b91c4a3af434a821924063c1483b8f24847706ec7ec823b1d790916017852c8477059c4ad422f87fe091a115c4610071088e0168892844311a401c4205805e4b6207dc03f01f6013c03c903a812b0994363809483f72acc1d681e705de3a62080c8ed0202123c49a41e7851223ba0f2c2c500a1075e0f781f112d902b6056917483ab115430f41cf89ce462405241cb855a0aac75d82af1e45070e2ba92ea837f1a1c2b481990c6e45043fd854883632c9c15c402b963200aa0d7c1351d79068e16f929a831f13844ff40fd810a3aec07e84c682f34bdc54a40278b8e009a0b8c4971911056e83a92f325d1055624b806082530084094814282a723f49c940078cee001a0a7c373096e0f1c88785c103c6006c011815a806700cc758413b9d460d147ed4095812a094c2ff926106d1046e16e83391515045e9f388d082131acc75f84691ec5040e09681c2815700fc48b903a80e701cc021c0ab008503c69d09308808701cc0219101274227c4021807301c3) (ReplayFast.packedGroup 6 0x80c59e8a13163a075c00dc14d01ae02b4079401380360bfc009401b8036018c0a088dc80c7006c314815d05d2079c3a88141095207ac03182e9043e0f2429e8629000a189c13f912b0341006e880809a8027004c00d90970825006e80d80050c4e09640ae80130036102c05883ab095218a41d88005006a09fc02b88f1069e0a445ad8b650f822c7a02bc05711f902c6009809b828203fa00dc751002702c40ae83b1050a0ce413f809b0c42004c3788dbd0036076c83880850005026e5068b1b165e09240ac81ed0399006e01a80130de219dc6de901b02ba001418c93070036026c14782c501ce064480088bf155a0564712409b8cee00d400281e305ce2ad416a818b013606460ea84208137400404d418b83c600140af89411fa6026e0018a0d26462ab46b5401b8036008c04d8fb503c5004e0ae8005078a373c1b483c906e61aa4009809b043e117421484a9032e0ab41c78c1081630dec19c827f0d8e01e46e7809f0161050680d814082ef0ebc209415d800a189c73f824102b9050600294be827313a40d241339afe0402097c0d501e501367c0804c81ef03dc13a412b9be20f64715411f893200e2031c4010ea2050c0f38067023a2d845ad90370e521fe48d1806316c90466711821f0ea2410a089d1011c45043e154900082033ce48dc8e2281d738fc11540bd817a325c61594a3175502f6256903702722eca058d47103c5018e00b86948067018c01940ad8e4e1c8c3c0906d028101fe0098118809312345af4037802e00dc15083f6806f005c0f986d700e63e6a00bc0190092005c33282df057a347c11881e9006e1b6c14d83cd053a02f41794049802e0b7c441801705be347c01a865f0cc6012434382c902023cbc9704049802e347c1778100802f197c33186cf002e01fc0588049125a0da46de8675015a42f483240ad9ca24e1a03fc01703d2199401b807f23720214773407f8cbe198c056807f002e03ac345949f0afe4e1a075c019201d02b605686650cc61b3c0758dbd01fe06041b486750a3224b400b8037067a13ec291818b270d02b607586cf0cc60da414c8519125a02b400b803707fe14141e08831270d03ae33186cf06d20a6433b8dbd015a00dc1d29097067a14145318105243d02b6367805f052a1464a3080170cca00dc04ec0eb2202393200bc65f0cc60854058807f03d2199400b809d015a125c1318c13172640545eb8073293d02b600b86630cbe085433280b1013a01fc0f4803713ee09745248a47235a289204ec0170cbe198c10a80b10512199401b84fb013a27dc12e8a49147e00840568a44813b198c32f8215051213ec9d780170cca00dc04280b100fe1b4c26681e9091a01cca4f909703fa047c318805f01c615fc12081130256027413881bb0466043c0d787bf0265027602f812f02ee082c0379015013a3b520bbcb91171605dc5c4412f97aa2f340bb8bce8227065456b8ac1202a2b3200bc65f0cc608540588289067a04bc10a8073293e197c331807f0cca1bdc3498037010a02c414486d303d207f427d814f00be047c0a180e30226005c970873107423794157854a8227070408982af086904be32f86650cc6085437b80730d26527c01b808500fe0a240f4830503fa13ec0a7812f023f047c15192b305da3f72097c0b103fa01fc14484fb01c6017c18f812f065215fc3698133038239b41aa8191022600842469269036a32a461794a3175d07067f0828b057e3a82099c38b0afe1bdc36986b5002e4b840e0831d1c760e842d181331bca3bdc3a482cd1da10c76459944321690c1610a865f0cc602c4144833c85e7176c244849714c9085636781e90cca00dc1b48dbd0cee425c04282151d760f34097829c842b1b3c6de909706d219dc49681e90cc6199401b83cd053a0ca418f88d103020bcc10a429d9d1a122424b8a008463199401b8084815b160c0564181925a0da4118818083d300d400840ad83d202b20fcc55d08b1074e3808402819b1814066407983a607e2027c079009d09ee16f86da84a7094c2ff420184823e1a0ccc3050119042e100810a823304648df41219c3a0bb47594063873e130200ec67713de44249a98023003a048441b928913ca0fe499e831d03324274357805f00c64f8c3fd827b21d20a720f5c1eb03d2091a0f9c627003e07ca19ad10101c203fa16fc2cb003e425a165c627011a0a8631382cb0c4e007c16f429f853e37ac1504333804201bc08e433194f20c8e037821a862b142c656850281033d6404083ae802f199400b40f79cee3a4200bc01701ee00dc912863d054648f4129925b2212408207bc6a7062a426412a4017864600dc912928d01ee001400f83390cee23dc5c7801123da0cc400b82d32212280c19e43318cc61a2c919819906f2149419e432384ee00dc91e4017802e0d8a017c02f1085075e01781d6837f005c0df41d5805e07520acc02f02b1032e01780ca863b00bc6294029805e00a2000c02f00010046017801083e700bc0f940e9805e03a2071c02f01c50c46017833e860b00bc1cc4119802e046217cc02f06090bb601792f085bf00bc1a340c1805e0302027c02f009d0b5e0178442852300bc14840c9805e032216ac02f0a6d0b2e0178fce8593005c48642c5805e4bba161c02f1f61061e00b8186857300bc76b42b7805e1bea156c02f1f31)) (q (ReplayFast.packedGroup 6 0x541e88073003a00f41d78023228207f4014843f2212038c13b82a680531a1c91e80c704ee15b2011c00103fa1a34a1992eb1096023c2598e14803b00540398d1f007a0bfc1e882fd03fa01148f686410d1a026421f81a90b9a00049318f56802b002400e83ab0029007668f82ff003a0b0c00a401d8012347c1ff81fd009e053c25780cb236a087c00ac00907fe07f429282ff003e0054343801d08aa43e48cf8e86803b005401b82ff0ff6450400483ff03fa14940398001003e00740df8079032e09b4050401d83fa1494743808b05a5005600483ff03fa01cc00082fd05fe1a34a1992eb0cea19cc00e801510960ebc0489079024100760fe8525003e484c22a8085034e36ac6b3894101ce09dc1338e7f10d64a2a00ac0730012347c34686751f364bac1d091b907fe07f401b801d0006095c45f81db03be016c00a802302460c541608186803b002403992eb2866347c34691b900020ffc17f801f06ea07f401b801d088a173409084b31c3a518c21f827724c6099c9c3803f1559007600f8f570402015412c928a80130dd417f9101011a000403981fd006e00a489883d11a3e002400e850b013a095492d8877072e27bc169401d80e650cc00081fd087e001c00e82d280130f448989101003e07f401b8033087e06a416b884b1dee45043fd90591fae0022019d13100be44040fe80370a160274145922504aa057c92d8877076a0e5c0f184b91cb900a668f805f05fe4404039801f03fa00ec019946106be0d6c1ae81b90c161a3400a8ab50a6a3acc12b842d005202e201dc37505fe02340008073003e07f49e9921308aa021421f81a7007650cc16b89410b8204ea01dc43f27a600dc8a083cb1d0d00ce02f837505fe02340008073003e00dc03b91410d0e02c46f2803b006618ec1078cac81630fcc67e8369096a0c5203bc00122020bfc00f81fd109601dca1992eb2092387401483f505650266145922502be0322046c2450042440417f837503fa00dc0398e25011a00e4096849917c502360468115035e071c08f81d906420cb4195858f026e050c08e817d04ee3aa4075408d85e202640568117011a0cac0a68071123a09dc39b83b70161026600f82f1013202dc2c78e30816f02f46108be306420534196832b188a24740a18b4b173a09dc39b822522962e8a04cce171c32163c61081b5202a041a044c27703ee02249e9804707fe0752044c27709fa00e40fb808907fe038c1804089807213f40398245063650cc932408780fe07f402e917d2392069c1028087055601cc4aa82ff28661a340478f9b25d6484c93183af1b5625040238235013239fc5964087807207f41ff88a727a60c0202ec2ff0109016600f82a101e1013e00f8e868077379401d8ef6807f0874234878a8077116c74d4033826a0b7c8808032805f077c0d1400b80ce002c08c8e808017019c080802f007e3aec1508f43069a22bc0518d57009e197401d838b0ab60d5c3d087210e6a019c0b780b700160224043813102c6058402e404f9d76064c79b403f805e019c08082a1071600fc099855b24da40ec02c80d11e063cec1a887970f3a1e6c38388071026248c82381c31e7e11cc8b48f45009e3a0426f8f36809f013c12083811e6d070e1548dc682670a847a140d182020d3408c80d0805f019c0178132838306ec2e280c4837b439413141bb94f202f68de8c8b28d202f410d80c503760bf4614901506d906ee05e83312202007c089c1b51c6502f61918112800b001405e40c5800a03120dcc0050385032e00280ca800300140004011800a0042030c00500c1038e00280e280e300140384199800a0662060c005018106d60028950834b001449341a1800a336a0cbc0050c0d0656002827c8323001451a418b800a2a3a0aec005176d05660028aa6829300145e14147800a06e20a0c005149104fe0028c12825700140a3411f800a04fa08bc005186103ce0028c1681bf00145e240b3800a2b2a02fc00500bd02c60028bb2815b00145fb409b800a2aaa046c0051965020e12c807f800a18c203cc5691ff606f403f403d807a0afc0d482d480c70014046403585ba0a7a00dc0050679003600693948027005c251400d8d763c42002c0050c4e09fc142800d0036102c0318e7f00260e1c10f87cf046e145c33b8e988027004c17e800d0069018e00d840107160034010828504fe004c199811d163e018c0f68b2105fa1c8c0a48b3e803700340108285000a189c8808245070e047c5a5400d8c520014313807908164404041807908164404142800d055a006a03cc2850c520034002862700f2440404d82ad01be1a34a3084c0813718a488080050c4e020e1c3834b073e020c100407980f20eac313800d000a3a1a03cc00d000a189c743809b0742004c142862904fe00143138201015a01e408b40ad8c520034002862701434e54059886c81370bf4009406596b60cac5f74063969610045ad4035850a18a4002862700ce0804199401380260ba200dc0050c4e04ac719401383f600d488083ab0ea2079c00680050c4e531a006c629001a004c20091012726004c20091011ca2003617f80130bf20fd41f8840505e21004880815d000a189c142908d006a09fc19c82ad211202841878e2500c648ac00680650936091c5928b4303da006a032ca111446534c032406396aa) (q (ReplayFast.packedGroup 6 0x1bac2f585e90f021ca401d93f328d6005450793370c9e0544388401380fe147c00d803f0b8e00740f88013007a0ddc0f083b1006e073c00e8029004e43ea014c7f50f760f9c013c4e11531004e01f800f0026010455080e9113600fc2e3801d22e6003c0f88703071605ac54d84d11622009c7fb94c1296e1fcc3fa81c501a6035403686e70bd617a43f187bb049a12ac1f485570051010600e84e7220a00ce9f98014802700fc2e3800f003a07c401e80330faa1f643e987bb0e52206c3f980ef0c1e43ec58885bb00ce1624266801309060ec41a683e48067007401f838b0066139c27080371531004e28f82cb019a004c961815a8027004c55240338b8e45cc0f8870321f6009c7fb94c1296e1fd40e480d301aa01b437585eb0bd21d943dd803307d20f9c2ab8029076202fc23b403f803a07c443d80371446421c2e180a505a21fdc3fa8a0b0fae1eec1f483e7076200f41c5803f07d607841b3837714360ff401588850392034c06a855d0dd617ac2f4847706d601b4014403f803a07c401b8a23014a1fe440d85c30e06420c50b403d8a3e018a007c00f0047170c2e380371445003e28f801d05f6018c00d80cf001e12a450584e904c21fd43dd83e7076207841bb88d0801f007401184e90cde172c194800e8047147c031801b031e007406789f510ea0e2c1f581f10e0643ec0138ff7296e53043fb87f50dd617ac2f481c901a6035403687d70f760fa41f38557076200a40f0836706ee11dc500401d800a061400e80f9050200dc1108699032a1bfc011816702e60ae42448fc303060054039819c803b001401b802302ce061400e8243032a024c110401d803a00140c2401d832a00dc11086ff04ee06c42f7802302ce0ae48d187f30ff241b440d803d047606243588319044a00fc300905d04be05c410c8213042e007201fc195036217bc105825e807b468c3fa880920d21fcc3c484eb0d360c9c3a08307033e428442d80148047008c01b8221032a00140c2870304ee51ac0d8802102e217bc2e188b722dd008e0118037044200140c293f3002a0654121807f050219442718145091217b40c181570445008e00282830309005600280150021007617e8008802b00749a282770046005424b8a248047005401184cd09c2133c01e827b0d4a2fca01ec2c70047008c2f78015006e00f4139825d03de22140d7403d8046005438181f122bd00ee034812e804705040118014803b00740a38015015a00dc07983e30281008e24b8060803b00dc9938037058e008c00e803717f1008e00a801d001e00dc139400f8e0607c487d94b7161202bc7fb87f70fe61fd43ff87170dd61b9c2f685eb0bd253043c487e30eca1eec0e281c901a6035403683e707d20d041ce8557006600a425583bf22aa1ee438980230e9a0a4c0ba800f0c6900a61a08029077e45543d187130f2e1d342138356806707fc127402986861e5c1ab842508461c42007c557073a0d040148023049e07fc181800f00660efc3da87a3100e1e5c0fc88c5022100ce2558343105a07e2014c7b9106a0efc0fc84aa80471d84116824e803b005438182410126171400e81f1004643ec41f94b7161200ac3fb87f50e2e0c9437585ed0bd617a42aa87390f021d943dd8029015e074c0818ff107d2034c0368341073a093c0ff822d0ebe1d743cf85310c9a0d5a014c14311f22e245ef806503ea0394428814b0ea251ac01082f1179a247414b82d880471ad4163401d84ba005424b8278802b007459b801505e204fc1318037182a1d445238ad5037a427c19785c50e4a1d94128401d803a00dc60a401d80462b545fa813f04c646bc00e4023802a0bc43a84015948e00cc1208015067201fc09f82630052018c165806f00460e1c70f8bfd034a09a4133830f17ea14242e380cd272900ce09f8263002a2cdc5238277006500a600a813f04c6291c01480339726405417e8bd68053005419c8067148e09dc59b802317fa1814072830f00c604fc13182cb05fa00dc5eb8c15029a00a439e872b123a03bc09280a3037a39fc4a9877b074a0302014c785104e376c37582db0412122c1d2850903c1008e13181ed027e17b481b872b006e209c6ed8c14803b09dc5c940158ea203f2004c00b1c45001684b80019a3e005417e82ff006e00241ff801d000201d40428073000e001401490f9256e008a014c00105fe02141e8801d002a007c0448086804711541e8801f06fe0a3417c80411cfe008a002c1a700e60bfc1e8802105fa007c5ce8225062e1bcc7cd81bf075e0d9c00282770402008a002c0050396454c115400583da01bc002402380420ccc5ad811d061201c2003cfeb25d636aa000c00907fe005417e82ff006e0004285807d0b0e519492d901b01d900060399475003a00241ff8015000200dc01183a1000e1a34a19867308823c82003c07300420bf417f801f23da1c6c003857304020122011c07328ea007400483ff00020bf417f81fd006e0ebc01191410ff600a4146863702fa254c040931d29a637e486a82d2805315b413782d30c764d9a00ec009002a008400082fd05fe007c0fe8037007a0eac10f810505860e9400e8143087e43c469e8cad12664f9c49c80cb22820be477f8e7f009100760c6850b00fa04242c38e5328c9005600a801d05fe0f4400082d305fe00dc00483ff1a3e) (ReplayFast.packedGroup 5 0x1bac3fb802b0f02192c4aa8a27002a27d47ba91ab039204f200ac073001206442e18005146600f4273802b0c96255444286e701860b2c3a893f3002a009c1908a28801300141658073003a01bc00180190b8600fc004875127e60bf400a802717420c847a9402783ea05f40d58ea9272a0a1c1618952801300fc002801d00de000c00c80371592009c0208045002a0bac17f8b9b05ea002201fc01d00de000c00c85c303da01cc44285bb09ce3dd41b588b10dd61b9c3fb802b0152029c0e480d501861e043258955007e22e456182f505b2125c08590f4807f1d449f982f1002a0aec87a401983da01fc00280df0e02006405280b30fee1fe43a887390e520bc48bb9037092207240ae814902da461c0928210803b00740028227007a00fc0108037045e0014113812b0b8622142dd84e700561bac37387f70ff2192c061878110364e3403981d112aa08e40a682f505b20024158804985fe005201fc037000a089c01e801d0256008401f85c3110a1bac2dd84e7005601cc3fb87f90c961e0440d89550c1e08e40a6813c808306345e38041004d01165d08327159101065e3832d159100fe117806f146d00f60f881ef00390086010800517610086010803b892e066a01cc0370a190036006938680530e2c03140278dfe170c279803a803307c409c4003800a018a000c00100060b7c73f40038482099403f4001804e0bfc01380031ba6010400c803d00521c64418800102ed00a61208003004e079403f826b002a010404a801f00a600f4171923d001e356c09680bb0071009e12080272072374c1209097059600a40298c65007e387a020d1ed0007090403f8029004e09b413580230672000c0268014807f0594007403d848201fc135826d00b2257c73f809728fe48f415b802901fe07d46b380f7013e3b740db4029a66200b407d80fe804f009c0be923c804f001499482fd05fe014401481f5035600f41538026807b01fc129826702f63c6a014d32905fe014400a82fd248a02d4013807f0672094c03981a504ce05ec0078355270e49a40868e06804f0bfc00a82fd00e60c4c8458256804734d4167801480270bac00a400f8042003c00980370135004e00e800f000a05640f88071015e029427385c907fa1fd406b80d90f7606440c583e70762078403183770341003e0078013004600740138005140a00a437f84f3065e00ee0d68827108e445a013c00f004e00ec37f85c7003a02bc00293f3002a0cac1288767108a05e201dc005005300dc5544027801e004e0028a1e801f007400980af10f621fc05480a7001e07c401b8a23210e170c052802b110a2c243fb87f90aaa)))) (q (q (ReplayFast.packedGroup 4 0x9200bc001057e0ce402482a90002371c00c801b043e041401280170022488c169910928ca0072012c10504ad006e1548e7f04b212a4002803725fe3af419688aa80330eac0004017820a00bc72982e100324a32000c339000201241548025002e001401a801b005601240008025005a005c0258031004d00d61d0804a805718f401782a4802f0004012802d00920aa445f80170055009601283af006a00149ca938b10da0f7c0cc4035800200941d78031a8d61c62012c00100920aa419c836f00620df42b4802501ea0be401a8637007243e41548025004d00e6136807e806b00dc335403185520ce41b780310056484c023820710d500c61548017117e484c6b3868c8003017419c800100920aa400282fd006e009c015929b0a76006e45e801a80574e1c89680db1e22086415d8eb4804f4e1c1aa8e41055e009a000c001000a00e200bc11b04d609b41cd400180920aa404282fd0e320ebc0188d1f0552000400b893f0021000638c800105524dc47cd92eb0b1a00d433d818111a1009e70382191d69009601b92788043170c0944017802e346200ec2f904790066186830b06d2078c1fd8269051e0092004c00901ba01fa00ac2770013001401b8009178e00ec51b400980420014039801d0012064451985c3007a01ec44285bb09ce) (ReplayFast.packedGroup 3 0x2006c3ab05a5002612d91d4800f096c10640058002440400380050051001e01b8001009206ec00b8007055a044a003c0010376031402482a900120ce417e827705ca4e542e1800d0032001400d802d000e0dfc1b780831e3608fa00dc2a9004e18f498e87728033012400080090376005c17e8005067201ac0d586bf03ba09dc1568b5516a6134c71740178382529a004c03700920aa4042800103760124062801706560cb4254815513f6050c13b81ed0011005e7a980211d79000602482a90002371c00b8339020a0eac00c801b050e05fc0d491091c1e004200dc1b302fe442416980108033012400082a91b8e)) (q (ReplayFast.packedGroup 2 0x5c3a84001800e02ac00380091cb2000408781528013001c024891702a5001e00b80070016002402b8127056a414a004c017000e002c004812702d2092c23383ab11f5002600a801900260022003c0172726005411483af293e006c2b480152416001a00dc0170045006610f83bb1ba614f417c40179cb2) (q (ReplayFast.packedGroup 1 0x41419a869500660bbc006921f000d0006000800e801b00041884009800203fa003c00d00210006003800101c1001e00f800580e60012000c0730002) (ReplayFast.packedGroup 0 0xb7c0028003000e000400482f70015001e02480430012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31791 : (runProg 6 (evenMask 217) (s31791,get4 s31791 0) p31791).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h44 h76 h82 h84 h88 h94 h96 h102 h104 h106 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u124 (R u96 Z3297 96) 124) 127)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s31791 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4915 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2062 104),(R Z5566 u106 106),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z2849 127),Z6727,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4060 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1218 88),(R (R Z5024 u76 76) u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2237 u108 108),Z5774,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3062 127),(R (R Z6905 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u104 Z394 104),Z4422,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1447,(R Z5165 u106 106),Z1447,Z1447⟩,⟨Z2390,Z6023,Z2390,Z2390⟩,⟨(R u63 Z3267 63),(R (R Z7175 u18 18) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4754,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1812,Z5412,Z1812,Z1812⟩,⟨(R u113 Z2634 113),Z6255,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3575,(R (R Z7292 u18 18) u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3828,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4949 u76 76),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2084,(R Z5608 u102 102),Z2084,Z2084⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z6751 u18 18) u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4102 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1283,(R Z5046 u76 76),Z1283,Z1283⟩,⟨(R (R u44 Z2265 44) u60 60),(R (R Z5799 u102 102) u106 106),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u127 Z3151 127),Z6999,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4586,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1507,Z5319,Z1507,Z1507⟩,⟨(R Z2478 u40 40),Z6091,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3380,(R (R Z7201 u18 18) u82 82),Z3380,Z3380⟩⟩,⟨⟨Z696,Z4809,Z696,Z696⟩,⟨(R u104 Z1845 104),Z5450,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2696 u84 84),(R Z6495 u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3641,Z7627,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,(R (R Z4972 u76 76) u106 106),Z1076,Z1076⟩,⟨(R Z2130 u106 106),Z5647,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2953 113),Z6783,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z284,(R Z4154 u102 102),Z284,Z284⟩,⟨Z1318,Z5088,Z1318,Z1318⟩,⟨Z2341,Z5824,Z2341,Z2341⟩,⟨Z3198,(R (R Z7044 u18 18) u82 82),Z3198,Z3198⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4656 u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5345 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2532 113),Z6148,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3452,(R (R Z7235 u18 18) u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z728 15),(R Z4842 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1911,(R Z5493 u106 106),Z1911,Z1911⟩,⟨Z2755,Z6571,Z2755,Z2755⟩,⟨Z3684,Z7757,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4002,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1153 u24 24),(R (R Z4993 u76 76) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 Z2148 44),(R Z5753 u102 102),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u124 Z2995 124),Z6854,(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u79 Z341 79),Z4290,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1371,(R Z5129 u102 102),Z1371,Z1371⟩,⟨Z2359,Z5865,Z2359,Z2359⟩,⟨(R u63 Z3233 63),(R Z7118 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4733 u76 76),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R Z1761 u102 102),(R Z5386 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2569 113),(R (R Z6195 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3525,(R (R Z7255 u18 18) u82 82),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z753 79),Z4879,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1944,Z5528,Z1944,Z1944⟩,⟨(R Z2803 u102 102),Z6663,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3774,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z917,(R Z4920 u76 76),Z917,Z917⟩,⟨(R u104 Z2066 104),(R Z5571 u106 106),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2859,Z6732,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z199 1),(R Z4074 u76 76),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R (R Z5029 u76 76) u106 106),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R u44 Z2243 44),Z5783,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 Z3106 124),(R (R Z6911 u18 18) u82 82),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨Z406,Z4458,Z406,Z406⟩,⟨Z1471,(R Z5173 u106 106),Z1471,Z1471⟩,⟨(R Z2398 u102 102),Z6043,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3319,(R (R Z7180 u18 18) u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z660 79),Z4764,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1817,(R Z5422 u102 102),Z1817,Z1817⟩,⟨Z2647,(R Z6307 u94 94),Z2647,Z2647⟩,⟨Z3589,(R Z7332 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3832,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,(R Z4954 u76 76),Z1046,Z1046⟩,⟨Z2095,Z5616,Z2095,Z2095⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z6755 u18 18) u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z260,(R Z4109 u76 76),Z260,Z260⟩,⟨Z1288,(R Z5053 u76 76),Z1288,Z1288⟩,⟨Z2316,(R Z5804 u102 102),Z2316,Z2316⟩,⟨(R u127 Z3162 127),Z7014,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z471,(R (R Z4596 u102 102) u106 106),Z471,Z471⟩,⟨Z1517,Z5328,Z1517,Z1517⟩,⟨(R u49 Z2510 49),Z6111,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3395,(R (R Z7218 u18 18) u82 82),Z3395,Z3395⟩⟩,⟨⟨Z706,Z4816,Z706,Z706⟩,⟨(R u104 Z1856 104),Z5472,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2719 49),Z6535,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3647,Z7677,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3879,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1096,(R Z4976 u76 76),Z1096,Z1096⟩,⟨Z2135,Z5666,Z2135,Z2135⟩,⟨Z2961,(R Z6818 u94 94),Z2961,Z2961⟩⟩,⟨⟨(R Z295 u102 102),Z4174,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5098,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2345,(R Z5840 u106 106),Z2345,Z2345⟩,⟨Z3202,(R (R Z7050 u18 18) u82 82),Z3202,Z3202⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4670 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5359,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2536 113),Z6163,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3462,(R (R (R Z7239 u18 18) u82 82) u94 94),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z735 15),Z4863,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1920 u102 102),Z5509,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2773,Z6591,Z2773,Z2773⟩,⟨Z3699,Z7766,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z4024 u106 106),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u88 Z1159 88),(R Z4999 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u44 Z2152 44),(R Z5757 u102 102),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3009,Z6872,Z3009,Z3009⟩⟩,⟨⟨Z353,Z4302,Z353,Z353⟩,⟨(R Z1389 u95 95),Z5149,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2363,Z5960,Z2363,Z2363⟩,⟨(R u63 Z3239 63),Z7131,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4738 u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1770,Z5393,Z1770,Z1770⟩,⟨(R u113 Z2575 113),(R (R Z6203 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3533,(R (R Z7268 u18 18) u82 82),Z3533,Z3533⟩⟩,⟨⟨(R u15 Z760 15),(R Z4886 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1950 u40 40),Z5547,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 Z2808 63),Z6695,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R Z4940 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2076 104),Z5580,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6738,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4087 u76 76) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1238,(R (R Z5036 u76 76) u106 106),Z1238,Z1238⟩,⟨(R u44 Z2249 44),(R Z5790 u102 102),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R (R u124 (R Z3120 u108 108) 124) u128 128),(R Z6935 u94 94),(R (R u124 (R Z3120 u108 108) 124) u128 128),(R (R u124 (R Z3120 u108 108) 124) u128 128)⟩⟩,⟨⟨Z429,(R Z4488 u106 106),Z429,Z429⟩,⟨Z1493,Z5178,Z1493,Z1493⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6064,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3325,(R (R Z7187 u18 18) u82 82),Z3325,Z3325⟩⟩,⟨⟨Z685,(R Z4792 u106 106),Z685,Z685⟩,⟨Z1822,Z5426,Z1822,Z1822⟩,⟨(R Z2668 u60 60),Z6339,(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3604,(R Z7586 u94 94),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3847,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1058,(R Z4960 u76 76),Z1058,Z1058⟩,⟨Z2105,(R Z5622 u102 102),Z2105,Z2105⟩,⟨(R u49 Z2927 49),(R (R Z6761 u18 18) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z267,(R Z4118 u76 76),Z267,Z267⟩,⟨Z1295,(R Z5079 u102 102),Z1295,Z1295⟩,⟨Z2327,(R Z5813 u102 102),Z2327,Z2327⟩,⟨(R u127 Z3166 127),Z7034,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z481,(R Z4610 u102 102),Z481,Z481⟩,⟨(R Z1522 u32 32),(R Z5333 u106 106),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u49 Z2524 49),(R Z6128 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3412,(R (R Z7224 u18 18) u82 82),Z3412,Z3412⟩⟩,⟨⟨Z715,Z4820,Z715,Z715⟩,⟨Z1871,(R Z5477 u102 102),Z1871,Z1871⟩,⟨(R u113 Z2733 113),Z6547,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3663,(R Z7722 u94 94),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z4982 u76 76) u102 102),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u44 Z2140 44),(R Z5676 u102 102),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2984,(R Z6835 u94 94),Z2984,Z2984⟩⟩,⟨⟨(R Z299 u102 102),Z4258,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1341,(R Z5106 u102 102),Z1341,Z1341⟩,⟨Z2350,(R Z5846 u106 106),Z2350,Z2350⟩,⟨Z3211,Z7058,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z524 15),Z4684,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1733,Z5376,Z1733,Z1733⟩,⟨Z2541,(R (R Z6175 u18 18) u82 82),Z2541,Z2541⟩,⟨Z3467,(R (R (R Z7245 u18 18) u82 82) u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z742 79),(R Z4868 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1930,(R Z5514 u106 106),Z1930,Z1930⟩,⟨Z2783,Z6615,Z2783,Z2783⟩,⟨Z3706,Z7806,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z159,Z4038,Z159,Z159⟩,⟨Z1171,(R Z5015 u76 76),Z1171,Z1171⟩,⟨Z2156,Z5762,Z2156,Z2156⟩,⟨(R u63 Z3037 63),Z6886,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4322,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1394,Z5156,Z1394,Z1394⟩,⟨Z2367,Z5995,Z2367,Z2367⟩,⟨(R u127 Z3253 127),Z7146,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4743 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1788,(R Z5399 u106 106),Z1788,Z1788⟩,⟨(R u49 Z2598 49),(R (R Z6219 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3539,(R (R Z7279 u18 18) u82 82),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z767 15),Z4900,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2004 104),(R (R Z5552 u102 102) u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2824 63),(R (R Z6714 u18 18) u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z980 20),(R (R Z4945 u76 76) u106 106),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5589 u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u104 Z2888 104),Z6746,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4096 u76 76) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1262,(R (R Z5041 u76 76) u106 106),Z1262,Z1262⟩,⟨(R u44 Z2257 44),(R Z5795 u102 102),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u63 Z3127 63),Z6993,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4554 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5189,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6072,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3341,(R (R Z7196 u18 18) u82 82),Z3341,Z3341⟩⟩,⟨⟨Z691,Z4800,Z691,Z691⟩,⟨(R u44 Z1832 44),(R Z5436 u106 106),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u124 Z2684 124),Z6455,(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3633,Z7609,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1071,(R Z4966 u76 76),Z1071,Z1071⟩,⟨Z2121,(R Z5634 u106 106),Z2121,Z2121⟩,⟨(R u113 Z2943 113),Z6766,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z272,Z4131,Z272,Z272⟩,⟨Z1304,Z5083,Z1304,Z1304⟩,⟨Z2331,(R Z5819 u106 106),Z2331,Z2331⟩,⟨Z3194,(R (R Z7040 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨Z485,Z4638,Z485,Z485⟩,⟨(R u96 (R u88 Z1649 88) 96),Z5337,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u113 Z2528 113),Z6136,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3434,(R (R Z7228 u18 18) u82 82),Z3434,Z3434⟩⟩,⟨⟨(R Z721 u94 94),Z4825,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1893,(R Z5488 u106 106),Z1893,Z1893⟩,⟨(R u113 Z2744 113),Z6559,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3670,Z7744,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3986,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z4987 u76 76),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2144,(R Z5690 u106 106),Z2144,Z2144⟩,⟨(R Z2989 u60 60),Z6840,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u15 Z309 15),Z4276,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1364,(R Z5118 u102 102),Z1364,Z1364⟩,⟨Z2355,Z5853,Z2355,Z2355⟩,⟨(R (R Z3226 u94 94) u128 128),Z7097,(R (R Z3226 u94 94) u128 128),(R (R Z3226 u94 94) u128 128)⟩⟩,⟨⟨(R u79 Z555 79),Z4700,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1737,Z5381,Z1737,Z1737⟩,⟨(R u49 Z2546 49),(R (R Z6187 u18 18) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3517,(R (R Z7249 u18 18) u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z747 79),(R Z4873 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1934,Z5518,Z1934,Z1934⟩,⟨Z2797,Z6624,Z2797,Z2797⟩,⟨Z3721,Z7839,Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z174,(R Z4052 u76 76),Z174,Z174⟩,⟨(R u88 Z1211 88),(R Z5020 u76 76),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2229,(R Z5769 u106 106),Z2229,Z2229⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6895,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4387 u102 102),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u96 Z1421 96),(R Z5160 u102 102),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2371,Z6008,Z2371,Z2371⟩,⟨(R u127 Z3258 127),Z7162,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4747 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1798,Z5405,Z1798,Z1798⟩,⟨(R u113 Z2623 113),(R (R Z6227 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3553,(R (R Z7288 u18 18) u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4908 u76 76),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u104 Z2010 104),(R Z5558 u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2840 127),(R Z6720 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3767,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4916 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2063 104),(R Z5567 u106 106),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z2850 127),Z6728,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4062 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u96 (R u88 Z1222 88) 96),(R (R Z5025 u76 76) u102 102),(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨(R Z2238 u108 108),Z5775,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3063 127),(R (R (R Z6906 u18 18) u82 82) u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4434 u102 102),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1452,Z5166,Z1452,Z1452⟩,⟨(R (R Z2395 u102 102) u106 106),Z6031,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3272 63),(R (R Z7176 u18 18) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4758,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1813,Z5414,Z1813,Z1813⟩,⟨(R u113 Z2635 113),Z6263,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3577,Z7294,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u24 24),(R Z4951 u76 76),(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨Z2089,(R Z5610 u106 106),Z2089,Z2089⟩,⟨(R u104 Z2897 104),(R (R Z6752 u18 18) u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z247,(R Z4104 u76 76),Z247,Z247⟩,⟨Z1285,(R Z5047 u76 76),Z1285,Z1285⟩,⟨(R (R u44 Z2266 44) u60 60),(R (R Z5801 u102 102) u106 106),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R u127 Z3152 127),Z7000,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4590 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1508,(R Z5320 u106 106),Z1508,Z1508⟩,⟨(R u104 Z2495 104),Z6096,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3392,(R (R Z7215 u18 18) u82 82),Z3392,Z3392⟩⟩,⟨⟨Z697,Z4810,Z697,Z697⟩,⟨(R u104 Z1850 104),(R Z5464 u102 102),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2700,(R Z6503 u94 94),Z2700,Z2700⟩,⟨Z3642,Z7629,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1084,(R Z4973 u76 76),Z1084,Z1084⟩,⟨(R Z2131 u106 106),Z5649,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2955 113),(R Z6807 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z287,(R Z4164 u106 106),Z287,Z287⟩,⟨Z1324,Z5089,Z1324,Z1324⟩,⟨Z2342,Z5828,Z2342,Z2342⟩,⟨Z3199,(R (R Z7045 u18 18) u82 82),Z3199,Z3199⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4660 u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5348,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2533 113),Z6155,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3455,(R (R Z7236 u18 18) u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z730 15),(R Z4859 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1912,Z5496,Z1912,Z1912⟩,⟨Z2767,Z6579,Z2767,Z2767⟩,⟨Z3686,Z7758,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4014 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1154 u24 24),(R (R Z4995 u76 76) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2149 44),(R (R Z5754 u102 102) u106 106),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u124 Z3002 124),Z6857,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u79 Z344 79),Z4294,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1375,(R Z5131 u106 106),Z1375,Z1375⟩,⟨Z2360,Z5870,Z2360,Z2360⟩,⟨(R u63 Z3234 63),(R Z7126 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u44 Z578 44),(R Z4735 u76 76),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R Z1762 u106 106),(R Z5387 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2570 113),(R (R Z6196 u18 18) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3527,(R (R Z7256 u18 18) u82 82),Z3527,Z3527⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4883 u106 106),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1945 u40 40),(R Z5542 u102 102),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2804 u102 102),Z6667,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3793,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z922 20),(R Z4937 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 Z2073 104),Z5573,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R Z2880 u40 40),Z6733,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4084 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z5030 u76 76),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u44 Z2244 44),Z5785,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u124 Z3112 124),(R (R Z6914 u18 18) u82 82),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4466,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1490,(R Z5174 u106 106),Z1490,Z1490⟩,⟨(R (R Z2399 u102 102) u106 106),Z6055,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3320,(R (R Z7184 u18 18) u82 82),Z3320,Z3320⟩⟩,⟨⟨Z669,Z4785,Z669,Z669⟩,⟨Z1818,Z5423,Z1818,Z1818⟩,⟨(R u20 Z2654 20),Z6311,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3591,(R Z7351 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3837,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1048,(R (R Z4957 u76 76) u102 102),Z1048,Z1048⟩,⟨Z2096,(R Z5617 u102 102),Z2096,Z2096⟩,⟨Z2912,(R (R Z6756 u18 18) u82 82),Z2912,Z2912⟩⟩,⟨⟨Z261,(R Z4110 u76 76),Z261,Z261⟩,⟨Z1289,(R Z5055 u76 76),Z1289,Z1289⟩,⟨Z2318,(R Z5807 u102 102),Z2318,Z2318⟩,⟨(R u127 Z3163 127),Z7015,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z472,(R Z4600 u102 102),Z472,Z472⟩,⟨Z1518,Z5330,Z1518,Z1518⟩,⟨(R u49 Z2511 49),Z6112,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3397,(R (R Z7219 u18 18) u82 82),Z3397,Z3397⟩⟩,⟨⟨Z708,(R Z4817 u102 102),Z708,Z708⟩,⟨(R u104 Z1857 104),(R Z5473 u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2727 113),Z6536,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3649,(R Z7691 u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z4978 u76 76),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R u44 Z2137 44),Z5669,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2965,Z6827,Z2965,Z2965⟩⟩,⟨⟨(R Z296 u102 102),Z4178,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1338 u82 82),Z5099,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2347,(R Z5842 u106 106),Z2347,Z2347⟩,⟨Z3203,(R (R Z7051 u18 18) u82 82),Z3203,Z3203⟩⟩,⟨⟨Z512,(R Z4672 u106 106),Z512,Z512⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5373 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),Z6168,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3463,(R (R (R Z7240 u18 18) u82 82) u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z738 15),Z4864,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1922 u102 102),Z5511,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2776,Z6595,Z2776,Z2776⟩,⟨Z3701,Z7768,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z150,Z4028,Z150,Z150⟩,⟨(R u88 Z1161 88),(R (R Z5012 u76 76) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2153,(R Z5758 u102 102),Z2153,Z2153⟩,⟨(R Z3016 u106 106),Z6873,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R Z374 u24 24),Z4310,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1390 u95 95),(R Z5150 u106 106),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2364,(R (R Z5963 u18 18) u82 82),Z2364,Z2364⟩,⟨(R u63 Z3241 63),Z7133,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4739 u76 76),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1783,Z5394,Z1783,Z1783⟩,⟨(R Z2593 u82 82),(R (R Z6204 u18 18) u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3534,(R (R Z7269 u18 18) u82 82),Z3534,Z3534⟩⟩,⟨⟨(R u15 Z762 15),(R Z4888 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1977,Z5548,Z1977,Z1977⟩,⟨(R u63 Z2811 63),Z6700,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R Z4942 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5581,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6742,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4088 u76 76) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1254,(R (R Z5037 u76 76) u106 106),Z1254,Z1254⟩,⟨(R u44 Z2251 44),(R Z5791 u102 102),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R (R u124 (R Z3122 u108 108) 124) u128 128),Z6936,(R (R u124 (R Z3122 u108 108) 124) u128 128),(R (R u124 (R Z3122 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4498,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1494 u94 94) u95 95),Z5179,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6067,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3326,(R (R Z7190 u18 18) u82 82),Z3326,Z3326⟩⟩,⟨⟨Z688,Z4795,Z688,Z688⟩,⟨(R u44 Z1826 44),Z5427,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u124 Z2678 124),Z6411,(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3613,Z7595,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3848,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1059,(R Z4962 u76 76),Z1059,Z1059⟩,⟨Z2107,Z5628,Z2107,Z2107⟩,⟨(R u49 Z2932 49),(R (R Z6762 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z268,(R Z4120 u76 76),Z268,Z268⟩,⟨Z1298,Z5080,Z1298,Z1298⟩,⟨Z2328,(R Z5815 u102 102),Z2328,Z2328⟩,⟨Z3175,Z7036,Z3175,Z3175⟩⟩,⟨⟨Z482,(R Z4618 u102 102),Z482,Z482⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5334,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2525 113),Z6131,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3418,(R (R Z7225 u18 18) u82 82),Z3418,Z3418⟩⟩,⟨⟨(R Z718 u94 94),Z4821,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1873,(R Z5478 u102 102),Z1873,Z1873⟩,⟨(R u113 Z2738 113),Z6548,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3665,Z7733,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3974 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1105 88),(R Z4983 u76 76),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2141,(R Z5679 u102 102),Z2141,Z2141⟩,⟨(R Z2986 u60 60),(R Z6836 u94 94),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u15 Z302 15),Z4262,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1356,(R Z5108 u106 106),Z1356,Z1356⟩,⟨Z2351,(R Z5847 u106 106),Z2351,Z2351⟩,⟨Z3220,Z7065,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z531 15),Z4690,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1734,Z5377,Z1734,Z1734⟩,⟨(R u49 Z2542 49),(R (R Z6176 u18 18) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3508,(R (R (R Z7246 u18 18) u82 82) u94 94),Z3508,Z3508⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4869 u102 102) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1931,Z5515,Z1931,Z1931⟩,⟨Z2788,Z6616,Z2788,Z2788⟩,⟨Z3716,Z7813,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4046,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1174,(R Z5016 u76 76),Z1174,Z1174⟩,⟨Z2189,Z5763,Z2189,Z2189⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6890 u94 94),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4366,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u20 Z1396 20),(R Z5157 u102 102),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2368,Z5999,Z2368,Z2368⟩,⟨(R u127 Z3254 127),Z7150,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4744 u76 76) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1789,(R Z5400 u106 106),Z1789,Z1789⟩,⟨(R u49 Z2610 49),(R (R Z6220 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3540,(R (R Z7280 u18 18) u82 82),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z786 79),(R Z4905 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2006 104),(R Z5554 u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2826 63),Z6715,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z990 20),(R Z4946 u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u104 Z2081 104),(R Z5591 u106 106),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u88 Z2889 88),Z6747,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4097 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1264,(R Z5042 u76 76),Z1264,Z1264⟩,⟨(R u44 Z2260 44),(R (R Z5796 u102 102) u106 106),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u63 Z3128 63),Z6995,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4564 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1499 u95 95),Z5313,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6079,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3359,(R (R Z7198 u18 18) u82 82),Z3359,Z3359⟩⟩,⟨⟨Z693,Z4803,Z693,Z693⟩,⟨(R u44 Z1833 44),Z5439,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2685,Z6463,Z2685,Z2685⟩,⟨Z3635,Z7611,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1072,(R Z4969 u76 76),Z1072,Z1072⟩,⟨Z2122,(R Z5635 u106 106),Z2122,Z2122⟩,⟨(R u113 Z2946 113),Z6767,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z273,Z4134,Z273,Z273⟩,⟨Z1307,Z5084,Z1307,Z1307⟩,⟨Z2338,(R Z5820 u106 106),Z2338,Z2338⟩,⟨Z3195,(R (R Z7041 u18 18) u82 82),Z3195,Z3195⟩⟩,⟨⟨Z491,Z4640,Z491,Z491⟩,⟨(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),Z5339,(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128)⟩,⟨(R u113 Z2529 113),Z6139,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3436,(R (R Z7229 u18 18) u82 82),Z3436,Z3436⟩⟩,⟨⟨(R Z722 u94 94),(R Z4829 u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1894,(R Z5489 u106 106),Z1894,Z1894⟩,⟨(R u113 Z2745 113),Z6563,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3672,Z7746,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3990,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1129,(R Z4988 u76 76),Z1129,Z1129⟩,⟨Z2145,(R Z5692 u106 106),Z2145,Z2145⟩,⟨Z2990,Z6842,Z2990,Z2990⟩⟩,⟨⟨(R u15 Z320 15),(R Z4278 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1366,(R Z5120 u106 106),Z1366,Z1366⟩,⟨Z2356,Z5857,Z2356,Z2356⟩,⟨(R (R Z3227 u94 94) u128 128),Z7098,(R (R Z3227 u94 94) u128 128),(R (R Z3227 u94 94) u128 128)⟩⟩,⟨⟨(R u79 Z556 79),Z4708,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1754,(R Z5382 u102 102),Z1754,Z1754⟩,⟨(R u49 Z2547 49),(R (R Z6188 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3519,(R (R Z7251 u18 18) u82 82),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z748 79),(R Z4875 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1941,Z5520,Z1941,Z1941⟩,⟨(R Z2800 u102 102),Z6628,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3725,Z7842,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4057 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1212 88),(R (R Z5021 u76 76) u102 102),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2230,(R Z5770 u106 106),Z2230,Z2230⟩,⟨(R u127 Z3056 127),Z6899,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4406,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u124 Z1424 124),(R Z5161 u102 102),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2377,Z6015,Z2377,Z2377⟩,⟨(R u127 Z3260 127),Z7169,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4748 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1799,Z5408,Z1799,Z1799⟩,⟨(R u113 Z2624 113),(R (R Z6228 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3561,(R (R Z7289 u18 18) u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z793 79),(R Z4911 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2013 104),(R Z5559 u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2841 127),Z6721,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3769,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4917 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2064 104),(R Z5568 u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2852 127),Z6729,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4066 u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u96 (R u88 Z1223 88) 96),(R (R Z5026 u76 76) u102 102),(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨(R Z2240 u108 108),Z5776,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3099 124),(R (R Z6907 u18 18) u82 82),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4450,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1455,Z5168,Z1455,Z1455⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R Z6035 u18 18) u82 82),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3317,(R (R (R Z7177 u18 18) u82 82) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z658 79),(R Z4759 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1814,Z5416,Z1814,Z1814⟩,⟨(R u113 Z2636 113),Z6271,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3578,(R Z7296 u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z4952 u76 76),Z1023,Z1023⟩,⟨Z2090,Z5613,Z2090,Z2090⟩,⟨(R u88 Z2898 88),(R (R (R Z6753 u18 18) u82 82) u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z249,(R Z4106 u76 76),Z249,Z249⟩,⟨Z1286,(R Z5050 u76 76),Z1286,Z1286⟩,⟨Z2295,(R Z5802 u102 102),Z2295,Z2295⟩,⟨(R u127 Z3153 127),Z7010,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z459,(R (R Z4593 u102 102) u106 106),Z459,Z459⟩,⟨Z1509,Z5323,Z1509,Z1509⟩,⟨(R (R Z2503 u108 108) u128 128),(R (R Z6103 u18 18) u82 82),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3393,(R (R (R Z7216 u18 18) u82 82) u94 94),Z3393,Z3393⟩⟩,⟨⟨Z702,Z4812,Z702,Z702⟩,⟨(R u104 Z1851 104),(R Z5466 u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2706 49),(R Z6519 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3644,Z7646,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3877,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1085,(R Z4974 u76 76),Z1085,Z1085⟩,⟨(R Z2133 u106 106),(R Z5663 u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2956 113),Z6808,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z290,Z4168,Z290,Z290⟩,⟨Z1330,(R Z5093 u102 102),Z1330,Z1330⟩,⟨Z2343,(R Z5838 u106 106),Z2343,Z2343⟩,⟨Z3200,(R (R Z7047 u18 18) u82 82),Z3200,Z3200⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4662 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5354 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),Z6156,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3456,(R (R Z7237 u18 18) u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z732 15),Z4860,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1918 u102 102),Z5503,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2768,Z6587,Z2768,Z2768⟩,⟨Z3688,Z7764,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z139,Z4018,Z139,Z139⟩,⟨(R u88 Z1156 88),(R Z4996 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u44 Z2150 44),(R Z5755 u102 102),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z3004 124),Z6861,(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R u79 Z346 79),Z4298,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1376,Z5134,Z1376,Z1376⟩,⟨Z2361,Z5955,Z2361,Z2361⟩,⟨(R u63 Z3235 63),(R Z7127 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z579,(R Z4736 u76 76),Z579,Z579⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5389 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2572 113),(R (R Z6199 u18 18) u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3528,(R (R Z7262 u18 18) u82 82),Z3528,Z3528⟩⟩,⟨⟨Z758,(R Z4884 u106 106),Z758,Z758⟩,⟨(R Z1947 u40 40),(R Z5544 u106 106),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2805 u102 102),Z6672,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3794,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z964 u84 84),(R Z4938 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2074 104),Z5574,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R Z2881 u24 24),Z6735,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4085 u76 76) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1235,(R Z5032 u76 76),Z1235,Z1235⟩,⟨(R u44 Z2246 44),Z5787,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R u124 (R Z3118 u108 108) 124) u128 128),(R (R Z6915 u18 18) u82 82),(R (R u124 (R Z3118 u108 108) 124) u128 128),(R (R u124 (R Z3118 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4478 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1491,(R Z5175 u106 106),Z1491,Z1491⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6059 u94 94),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3323,(R (R Z7185 u18 18) u82 82),Z3323,Z3323⟩⟩,⟨⟨Z671,Z4789,Z671,Z671⟩,⟨(R u44 Z1820 44),(R Z5424 u106 106),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u20 Z2660 20),Z6315,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3593,Z7445,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3842,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1049,(R Z4958 u76 76),Z1049,Z1049⟩,⟨Z2102,(R (R Z5618 u102 102) u106 106),Z2102,Z2102⟩,⟨(R u49 Z2920 49),(R (R Z6758 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z262,(R Z4111 u76 76),Z262,Z262⟩,⟨Z1291,Z5074,Z1291,Z1291⟩,⟨Z2319,(R Z5810 u102 102),Z2319,Z2319⟩,⟨(R u127 Z3164 127),Z7025,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z475,(R Z4602 u102 102),Z475,Z475⟩,⟨Z1519,(R Z5331 u102 102),Z1519,Z1519⟩,⟨(R u49 Z2515 49),Z6123,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3399,(R (R Z7221 u18 18) u82 82),Z3399,Z3399⟩⟩,⟨⟨Z710,Z4818,Z710,Z710⟩,⟨(R u104 Z1863 104),(R (R Z5474 u102 102) u106 106),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2731 113),Z6539,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3651,(R Z7694 u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z4979 u76 76),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R u44 Z2138 44),Z5671,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2971,(R Z6829 u94 94),Z2971,Z2971⟩⟩,⟨⟨(R Z297 u102 102),Z4186,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5102,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2348,(R Z5843 u106 106),Z2348,Z2348⟩,⟨Z3208,(R (R Z7052 u18 18) u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z518 15),Z4676,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1712,Z5374,Z1712,Z1712⟩,⟨(R u113 Z2538 113),(R (R Z6171 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3464,(R (R (R Z7242 u18 18) u82 82) u94 94),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z739 15),Z4865,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1923,(R Z5512 u102 102),Z1923,Z1923⟩,⟨Z2778,Z6607,Z2778,Z2778⟩,⟨Z3703,Z7774,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4030,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u88 Z1162 88),(R Z5013 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2154,(R Z5760 u102 102),Z2154,Z2154⟩,⟨Z3018,(R (R Z6884 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R Z375 u40 40),Z4314,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1392 u95 95),Z5153,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2365,(R (R Z5964 u18 18) u82 82),Z2365,Z2365⟩,⟨(R u63 Z3244 63),Z7135,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z586,(R Z4741 u76 76),Z586,Z586⟩,⟨Z1786,(R Z5397 u106 106),Z1786,Z1786⟩,⟨Z2594,(R (R Z6211 u18 18) u82 82),Z2594,Z2594⟩,⟨Z3536,(R (R Z7270 u18 18) u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z763 15),Z4894,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2001 u40 40),Z5550,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2814 63),Z6703,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3814,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z978 20),(R (R Z4943 u76 76) u102 102),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5583,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6744,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4092 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1259,(R (R Z5038 u76 76) u106 106),Z1259,Z1259⟩,⟨(R u44 Z2253 44),(R Z5792 u102 102),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R u124 (R Z3123 u108 108) 124) u128 128),Z6961,(R (R u124 (R Z3123 u108 108) 124) u128 128),(R (R u124 (R Z3123 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u65 Z437 65),Z4502,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5183,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6069,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3327,(R (R (R Z7191 u18 18) u82 82) u94 94),Z3327,Z3327⟩⟩,⟨⟨Z689,Z4796,Z689,Z689⟩,⟨(R u44 Z1827 44),Z5428,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2679,Z6419,Z2679,Z2679⟩,⟨Z3620,Z7602,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3849,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1063,(R Z4963 u76 76),Z1063,Z1063⟩,⟨Z2108,(R Z5632 u106 106),Z2108,Z2108⟩,⟨Z2935,(R (R Z6763 u18 18) u82 82),Z2935,Z2935⟩⟩,⟨⟨Z270,Z4126,Z270,Z270⟩,⟨Z1300,(R Z5081 u106 106),Z1300,Z1300⟩,⟨Z2329,(R Z5817 u106 106),Z2329,Z2329⟩,⟨Z3177,(R (R Z7037 u18 18) u82 82),Z3177,Z3177⟩⟩,⟨⟨Z483,(R Z4624 u106 106),Z483,Z483⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5335,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2526 113),Z6132,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3420,(R (R Z7226 u18 18) u82 82),Z3420,Z3420⟩⟩,⟨⟨Z719,Z4822,Z719,Z719⟩,⟨Z1885,(R Z5481 u106 106),Z1885,Z1885⟩,⟨(R u113 Z2739 113),Z6555,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3666,Z7739,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3976 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1106 88),(R (R Z4984 u76 76) u106 106),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2142,Z5683,Z2142,Z2142⟩,⟨(R Z2987 u60 60),(R Z6837 u94 94),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u15 Z305 15),Z4266,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1362,Z5111,Z1362,Z1362⟩,⟨Z2352,(R Z5849 u106 106),Z2352,Z2352⟩,⟨(R Z3224 u128 128),Z7066,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u79 Z550 79),Z4692,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1735,Z5378,Z1735,Z1735⟩,⟨(R u49 Z2543 49),(R (R Z6184 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3510,(R (R (R Z7247 u18 18) u82 82) u94 94),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z744 79),(R Z4870 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1932,Z5516,Z1932,Z1932⟩,⟨Z2790,Z6619,Z2790,Z2790⟩,⟨Z3718,Z7815,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4049 u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1181 u95 95),(R Z5017 u76 76),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u44 Z2191 44),Z5764,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6891,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4370,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u20 Z1402 20),(R (R Z5158 u102 102) u106 106),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2369,Z6000,Z2369,Z2369⟩,⟨(R u127 Z3255 127),Z7159,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4745 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1791,(R Z5402 u106 106),Z1791,Z1791⟩,⟨(R u113 Z2621 113),(R (R Z6223 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3542,(R (R Z7282 u18 18) u82 82),Z3542,Z3542⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z4906 u76 76),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u104 Z2007 104),(R Z5555 u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2834 127),Z6718,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u20 (R Z991 u18 18) 20) u24 24),(R Z4947 u76 76),(R (R u20 (R Z991 u18 18) 20) u24 24),(R (R u20 (R Z991 u18 18) 20) u24 24)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5592,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u104 Z2891 104),(R (R Z6748 u18 18) u82 82),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4098 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1268,(R Z5043 u76 76),Z1268,Z1268⟩,⟨(R (R u44 Z2263 44) u60 60),(R (R Z5797 u102 102) u106 106),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u63 Z3137 63),Z6997,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4568,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1505,Z5317,Z1505,Z1505⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6080,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3372,(R (R Z7199 u18 18) u82 82),Z3372,Z3372⟩⟩,⟨⟨Z694,(R Z4804 u102 102),Z694,Z694⟩,⟨Z1834,(R Z5445 u102 102),Z1834,Z1834⟩,⟨(R u124 Z2687 124),Z6471,(R u124 Z2687 124),(R u124 Z2687 124)⟩,⟨Z3637,Z7619,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1074,(R (R Z4970 u76 76) u102 102),Z1074,Z1074⟩,⟨Z2125,(R Z5637 u106 106),Z2125,Z2125⟩,⟨(R u113 Z2947 113),(R Z6768 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z275,Z4138,Z275,Z275⟩,⟨(R Z1310 u18 18),Z5085,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2339,(R Z5822 u106 106),Z2339,Z2339⟩,⟨Z3196,(R (R (R Z7042 u18 18) u82 82) u94 94),Z3196,Z3196⟩⟩,⟨⟨Z502,Z4648,Z502,Z502⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5342,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2530 113),Z6140,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3437,(R (R Z7230 u18 18) u82 82),Z3437,Z3437⟩⟩,⟨⟨(R Z723 u94 94),(R Z4831 u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1896,(R Z5490 u106 106),Z1896,Z1896⟩,⟨Z2750,Z6564,Z2750,Z2750⟩,⟨Z3680,Z7747,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3994,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1150 u24 24),(R Z4990 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2146,Z5694,Z2146,Z2146⟩,⟨(R Z2991 u60 60),Z6846,(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R u79 Z328 79),Z4282,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1369,Z5123,Z1369,Z1369⟩,⟨Z2357,Z5859,Z2357,Z2357⟩,⟨(R (R Z3229 u94 94) u128 128),Z7099,(R (R Z3229 u94 94) u128 128),(R (R Z3229 u94 94) u128 128)⟩⟩,⟨⟨(R u79 Z557 79),Z4718,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5383 u102 102) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2549 49),(R (R (R Z6191 u18 18) u82 82) u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3521,(R (R Z7253 u18 18) u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z750 79),(R Z4876 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1942,Z5522,Z1942,Z1942⟩,⟨Z2801,Z6659,Z2801,Z2801⟩,Z3726⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4058 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R (R Z5022 u76 76) u102 102) u106 106),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2235,(R Z5771 u106 106),Z2235,Z2235⟩,⟨(R u127 Z3057 127),(R (R Z6901 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u104 Z392 104),Z4410,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u124 (R u96 Z1427 96) 124),(R Z5162 u102 102),(R u124 (R u96 Z1427 96) 124),(R u124 (R u96 Z1427 96) 124)⟩,⟨Z2378,Z6016,Z2378,Z2378⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),Z7172,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4750 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1808,Z5409,Z1808,Z1808⟩,⟨(R u113 Z2632 113),(R (R Z6231 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3563,(R (R Z7290 u18 18) u82 82),Z3563,Z3563⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z4912 u76 76) u102 102),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2029,Z5562,Z2029,Z2029⟩,⟨(R u127 Z2846 127),Z6723,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3773,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4918 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2065 104),(R Z5569 u106 106),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2855,(R (R Z6731 u18 18) u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z195 1),(R Z4070 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1224 88),(R (R Z5028 u76 76) u102 102),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2241,Z5779,Z2241,Z2241⟩,⟨(R u124 Z3101 124),(R (R Z6909 u18 18) u82 82),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4454,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1470,(R Z5172 u106 106),Z1470,Z1470⟩,⟨(R Z2397 u106 106),(R (R Z6036 u18 18) u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3318,(R (R Z7178 u18 18) u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z659 79),(R Z4761 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1815,Z5421,Z1815,Z1815⟩,⟨Z2645,Z6279,Z2645,Z2645⟩,⟨Z3579,(R Z7321 u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3831,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1025,(R Z4953 u76 76),Z1025,Z1025⟩,⟨Z2093,Z5614,Z2093,Z2093⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z6754 u18 18) u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z251,(R Z4108 u76 76),Z251,Z251⟩,⟨Z1287,(R Z5051 u76 76),Z1287,Z1287⟩,⟨Z2300,(R Z5803 u102 102),Z2300,Z2300⟩,⟨(R u127 Z3154 127),Z7012,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z465,(R (R Z4594 u102 102) u106 106),Z465,Z465⟩,⟨Z1510,Z5327,Z1510,Z1510⟩,⟨(R u49 Z2509 49),(R (R Z6104 u18 18) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3394,(R (R Z7217 u18 18) u82 82),Z3394,Z3394⟩⟩,⟨⟨Z704,Z4813,Z704,Z704⟩,⟨Z1854,Z5470,Z1854,Z1854⟩,⟨(R u49 Z2707 49),(R Z6527 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3645,Z7651,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1086,(R Z4975 u76 76),Z1086,Z1086⟩,⟨(R Z2134 u106 106),(R Z5665 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2958 113),Z6816,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z294,Z4173,Z294,Z294⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5095 u106 106),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2344,(R Z5839 u106 106),Z2344,Z2344⟩,⟨Z3201,(R (R Z7049 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨(R Z510 u106 106),(R Z4664 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5356 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),Z6159,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3458,(R (R (R Z7238 u18 18) u82 82) u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z734 15),(R Z4861 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1919 u102 102),Z5505,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2769,Z6588,Z2769,Z2769⟩,⟨Z3697,Z7765,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z141,(R Z4022 u106 106),Z141,Z141⟩,⟨(R u88 Z1158 88),(R Z4998 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u44 Z2151 44),(R Z5756 u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3006 124),Z6862,(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨Z349,Z4300,Z349,Z349⟩,⟨Z1377,(R Z5148 u102 102),Z1377,Z1377⟩,⟨Z2362,Z5959,Z2362,Z2362⟩,⟨(R u63 Z3238 63),Z7129,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4737 u76 76),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1765,(R Z5390 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2573 113),(R (R Z6200 u18 18) u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3531,(R (R Z7264 u18 18) u82 82),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z759 15),(R Z4885 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1948 u40 40),Z5546,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2806,Z6691,Z2806,Z2806⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z965 u84 84),(R Z4939 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2075 104),Z5577,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6737 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4086 u76 76) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1236,(R Z5033 u76 76),Z1236,Z1236⟩,⟨(R u44 Z2247 44),(R (R Z5789 u102 102) u106 106),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R u124 Z3119 124) u128 128),(R (R Z6916 u18 18) u82 82),(R (R u124 Z3119 124) u128 128),(R (R u124 Z3119 124) u128 128)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4486 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1492,(R Z5177 u106 106),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6063,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3324,(R (R Z7186 u18 18) u82 82),Z3324,Z3324⟩⟩,⟨⟨Z679,(R Z4790 u102 102),Z679,Z679⟩,⟨Z1821,Z5425,Z1821,Z1821⟩,⟨(R u20 Z2666 20),Z6319,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3595,Z7451,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3843,Z35,Z35⟩,⟨Z1051,(R (R Z4959 u76 76) u106 106),Z1051,Z1051⟩,⟨Z2104,(R Z5619 u102 102),Z2104,Z2104⟩,⟨(R u49 Z2921 49),(R (R Z6760 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z263,(R Z4112 u76 76),Z263,Z263⟩,⟨Z1294,Z5078,Z1294,Z1294⟩,⟨Z2326,(R Z5811 u102 102),Z2326,Z2326⟩,⟨(R u127 Z3165 127),Z7032,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z478,(R Z4606 u102 102),Z478,Z478⟩,⟨Z1520,Z5332,Z1520,Z1520⟩,⟨(R u49 Z2518 49),(R Z6127 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3410,(R (R Z7223 u18 18) u82 82),Z3410,Z3410⟩⟩,⟨⟨Z712,(R Z4819 u106 106),Z712,Z712⟩,⟨(R Z1868 u108 108),(R Z5475 u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2732 113),Z6540,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3661,(R Z7696 u94 94),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1099 u18 18) u24 24),(R Z4981 u76 76),(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨(R u44 Z2139 44),(R Z5672 u102 102),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2972,(R Z6833 u94 94),Z2972,Z2972⟩⟩,⟨⟨(R Z298 u102 102),Z4254,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5105,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2349,(R Z5844 u106 106),Z2349,Z2349⟩,⟨Z3209,(R Z7057 u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z519 15),Z4680,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1723,(R Z5375 u106 106),Z1723,Z1723⟩,⟨(R u113 Z2540 113),(R (R Z6172 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3465,(R (R (R Z7244 u18 18) u82 82) u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z741 15),Z4867,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1929,Z5513,Z1929,Z1929⟩,⟨Z2781,Z6608,Z2781,Z2781⟩,⟨Z3704,Z7794,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4034,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u88 Z1165 88),(R (R Z5014 u76 76) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2155,(R Z5761 u106 106),Z2155,Z2155⟩,⟨(R u63 Z3036 63),Z6885,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4318,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1393 u95 95),Z5154,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2366,Z5991,Z2366,Z2366⟩,⟨(R u63 Z3247 63),Z7136,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4742 u76 76) u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1787,(R Z5398 u106 106),Z1787,Z1787⟩,⟨(R u49 Z2597 49),(R (R Z6212 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3538,(R (R Z7271 u18 18) u82 82),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z765 15),Z4897,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2002 u40 40),(R Z5551 u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2815 63),Z6713,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z979 20),(R Z4944 u76 76),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5585,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z2886,Z6745,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4094 u76 76) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1260,(R (R Z5039 u76 76) u106 106),Z1260,Z1260⟩,⟨(R u44 Z2255 44),(R Z5793 u102 102),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3124,Z6992,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z440 65),Z4510,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5187,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6071,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3335,(R (R Z7192 u18 18) u82 82),Z3335,Z3335⟩⟩,⟨⟨Z690,Z4799,Z690,Z690⟩,⟨Z1828,Z5430,Z1828,Z1828⟩,⟨(R u124 Z2681 124),Z6443,(R u124 Z2681 124),(R u124 Z2681 124)⟩,⟨Z3632,Z7606,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1070,(R Z4965 u76 76),Z1070,Z1070⟩,⟨Z2109,(R Z5633 u106 106),Z2109,Z2109⟩,⟨(R u113 Z2940 113),Z6764,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z271,Z4130,Z271,Z271⟩,⟨Z1301,Z5082,Z1301,Z1301⟩,⟨Z2330,(R Z5818 u106 106),Z2330,Z2330⟩,⟨Z3192,(R (R Z7038 u18 18) u82 82),Z3192,Z3192⟩⟩,⟨⟨Z484,Z4628,Z484,Z484⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5336,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2527 113),Z6135,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3432,(R (R (R Z7227 u18 18) u82 82) u94 94),Z3432,Z3432⟩⟩,⟨⟨(R Z720 u94 94),Z4823,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1892,Z5485,Z1892,Z1892⟩,⟨(R u113 Z2743 113),Z6556,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3668,Z7742,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3978,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1118 88),(R Z4985 u76 76),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2143,(R Z5689 u106 106),Z2143,Z2143⟩,⟨(R Z2988 u60 60),(R Z6838 u94 94),(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨(R u15 Z308 15),Z4274,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1363,Z5112,Z1363,Z1363⟩,⟨Z2354,(R Z5851 u106 106),Z2354,Z2354⟩,⟨(R (R Z3225 u94 94) u128 128),(R Z7071 u94 94),(R (R Z3225 u94 94) u128 128),(R (R Z3225 u94 94) u128 128)⟩⟩,⟨⟨(R u79 Z551 79),Z4698,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1736,Z5379,Z1736,Z1736⟩,⟨(R u49 Z2544 49),(R (R Z6185 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3515,(R (R Z7248 u18 18) u82 82),Z3515,Z3515⟩⟩,⟨⟨(R u79 Z746 79),(R Z4872 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1933,Z5517,Z1933,Z1933⟩,⟨Z2794,Z6623,Z2794,Z2794⟩,⟨Z3719,Z7817,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z163,(R Z4050 u76 76),Z163,Z163⟩,⟨(R u96 (R u88 Z1210 88) 96),(R Z5018 u76 76),(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨Z2215,(R Z5768 u106 106),Z2215,Z2215⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6893,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4374,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u20 Z1408 20),(R Z5159 u102 102),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2370,Z6007,Z2370,Z2370⟩,⟨(R u127 Z3257 127),Z7161,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4746 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1796,Z5404,Z1796,Z1796⟩,⟨(R u113 Z2622 113),(R (R Z6224 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3543,(R (R Z7287 u18 18) u82 82),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z788 79),(R Z4907 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2009 104),(R Z5556 u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2837 127),Z6719,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u24 24),(R Z4948 u76 76),(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨Z2083,Z5594,Z2083,Z2083⟩,⟨(R u88 Z2892 88),(R (R Z6749 u18 18) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4100 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1282,(R Z5044 u76 76),Z1282,Z1282⟩,⟨(R u44 Z2264 44),(R (R Z5798 u102 102) u106 106),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R u63 Z3140 63),Z6998,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4574,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1506,(R Z5318 u102 102),Z1506,Z1506⟩,⟨Z2454,Z6088,Z2454,Z2454⟩,⟨Z3378,(R (R Z7200 u18 18) u82 82),Z3378,Z3378⟩⟩,⟨⟨Z695,(R Z4806 u106 106),Z695,Z695⟩,⟨(R u44 Z1838 44),(R Z5447 u106 106),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u124 Z2690 124),Z6479,(R u124 Z2690 124),(R u124 Z2690 124)⟩,⟨Z3639,Z7620,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1075,(R Z4971 u76 76),Z1075,Z1075⟩,⟨Z2128,Z5639,Z2128,Z2128⟩,⟨(R u113 Z2952 113),Z6776,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z281,Z4142,Z281,Z281⟩,⟨Z1317,Z5087,Z1317,Z1317⟩,⟨Z2340,Z5823,Z2340,Z2340⟩,⟨Z3197,(R (R Z7043 u18 18) u82 82),Z3197,Z3197⟩⟩,⟨⟨(R Z506 u76 76),(R Z4652 u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5343 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),Z6147,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3451,(R (R Z7232 u18 18) u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z726 15),(R Z4840 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1897,(R Z5491 u106 106),Z1897,Z1897⟩,⟨Z2753,Z6568,Z2753,Z2753⟩,⟨Z3682,Z7755,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3998,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1151 u24 24),(R Z4992 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u44 Z2147 44),Z5704,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u124 Z2992 124),Z6847,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4286 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1370,Z5128,Z1370,Z1370⟩,⟨Z2358,Z5863,Z2358,Z2358⟩,⟨(R u63 Z3232 63),Z7116,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4726,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5384 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2568 113),(R (R (R Z6192 u18 18) u82 82) u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3524,(R (R Z7254 u18 18) u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z751 79),Z4877,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1943,(R Z5523 u102 102),Z1943,Z1943⟩,⟨(R Z2802 u102 102),Z6660,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3729⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4059 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z5023 u76 76) u102 102),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R Z2236 u108 108),(R Z5773 u106 106),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3061 127),(R (R Z6902 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4418,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u124 (R u96 Z1433 96) 124),(R Z5164 u102 102),(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨Z2384,Z6019,Z2384,Z2384⟩,⟨(R u63 Z3266 63),(R (R Z7173 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4752,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1811,Z5411,Z1811,Z1811⟩,⟨(R u113 Z2633 113),(R (R Z6232 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3572,(R (R Z7291 u18 18) u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4914 u76 76) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2061 104),Z5563,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z2847 127),Z6725,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31791 ok31791)
