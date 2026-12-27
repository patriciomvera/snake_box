import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s33686 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 8560117989505461846028) (lf 57349)) (node (lf 10478164982626875768844) (lf 981902379597906006) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1630403) (lf 113254932774956) (lf 1630403) (lf 1630403)) (node (lf 7449976939) (lf 108864470286406) (lf 7449976939) (lf 7449976939))) (node (node (lf 22541666164741) (lf 3318163) (lf 1044916485195890708) (lf 22541666164741)) (node (lf 125356406513826) (lf 83567179005976) (lf 125356406513826) (lf 125356406513826)) (node (lf 13893165199) (lf 622656) (lf 13893165199) (lf 13893165199)) (node (lf 1974509) (lf 891810589130145842) (lf 1974509) (lf 1974509))) (node (node (lf 13892706443) (lf 878287699444989976) (lf 129753378881644) (lf 13892706443)) (node (lf 32439284441139) (lf 10469310492) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510733439179) (lf 1117015860944044108) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 111063492919370) (lf 16980599003) (lf 16980599003))) (node (node (lf 3691192343) (lf 927840490224205876) (lf 101162855104568) (lf 3691192343)) (node (lf 31339772715033) (lf 1116992771199516712) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925349) (lf 765688908842614796) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 882795696045457416) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204359) (lf 3178821) (lf 8560199054298754662412) (lf 1204359)) (node (lf 270363) (lf 1117024662070427760) (lf 270363) (lf 270363)) (node (lf 12027736550504854511682) (lf 98967723868206) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68727060930667) (lf 127554355527775) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1006739467) (lf 3260777) (lf 945849391242690602) (lf 1006739467)) (node (lf 8486322024707295297670) (lf 1134990677302935576) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12470404365078690807826) (lf 1008926169741606976) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 68727329300533) (lf 1004418177973239864) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10805715085) (lf 1116982327987077144) (lf 7231952432688632627242) (lf 10805715085)) (node (lf 8929061901273753084066) (lf 1116978477548437532) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53332555816989) (lf 9150593986731289870426) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599005) (lf 1044950569250971730) (lf 16980599005) (lf 16980599005))) (node (node (lf 48929945346057) (lf 963872585778118714) (lf 1044942872669519940) (lf 48929945346057)) (node (lf 136901614280857) (lf 16643981352) (lf 136901614280857) (lf 136901614280857)) (node (lf 7315726437) (lf 990868890211549196) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 8707664918298619166728) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3293515) (lf 882795696850763796) (lf 9463472261)) (node (lf 1237135) (lf 79169937801232) (lf 1237135) (lf 1237135)) (node (lf 99739700883462732043010058) (lf 1116991671687970868) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 138554573168868) (lf 891803992060379174) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 1155085) (lf 3309941) (lf 882806693040783416) (lf 1155085)) (node (lf 129205167022219) (lf 981868287690801176) (lf 129205167022219) (lf 129205167022219)) (node (lf 14765555860) (lf 119860592590926) (lf 14765555860) (lf 14765555860)) (node (lf 16577880247) (lf 945863680263340100) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013723795) (lf 98960543219752) (lf 7453367409167124955186) (lf 12013723795)) (node (lf 99517816152213) (lf 8265105201110486532124) (lf 99517816152213) (lf 99517816152213)) (node (lf 16980386013) (lf 105014367420424) (lf 16980386013) (lf 16980386013)) (node (lf 2105535) (lf 14966227032) (lf 2105535) (lf 2105535))) (node (node (lf 101715094446217) (lf 138549404860480) (lf 1062977062656868440) (lf 101715094446217)) (node (lf 138001260109995) (lf 1135030259721961512) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047274567) (lf 828743701672427540) (lf 7047274567) (lf 7047274567)) (node (lf 3391773) (lf 6789068428839538032652) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764917767) (lf 3408215) (lf 7748434233061047418900) (lf 4764917767)) (node (lf 10805813401) (lf 138548129792016) (lf 10805813401) (lf 10805813401)) (node (lf 59928551710733) (lf 1135007169977516086) (lf 59928551710733) (lf 59928551710733)) (node (lf 70926084186217) (lf 882798991828877354) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 85771571798154) (lf 3539327) (lf 1062958374717325382) (lf 85771571798154)) (node (lf 11142328850567594852366) (lf 1080947480969445400) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 66526426882073) (lf 136355548954736) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955258445145505848) (lf 1004413780866187334) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10268876947) (lf 10939367468) (lf 97864320221234) (lf 10268876947)) (node (lf 135802102669463) (lf 819750793317302312) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332555800609) (lf 122604674023432) (lf 53332555800609) (lf 53332555800609)) (node (lf 8658034801) (lf 6567671468958578475016) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550643867) (lf 117660831105100) (lf 12550643867) (lf 12550643867)) (node (lf 516155) (lf 1008908577555300396) (lf 516155) (lf 516155)) (node (lf 62129454243881) (lf 1044957719029415956) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195179) (lf 1044925282899525644) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548869) (lf 3359035) (lf 7453367388276404027404) (lf 548869)) (node (lf 121506572230797) (lf 1117010366271782998) (lf 121506572230797) (lf 121506572230797)) (node (lf 1459221259950268482) (lf 136347495530540) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 7181262891) (lf 111061681037386) (lf 7181262891) (lf 7181262891))) (node (node (lf 9740061028098481635332) (lf 3473761) (lf 828753601907589158) (lf 9740061028098481635332)) (node (lf 1368103) (lf 1008889885857480728) (lf 1368103) (lf 1368103)) (node (lf 16174932113) (lf 15033172032) (lf 16174932113) (lf 16174932113)) (node (lf 1990771) (lf 990889780932476978) (lf 1990771) (lf 1990771))) (node (node (lf 7600842263877932630150) (lf 837759151089598488) (lf 8707664934791293583398) (lf 7600842263877932630150)) (node (lf 32439284424723) (lf 1134992876326158364) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510733373595) (lf 1135043453861691468) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250171) (lf 1004423676739420234) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268893331) (lf 837769597188259894) (lf 1044936276405190712) (lf 10268893331)) (node (lf 35737953542169) (lf 524328) (lf 35737953542169) (lf 35737953542169)) (node (lf 1925351) (lf 882810539720867852) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 990882087102545928) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335435) (lf 3293509) (lf 990868890010189836) (lf 1335435)) (node (lf 221199) (lf 5756068777307456864272) (lf 221199) (lf 221199)) (node (lf 98531217821735768159698950) (lf 123156980039726) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68726792233005) (lf 129757338697836) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 2885902347) (lf 3260781) (lf 1062942981554536490) (lf 2885902347)) (node (lf 57728185999369) (lf 98966247473176) (lf 57728185999369) (lf 57728185999369)) (node (lf 16309215443) (lf 1117015860944044096) (lf 16309215443) (lf 16309215443)) (node (lf 13724936101522781798452) (lf 1004423675531460664) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1204243) (lf 878301993364799516) (lf 828755797709619242) (lf 1204243)) (node (lf 1482805) (lf 117658213859356) (lf 1482805) (lf 1482805)) (node (lf 68725987057741) (lf 9298276037806919712880) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980484317) (lf 122609640308818) (lf 16980484317) (lf 16980484317))) (node (node (lf 48930482233353) (lf 1080966176089964602) (lf 8707908145663846449220) (lf 48930482233353)) (node (lf 136351858458776) (lf 123151745384488) (lf 136351858458776) (lf 136351858458776)) (node (lf 7315693637) (lf 1062926485121916940) (lf 7315693637) (lf 7315693637)) (node (lf 3408145) (lf 8560117987306438590472) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000375941) (lf 3359055) (lf 1044925283436396564) (lf 10000375941)) (node (lf 1826959) (lf 98965710602256) (lf 1826959) (lf 1826959)) (node (lf 129207314800843) (lf 119858847760436) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 1004418176765280294) (lf 7449731119) (lf 7449731119))) (node (node (lf 42333143965709) (lf 3539321) (lf 101166076330040) (lf 42333143965709)) (node (lf 1053944578863022218) (lf 1134990677303099416) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 48934106488855) (lf 119861129461846) (lf 48934106488855) (lf 48934106488855)) (node (lf 9150697582724241866934) (lf 990899676537126980) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161436819) (lf 10939367464) (lf 8560172053591711318066) (lf 14161436819)) (node (lf 12148056213) (lf 9298167905236374257692) (lf 12148056213) (lf 12148056213)) (node (lf 1135030266232520860) (lf 747672311309844488) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056383) (lf 1062972122370768988) (lf 2056383) (lf 2056383))) (node (node (lf 828750302635278484) (lf 13826023502) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12550840477) (lf 95661806960684) (lf 12550840477) (lf 12550840477)) (node (lf 6912794663) (lf 891794096455729172) (lf 6912794663) (lf 6912794663)) (node (lf 3359007) (lf 8707529812508821061644) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134560903) (lf 3211609) (lf 7231952420594004721684) (lf 10134560903)) (node (lf 15100813465) (lf 8855419019271705673744) (lf 15100813465) (lf 15100813465)) (node (lf 59929625468941) (lf 136351656640566) (lf 59929625468941) (lf 59929625468941)) (node (lf 1657395039200723048) (lf 105014769680426) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1140973579) (lf 89619861667856) (lf 1062960573740580938) (lf 1140973579)) (node (lf 16040452267) (lf 8043708241229526974488) (lf 16040452267) (lf 16040452267)) (node (lf 12691900407449987498008) (lf 981897974504865868) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1153058410315186360) (lf 108858027212870) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 86321931657349) (lf 123156241842220) (lf 882806687940509752) (lf 86321931657349)) (node (lf 9076653869361651925158) (lf 819754091852234792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12987084341976450695200) (lf 1044957718224109576) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969217) (lf 630578720528236552) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698373275) (lf 131952334995532) (lf 14698373275) (lf 14698373275)) (node (lf 1564855) (lf 123151745286188) (lf 1564855) (lf 1564855)) (node (lf 13282196226605860044900) (lf 105014501867558) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391789) (lf 6789149493632830849036) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 8560172032700990390284) (lf 286739)) (node (lf 10805813389) (lf 1008926176385433690) (lf 10805813389) (lf 10805813389)) (node (lf 11953940561512599404548) (lf 1008923970718318636) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906726059) (lf 122609640702034) (lf 15906726059) (lf 15906726059))) (node (node (lf 84122371432581) (lf 3162467) (lf 990883188493221926) (lf 84122371432581)) (node (lf 88859811084653856798556166) (lf 819738698689380376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16107815056) (lf 117653516156992) (lf 16107815056) (lf 16107815056)) (node (lf 16577880275) (lf 122607492825138) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224996691971784712) (lf 13087473688) (lf 882796792335859750) (lf 1224996691971784712)) (node (lf 92487031319405306755432466) (lf 1116978477548273692) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9224371956933029675210) (lf 9150593980134220103758) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084845) (lf 1062972121162809418) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12282159251) (lf 927841589735833654) (lf 7748542345840383574084) (lf 12282159251)) (node (lf 66524279119897) (lf 136347495432232) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990891) (lf 1004411577950584844) (lf 1990891) (lf 1990891)) (node (lf 3408135) (lf 6789149491433807593480) (lf 3408135) (lf 3408135)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 8707854071681992327180) (lf 7158066364012550996100)) (node (lf 1319063) (lf 8043465042451602014224) (lf 1319063) (lf 1319063)) (node (lf 1035941177349128326) (lf 819754092523339828) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 110016824868412175078228012) (lf 860280998456541222) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 11476770955) (lf 3408241) (lf 891810593760657458) (lf 11476770955)) (node (lf 32438613270539) (lf 819738699360550936) (lf 32438613270539) (lf 32438613270539)) (node (lf 14832787653) (lf 13825065036) (lf 14832787653) (lf 14832787653)) (node (lf 8121147479) (lf 101162855161912) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570207763) (lf 963877533110681628) (lf 7305739413381651562546) (lf 5570207763)) (node (lf 64325255864341) (lf 136349911810076) (lf 64325255864341) (lf 64325255864341)) (node (lf 12839492374438441861196) (lf 122607895044152) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1007735) (lf 127556167467096) (lf 1007735) (lf 1007735))) (node (node (lf 84628054252196339615170568) (lf 1335360) (lf 8707809069770579001418) (lf 84628054252196339615170568)) (node (lf 11585104751532957843482) (lf 1008919572671741992) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15638241445) (lf 122604942688268) (lf 15638241445) (lf 15638241445)) (node (lf 3522833) (lf 882780299661443080) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221666949) (lf 3539279) (lf 747678909788897300) (lf 13221666949)) (node (lf 4362346525) (lf 79169937997840) (lf 4362346525) (lf 4362346525)) (node (lf 1053955576127045770) (lf 8265105214304626065460) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194319) (lf 1044940128051331110) (lf 16175194319) (lf 16175194319))) (node (node (lf 81000833945388945089052676) (lf 3391869) (lf 101166076559416) (lf 81000833945388945089052676)) (node (lf 164933992292394) (lf 119856968712216) (lf 164933992292394) (lf 164933992292394)) (node (lf 135804116066455) (lf 138552827412566) (lf 135804116066455) (lf 135804116066455)) (node (lf 70926621122649) (lf 1044957722250641476) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 29139004497941) (lf 131952334995496) (lf 891810590539431986) (lf 29139004497941)) (node (lf 31339772796951) (lf 360488) (lf 31339772796951) (lf 31339772796951)) (node (lf 778327) (lf 1004410478170505224) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 127556167565416) (lf 1958111) (lf 1958111))) (node (node (lf 1269787) (lf 15033720928) (lf 1269787) (lf 1269787)) (node (lf 12483723420) (lf 98960341893164) (lf 12483723420) (lf 12483723420)) (node (lf 15638257831) (lf 945837291984273428) (lf 15638257831) (lf 15638257831)) (node (lf 3522847) (lf 801730903021076492) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355835527) (lf 3391835) (lf 828743703081713684) (lf 13355835527)) (node (lf 352291) (lf 702645109854011416) (lf 352291) (lf 352291)) (node (lf 61028197556295) (lf 9150593966940080570422) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194345) (lf 1062972119015325738) (lf 16175194345) (lf 16175194345))) (node (node (lf 3154239495) (lf 10939924496) (lf 127554355527768) (lf 3154239495)) (node (lf 8781505959233624260750) (lf 8265105198911463276568) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133398278219) (lf 1008923970718318668) (lf 51133398278219) (lf 51133398278219)) (node (lf 140754200363192) (lf 1044943972181205062) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 10268876933) (lf 136352529055788) (lf 891813887195267128) (lf 10268876933)) (node (lf 1515577) (lf 1008905279020367912) (lf 1515577) (lf 1515577)) (node (lf 1153045214564941984) (lf 666609717040283660) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050849) (lf 6789068426640514777096) (lf 17249050849) (lf 17249050849))) (node (node (lf 18143888187405) (lf 963883583041880142) (lf 18143888187405) (lf 18143888187405)) (node (lf 11806492703664705568800) (lf 622636) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136905372803301) (lf 122606956347434) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408175) (lf 8707664920497642422284) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 8707754992490189996044) (lf 1204357)) (node (lf 121506572181645) (lf 1080987066810892384) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687948871) (lf 1117015860944044076) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846250155) (lf 120959098191964) (lf 16846250155) (lf 16846250155))) (node (node (lf 83572078723204) (lf 3309923) (lf 801734203166572586) (lf 83572078723204)) (node (lf 819750800901554310) (lf 963853888912719896) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50033618214931) (lf 136347495530560) (lf 50033618214931) (lf 50033618214931)) (node (lf 16309182643) (lf 891813887665029176) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187983) (lf 981891931351760920) (lf 91267250454566) (lf 1187983)) (node (lf 102816485367955) (lf 100066027552796) (lf 102816485367955) (lf 102816485367955)) (node (lf 9224371956382669815962) (lf 9298140915524447191126) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227619420) (lf 115455096979538) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14429905047) (lf 1008913531129298998) (lf 8707773037675025088580) (lf 14429905047)) (node (lf 66524279021593) (lf 14362001448) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990819) (lf 1004418175020449804) (lf 1990819) (lf 1990819)) (node (lf 3260681) (lf 7231925392399170682888) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 747687708029403156) (lf 4630585349)) (node (lf 1269911) (lf 85771570872336) (lf 1269911) (lf 1269911)) (node (lf 50033081294923) (lf 12080119860) (lf 50033081294923) (lf 50033081294923)) (node (lf 1135039063399416036) (lf 1004403883113906214) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476885643) (lf 3539313) (lf 990889785562988594) (lf 11476885643)) (node (lf 90068884532267569981440010) (lf 9150404799263056248856) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14765670596) (lf 16107044940) (lf 14765670596) (lf 14765670596)) (node (lf 16712130791) (lf 1004411581708681284) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 1116999920441557020) (lf 8560118010396182773810) (lf 10134659219)) (node (lf 101716973740197) (lf 1116978477548535836) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709890977949) (lf 630578720997998600) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105595) (lf 129749620613208) (lf 2105595) (lf 2105595))) (node (node (lf 101715094462613) (lf 119857706909760) (lf 8707854105766852788298) (lf 101715094462613)) (node (lf 12550758555) (lf 1008926169741606952) (lf 12550758555) (lf 12550758555)) (node (lf 1062977070777794724) (lf 860278798225293332) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3326229) (lf 1062924286098604040) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1006706695) (lf 3277139) (lf 6789203541226405904404) (lf 1006706695)) (node (lf 6509830169) (lf 117657408552976) (lf 6509830169) (lf 6509830169)) (node (lf 59928551710789) (lf 12214337590) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040714415) (lf 91267250511910) (lf 16040714415) (lf 16040714415))) (node (node (lf 86321394720901) (lf 3359103) (lf 107763146096708) (lf 86321394720901)) (node (lf 25841409253391) (lf 138548666662936) (lf 25841409253391) (lf 25841409253391)) (node (lf 1108007568553853078) (lf 138553095848026) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926621024345) (lf 107764958265412) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10182836931262867980292) (lf 102265520603180) (lf 8560235103986494619698) (lf 10182836931262867980292)) (node (lf 101717107957911) (lf 131948911886376) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827031) (lf 1004413776705437704) (lf 1827031) (lf 1827031)) (node (lf 8658067577) (lf 129757338304620) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107127827) (lf 16644595832) (lf 6107127827) (lf 6107127827)) (node (lf 138550948823196) (lf 12214255660) (lf 138550948823196) (lf 138550948823196)) (node (lf 16577781927) (lf 122605479329812) (lf 16577781927) (lf 16577781927)) (node (lf 3309863) (lf 909817294078165004) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7305658333200028598407) (lf 3178845) (lf 882786898610257940) (lf 7305658333200028598407)) (node (lf 1400995) (lf 9297861658262689251352) (lf 1400995) (lf 1400995)) (node (lf 13893198023) (lf 136351925076026) (lf 13893198023) (lf 13893198023)) (node (lf 16175177961) (lf 882803388063408178) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731956871) (lf 1008913528579162128) (lf 1062970469345230940) (lf 9731956871)) (node (lf 16107552912) (lf 8855446045267516456984) (lf 16107552912) (lf 16107552912)) (node (lf 67626072694811) (lf 1080983764853276748) (lf 67626072694811) (lf 67626072694811)) (node (lf 8255332443) (lf 108859436556358) (lf 8255332443) (lf 8255332443))) (node (node (lf 12147990677) (lf 1008913530592428078) (lf 8707773031077955321912) (lf 12147990677)) (node (lf 66524279136309) (lf 12214255656) (lf 66524279136309) (lf 66524279136309)) (node (lf 942187) (lf 122606553497612) (lf 942187) (lf 942187)) (node (lf 1157563659344281824) (lf 747687707224096776) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 85837127537679366701088780) (lf 1080977171206242382) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 581699) (lf 15033172012) (lf 581699) (lf 581699)) (node (lf 136355080093924) (lf 122607895871544) (lf 136355080093924) (lf 136355080093924)) (node (lf 3309875) (lf 7453313345080875483148) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 90117) (lf 3473719) (lf 8707691942095406694412) (lf 90117)) (node (lf 86322065875085) (lf 1008923975214694486) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663171) (lf 117653516156972) (lf 1663171) (lf 1663171)) (node (lf 7315742795) (lf 108862657781830) (lf 7315742795) (lf 7315742795))) (node (node (lf 22541666230281) (lf 3375457) (lf 1062930883705405460) (lf 22541666230281)) (node (lf 125355399856260) (lf 10200875032) (lf 125355399856260) (lf 125355399856260)) (node (lf 8781650092016033906830) (lf 13825065024) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952553) (lf 1004411580500721714) (lf 17248952553) (lf 17248952553))) (node (node (lf 11745222791) (lf 89620398571544) (lf 6789167522324991524902) (lf 11745222791)) (node (lf 30240126951443) (lf 85767007567900) (lf 30240126951443) (lf 30240126951443)) (node (lf 138003542139091) (lf 1135030259721961548) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980598971) (lf 111057050468426) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838675991) (lf 963877534721294388) (lf 8560280143281303289912) (lf 5838675991)) (node (lf 66524279136297) (lf 12482723880) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990885) (lf 1004396184787566604) (lf 1990885) (lf 1990885)) (node (lf 3252619) (lf 891802895300214792) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335431) (lf 3195205) (lf 8707773006888699510796) (lf 1335431)) (node (lf 270359) (lf 1135039058432458864) (lf 270359) (lf 270359)) (node (lf 12027664488512300269574) (lf 9150404811357684154414) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68727060930637) (lf 127558315442280) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2885787659) (lf 3309929) (lf 93469494935594) (lf 2885787659)) (node (lf 31338833174537) (lf 783709902341521432) (lf 31338833174537) (lf 31338833174537)) (node (lf 12470512451469747699730) (lf 1080983764853276736) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724936103172250681444) (lf 105015709204536) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1187981) (lf 1116999920173121560) (lf 828755795830571050) (lf 1187981)) (node (lf 8929043885775664726162) (lf 1134992876326354972) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 68725718605901) (lf 9298167939321234718810) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304224653533) (lf 1044957723190165586) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 31337759285257) (lf 963877535123947578) (lf 1062957271447437380) (lf 31337759285257)) (node (lf 101717040857240) (lf 16912449576) (lf 101717040857240) (lf 101717040857240)) (node (lf 7852597349) (lf 1004423672578670604) (lf 7852597349) (lf 7852597349)) (node (lf 3260685) (lf 801715508247674888) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10000343173) (lf 3375437) (lf 891802896105521172) (lf 10000343173)) (node (lf 1564823) (lf 79169132527632) (lf 1564823) (lf 1564823)) (node (lf 99740291179273090748661770) (lf 12080218164) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 1004411579695415334) (lf 1957999) (lf 1957999))) (node (node (lf 15944059559947) (lf 3252619) (lf 891813892295540792) (lf 15944059559947)) (node (lf 837765199679471754) (lf 1008889885857677336) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1761367) (lf 123159127523406) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 1004418178778546244) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 10939269160) (lf 7748515314347014651954) (lf 14161207443)) (node (lf 12416622757) (lf 9298122869240100470812) (lf 12416622757) (lf 12416622757)) (node (lf 15101304989) (lf 90169081061384) (lf 15101304989) (lf 15101304989)) (node (lf 2056439) (lf 1044956066809110620) (lf 2056439) (lf 2056439))) (node (node (lf 101715631349897) (lf 622627) (lf 129750157590616) (lf 101715631349897)) (node (lf 138001260109979) (lf 1117024657037197352) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047274535) (lf 1004403881905946644) (lf 7047274535) (lf 7047274535)) (node (lf 3473693) (lf 7231790286609372577804) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 801722103438393364) (lf 4765048839)) (node (lf 10805813393) (lf 1008885487811264528) (lf 10805813393) (lf 10805813393)) (node (lf 59929625468997) (lf 12214435894) (lf 59929625468997) (lf 59929625468997)) (node (lf 13577380161132323242088) (lf 1004410480452206634) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 85771370446980) (lf 734170311808974864) (lf 108862657953862) (lf 85771370446980)) (node (lf 11142328850567594819598) (lf 1116976278525280280) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 66526963769369) (lf 138554572243056) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905775456441) (lf 945864779774967878) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 99516339626131) (lf 113260637044780) (lf 8560280139982768406578) (lf 99516339626131)) (node (lf 100617327796375) (lf 837765192095219752) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450695256) (lf 990866691188293640) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8658034785) (lf 6789032397843495747592) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698127515) (lf 123151745384483) (lf 14698127515) (lf 14698127515)) (node (lf 516151) (lf 524332) (lf 516151) (lf 516151)) (node (lf 66527500754985) (lf 1062930883168428052) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244331) (lf 1062939681409040396) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 90119) (lf 3391803) (lf 7748515293456293724172) (lf 90119)) (node (lf 14832345243) (lf 1117010368419266646) (lf 14832345243) (lf 14832345243)) (node (lf 1459208065340948484) (lf 138546787221548) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16040960235) (lf 122609103831114) (lf 16040960235) (lf 16040960235))) (node (node (lf 9740061028098951421958) (lf 3490145) (lf 882796797436133414) (lf 9740061028098951421958)) (node (lf 30239724216359) (lf 1080947480969150488) (lf 30239724216359) (lf 30239724216359)) (node (lf 16175079569) (lf 16107044928) (lf 16175079569) (lf 16175079569)) (node (lf 7852679251) (lf 1004423675128807474) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187857) (lf 89620398735384) (lf 7231952430489609371686) (lf 1187857)) (node (lf 63225610002451) (lf 10469343260) (lf 63225610002451) (lf 63225610002451)) (node (lf 138003542139035) (lf 8043744299713359953998) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846119099) (lf 1044946171204460618) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268893319) (lf 878304194132918326) (lf 1062950674914705464) (lf 10268893319)) (node (lf 66524816023605) (lf 5100797992) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990887) (lf 882782499154460684) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 1044925282631090184) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 3342661) (lf 1044912086343942156) (lf 1597579)) (node (lf 188431) (lf 684626311150501904) (lf 188431) (lf 188431)) (node (lf 118211393151111) (lf 136351119769646) (lf 118211393151111) (lf 118211393151111)) (node (lf 110016824881924623630630988) (lf 12819136628) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5033517067) (lf 3309933) (lf 93469495164970) (lf 5033517067)) (node (lf 1333122668064743462) (lf 810731500911099928) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 14430134419) (lf 1135030259721961536) (lf 14430134419) (lf 14430134419)) (node (lf 13724936103172250566708) (lf 1044957721445335096) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1543675923) (lf 89620667170844) (lf 8707746001783609655338) (lf 1543675923)) (node (lf 31339638579221) (lf 119857237147676) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332555702301) (lf 122605479125012) (lf 53332555702301) (lf 53332555702301)) (node (lf 1153060609606910172) (lf 120959097602136) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 48932092911641) (lf 1116994973108994106) (lf 1044942873474957380) (lf 48932092911641)) (node (lf 1531963) (lf 131948912148520) (lf 1531963) (lf 1531963)) (node (lf 7852564549) (lf 1062972117002059788) (lf 7852564549) (lf 7852564549)) (node (lf 3440913) (lf 8707691939896383438856) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11074117765) (lf 3408207) (lf 1062939681945911316) (lf 11074117765)) (node (lf 8191210140627507527822) (lf 9150404794865009737744) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410416439435) (lf 123157382692916) (lf 120410416439435) (lf 120410416439435)) (node (lf 110620845065368920025317422) (lf 122606687289382) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 42334217707533) (lf 3187075) (lf 990893084097871928) (lf 42334217707533)) (node (lf 8633913991695749628042) (lf 10201169944) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 103367511432038939215151126) (lf 123159664394326) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 1004423676336767044) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 117660831105064) (lf 8707746006181656166450) (lf 7748434236364146507923)) (node (lf 828761849185206420) (lf 98959536521256) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1826911) (lf 1004393985495842824) (lf 1826911) (lf 1826911)) (node (lf 2023663) (lf 122610311397468) (lf 2023663) (lf 2023663))) (node (node (lf 828746454143238280) (lf 14362001443) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16980074677) (lf 11677319212) (lf 16980074677) (lf 16980074677)) (node (lf 16040927463) (lf 1004411578487455764) (lf 16040927463) (lf 16040927463)) (node (lf 3408159) (lf 666609718449569804) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208302727) (lf 3227993) (lf 828743701202665492) (lf 11208302727)) (node (lf 15100813457) (lf 6641530511643681980440) (lf 15100813457) (lf 15100813457)) (node (lf 12249052438445024641036) (lf 1008906378532192310) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1657395039200706664) (lf 122606955724842) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 3154255887) (lf 89619861700624) (lf 111061681209418) (lf 3154255887)) (node (lf 11745419407) (lf 8265069170114444247064) (lf 11745419407) (lf 11745419407)) (node (lf 1549304248486510616) (lf 1008919572671742028) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 140754200477880) (lf 122608834773062) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 99516339658901) (lf 123158389325868) (lf 8117450199120411656248) (lf 99516339658901)) (node (lf 9076653869361651925142) (lf 98960341893160) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084341976450662432) (lf 1062924286098661384) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8657838145) (lf 8559919828922833928200) (lf 8657838145) (lf 8657838145))) (node (node (lf 8043618171440365453450) (lf 136347495530531) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564847) (lf 131948912050220) (lf 1564847) (lf 1564847)) (node (lf 13282160193960349040680) (lf 122606687911974) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3457325) (lf 8560036924712169029644) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 8707745985290935238668) (lf 77978150488493595035746308)) (node (lf 121506840682637) (lf 1080983768276009050) (lf 121506840682637) (lf 121506840682637)) (node (lf 15369543813) (lf 1117010363385823276) (lf 15369543813) (lf 15369543813)) (node (lf 16040943819) (lf 12819136600) (lf 16040943819) (lf 16040943819))) (node (node (lf 684626317392527492) (lf 3195235) (lf 1044926384021766182) (lf 684626317392527492)) (node (lf 88859811120682653817520134) (lf 83567179038744) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16107962512) (lf 119852807848000) (lf 16107962512) (lf 16107962512)) (node (lf 16577880243) (lf 882810542673657912) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224996691971768328) (lf 927848735823216664) (lf 8707745999584586399782) (lf 1224996691971768328)) (node (lf 102816619602099) (lf 810733699129049116) (lf 102816619602099) (lf 102816619602099)) (node (lf 8191345281055680184474) (lf 8265123247394833252438) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889558125) (lf 111058459811914) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14429642899) (lf 963877534855512118) (lf 909834882774548548) (lf 14429642899)) (node (lf 35737953443865) (lf 138546787123240) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925315) (lf 909804096918732812) (lf 1925315) (lf 1925315)) (node (lf 3178761) (lf 747672310840082440) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3260743) (lf 8707908114877520871436) (lf 1089541)) (node (lf 1319055) (lf 8264825971336519286800) (lf 1319055) (lf 1319055)) (node (lf 1035945575395639430) (lf 100067638165556) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104396091627) (lf 860285396503117862) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624254603) (lf 3457393) (lf 909824992270172210) (lf 13624254603)) (node (lf 58827831877675) (lf 100065759117336) (lf 58827831877675) (lf 58827831877675)) (node (lf 14832787605) (lf 14362001484) (lf 14832787605) (lf 14832787605)) (node (lf 8121147447) (lf 122607895478328) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570224147) (lf 981891931620196380) (lf 7453313365971596410930) (lf 5570224147)) (node (lf 1387139475112869908) (lf 138548935098396) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 12839366271999406604316) (lf 122608700391487) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1007727) (lf 127550328922200) (lf 1007727) (lf 1007727))) (node (node (lf 84628054252200188107210760) (lf 548928) (lf 990902974870650954) (lf 84628054252200188107210760)) (node (lf 12550824107) (lf 1008923970718318632) (lf 12550824107) (lf 12550824107)) (node (lf 15906676933) (lf 105014367518740) (lf 15906676933) (lf 15906676933)) (node (lf 3178773) (lf 8707745983091911983112) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221798021) (lf 3162451) (lf 6789167512429386874900) (lf 13221798021)) (node (lf 6509830173) (lf 1008885487811166224) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173196812426) (lf 8265123228703135580212) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194287) (lf 1044957720237375526) (lf 16175194287) (lf 16175194287))) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 891820489365307460) (lf 81000834017446539126980612)) (node (lf 1351139264859291660) (lf 123155503644696) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1108007568553951430) (lf 123159932829786) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528306077785) (lf 1062957277017636932) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10182728842672787832836) (lf 138549404860456) (lf 8117477217419641045042) (lf 10182728842672787832836)) (node (lf 93696104730989123407855638) (lf 5100634152) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778319) (lf 891787499385962504) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 127551134302303) (lf 1958079) (lf 1958079))) (node (node (lf 3959660571) (lf 15033983072) (lf 3959660571) (lf 3959660571)) (node (lf 16912957620) (lf 12080021548) (lf 16912957620) (lf 16912957620)) (node (lf 16040911047) (lf 1004418175557320724) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 828752500785348620) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3473755) (lf 7453367392674450538516) (lf 11208417415)) (node (lf 417827) (lf 8043483061248158040088) (lf 417827) (lf 417827)) (node (lf 43435743043599) (lf 12482773050) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194345) (lf 93466273767466) (lf 16175194345) (lf 16175194345))) (node (node (lf 5301723143) (lf 927831143100301328) (lf 129753378816088) (lf 5301723143)) (node (lf 16174669969) (lf 9150548914451132366872) (lf 16174669969) (lf 16174669969)) (node (lf 67626206978123) (lf 1117010363385823308) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056315) (lf 1044957722384859206) (lf 2056315) (lf 2056315))) (node (node (lf 12147957909) (lf 138549404860460) (lf 8707755016679445807160) (lf 12147957909)) (node (lf 35737953558581) (lf 1135006070465789992) (lf 35737953558581) (lf 35737953558581)) (node (lf 843877) (lf 1004384090159480844) (lf 843877) (lf 843877)) (node (lf 17249018097) (lf 666607517547266056) (lf 17249018097) (lf 17249018097))) (node (node (lf 51129505521677) (lf 981897979403911246) (lf 51129505521677) (lf 51129505521677)) (node (lf 1441222253865320480) (lf 13825065004) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1117024664621465828) (lf 105015307173938) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3457327) (lf 801717707270930444) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 7748542315054057996300) (lf 1335429)) (node (lf 14832345237) (lf 1080987068958376032) (lf 14832345237) (lf 14832345237)) (node (lf 47834057990151) (lf 1135030259721961516) (lf 47834057990151) (lf 47834057990151)) (node (lf 15772246187) (lf 120957285687388) (lf 15772246187) (lf 15772246187))) (node (node (lf 83572548509830) (lf 3342691) (lf 828755800930844714) (lf 83572548509830)) (node (lf 1035927981531652258) (lf 1008889885857513496) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 63227757748243) (lf 138546787221568) (lf 63227757748243) (lf 63227757748243)) (node (lf 68727597867123) (lf 1004411580903374904) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 88520417976457) (lf 1008895936929988632) (lf 1062940779310055462) (lf 88520417976457)) (node (lf 102816619585683) (lf 10469507100) (lf 102816619585683) (lf 102816619585683)) (node (lf 1810525) (lf 8855446079352376918102) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227553884) (lf 122609640079442) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 7896026202252887867526) (lf 1116999922186387510) (lf 909834884653596740) (lf 7896026202252887867526)) (node (lf 101717107974297) (lf 14630469672) (lf 101717107974297) (lf 101717107974297)) (node (lf 1597603) (lf 105012756414476) (lf 1597603) (lf 1597603)) (node (lf 3293449) (lf 7748434226463977652232) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 765702106538917908) (lf 1409392645)) (node (lf 1269903) (lf 9150287701274697891856) (lf 1269903) (lf 1269903)) (node (lf 58829979623499) (lf 98961147297844) (lf 58829979623499) (lf 58829979623499)) (node (lf 131957302051044) (lf 882810541465698342) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13624369291) (lf 3178869) (lf 1044932981091532850) (lf 13624369291)) (node (lf 102816082649227) (lf 837753097870065688) (lf 102816082649227) (lf 102816082649227)) (node (lf 14765670548) (lf 16643981388) (lf 14765670548) (lf 14765670548)) (node (lf 16712130775) (lf 909834889686761540) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094675) (lf 1135014318951071772) (lf 8707691962986127622194) (lf 10403094675)) (node (lf 101716973740181) (lf 1134992876326453276) (lf 101716973740181) (lf 101716973740181)) (node (lf 16980353243) (lf 1004379691844468744) (lf 16980353243) (lf 16980353243)) (node (lf 2105591) (lf 129757338239064) (lf 2105591) (lf 2105591))) (node (node (lf 101715094462601) (lf 123156241842240) (lf 8707908148962381332554) (lf 101715094462601)) (node (lf 16845856939) (lf 1080983764853276712) (lf 16845856939) (lf 16845856939)) (node (lf 1892455) (lf 1004393986301149204) (lf 1892455) (lf 1892455)) (node (lf 3424537) (lf 74774576037896) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617319431) (lf 3293523) (lf 7231925398996240449556) (lf 2617319431)) (node (lf 4362346513) (lf 119856431841296) (lf 4362346513) (lf 4362346513)) (node (lf 42336231399437) (lf 100060658925622) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855513644349823500462) (lf 122606687518758) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 702640716170477700) (lf 3383707) (lf 1044942876696182852) (lf 702640716170477700)) (node (lf 61026049810471) (lf 963853888912982040) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798001593970114710) (lf 131956428636256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66527500640313) (lf 107759924928580) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10182836931263069331460) (lf 10939269164) (lf 945853786067976242) (lf 10182836931263069331460)) (node (lf 135802102669491) (lf 136347495268392) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827023) (lf 945830694914506760) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 5460866824533992112136) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107389979) (lf 113254932774947) (lf 6107389979) (lf 6107389979)) (node (lf 16912908444) (lf 963870381587218476) (lf 16912908444) (lf 16912908444)) (node (lf 15503777959) (lf 990873288258060308) (lf 15503777959) (lf 15503777959)) (node (lf 3326247) (lf 945846091097194508) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122313) (lf 3244381) (lf 8707773011286746021908) (lf 1122313)) (node (lf 1466531) (lf 83565836828696) (lf 1466531) (lf 1466531)) (node (lf 16040714443) (lf 1008908577555447866) (lf 16040714443) (lf 16040714443)) (node (lf 16175177961) (lf 882810542271004722) (lf 16175177961) (lf 16175177961))) (node (node (lf 11745239183) (lf 1080953530431176720) (lf 120957285859420) (lf 11745239183)) (node (lf 16107552912) (lf 9150593950447406153752) (lf 16107552912) (lf 16107552912)) (node (lf 104575551798932480008470554) (lf 1117012562409111628) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8255135803) (lf 122608835002438) (lf 8255135803) (lf 8255135803))) (node (node (lf 12147925125) (lf 98966985769012) (lf 990893079266000952) (lf 12147925125)) (node (lf 35737953558569) (lf 100060658843688) (lf 35737953558569) (lf 35737953558569)) (node (lf 942115) (lf 860278797688422412) (lf 942115) (lf 942115)) (node (lf 3162371) (lf 765702105733611528) (lf 3162371) (lf 3162371))) (node (node (lf 10478164982626875818004) (lf 1117005968225271886) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 614467) (lf 16107044908) (lf 614467) (lf 614467)) (node (lf 136355549880550) (lf 107764958658628) (lf 136355549880550) (lf 136355549880550)) (node (lf 3326259) (lf 7748461250260765179916) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 155653) (lf 3506487) (lf 828739305035202572) (lf 155653)) (node (lf 10537361557) (lf 1008923977362178134) (lf 10537361557) (lf 10537361557)) (node (lf 1728707) (lf 119852807847980) (lf 1728707) (lf 1728707)) (node (lf 7315742763) (lf 122608835395654) (lf 7315742763) (lf 7315742763))) (node (node (lf 9739988966106397196292) (lf 3408225) (lf 765703207124287526) (lf 9739988966106397196292)) (node (lf 1026919682161262724) (lf 83567984312344) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 16175079631) (lf 14362001472) (lf 16175079631) (lf 16175079631)) (node (lf 1974505) (lf 105015306551346) (lf 1974505) (lf 1974505))) (node (node (lf 13892706439) (lf 107212584615960) (lf 7231925408891845099558) (lf 13892706439)) (node (lf 32439150206995) (lf 981870486713860124) (lf 32439150206995) (lf 32439150206995)) (node (lf 121510733439131) (lf 1117024657037197388) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315707) (lf 122609103208522) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838659591) (lf 1008905283517022260) (lf 8707854095871248138296) (lf 5838659591)) (node (lf 66524279136281) (lf 1008908577555300392) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876163) (lf 828739303625916428) (lf 1876163) (lf 1876163)) (node (lf 3260675) (lf 909817293809729544) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597575) (lf 3227973) (lf 909804098328018956) (lf 1597575)) (node (lf 270351) (lf 1135043453861691459) (lf 270351) (lf 270351)) (node (lf 12027736546106338197510) (lf 1116988373153087534) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930605) (lf 129755191214188) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5033271307) (lf 3178861) (lf 990885387516477482) (lf 5033271307)) (node (lf 57728185999399) (lf 6715425574329711493144) (lf 57728185999399) (lf 57728185999399)) (node (lf 12470512453668770955282) (lf 1135026961187029056) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936103172250681396) (lf 122607895248952) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1187977) (lf 1135014318682636312) (lf 8560118005998136262698) (lf 1187977)) (node (lf 8929061900174174208146) (lf 10469605404) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51133398229021) (lf 9298276025712291807322) (lf 51133398229021) (lf 51133398229021)) (node (lf 17249050861) (lf 1062964968028889170) (lf 17249050861) (lf 17249050861))) (node (node (lf 48929945329673) (lf 1008908582051905594) (lf 8560280149878373056580) (lf 48929945329673)) (node (lf 136351858475188) (lf 117653516156968) (lf 136351858475188) (lf 136351858475188)) (node (lf 7047258181) (lf 1044912086343999500) (lf 7047258181) (lf 7047258181)) (node (lf 3326221) (lf 7231952413996934955016) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074084997) (lf 3391821) (lf 945846091634065428) (lf 11074084997)) (node (lf 1826967) (lf 9664036880) (lf 1826967) (lf 1826967)) (node (lf 99740291233316286277107722) (lf 113261777895476) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584211023) (lf 1004413778718703654) (lf 7584211023) (lf 7584211023))) (node (node (lf 42332338626565) (lf 3424633) (lf 909828290805055544) (lf 42332338626565)) (node (lf 1053944579064422562) (lf 1080947480969347096) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 48934106587207) (lf 136353267253326) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781943) (lf 107758515585092) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 1335336) (lf 882803389405626418) (lf 12013756563)) (node (lf 12416622741) (lf 8265123215508996046876) (lf 12416622741) (lf 12416622741)) (node (lf 139103322218653) (lf 122606553464840) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056431) (lf 1044957723861254236) (lf 2056431) (lf 2056431))) (node (node (lf 6789122479188201341064) (lf 1335372) (lf 1062977063193772136) (lf 6789122479188201341064)) (node (lf 138001260044443) (lf 1135039055815114792) (lf 138001260044443) (lf 138001260044443)) (node (lf 7449927719) (lf 882786897200971796) (lf 7449927719) (lf 7449927719)) (node (lf 3490077) (lf 7453151215494289850380) (lf 3490077) (lf 3490077)))) (node (node (node (lf 79187223900077411688054791) (lf 3490135) (lf 8117369114535909539860) (lf 79187223900077411688054791)) (node (lf 15100813469) (lf 1116971880478769168) (lf 15100813469) (lf 15100813469)) (node (lf 51132458639373) (lf 119858981978166) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657386792662171752) (lf 945849386612178986) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 85771571798148) (lf 878285499884830736) (lf 111061680980042) (lf 85771571798148)) (node (lf 11745452199) (lf 1134990677303197720) (lf 11745452199) (lf 11745452199)) (node (lf 1549304248956297302) (lf 138555109113976) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 141303956185273) (lf 1004418178912763974) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537312403) (lf 117658683621420) (lf 990889782341763122) (lf 10537312403)) (node (lf 135801968418983) (lf 11677319208) (lf 135801968418983) (lf 135801968418983)) (node (lf 12986944728738600517664) (lf 1004423672310235144) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8658034753) (lf 7231754255613330292744) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550627475) (lf 123156241842252) (lf 12550627475) (lf 12550627475)) (node (lf 516143) (lf 5100797996) (lf 516143) (lf 516143)) (node (lf 66527500738601) (lf 1062972117538930708) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309867) (lf 90169349668876) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155655) (lf 3440955) (lf 882782498684698636) (lf 155655)) (node (lf 88521223348365) (lf 1135024766928781398) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953940561512599404548) (lf 1008919572671741996) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16846266603) (lf 115461540053074) (lf 16846266603) (lf 16846266603))) (node (node (lf 9740061028098951421956) (lf 3514795) (lf 909818395200405542) (lf 9740061028098951421956)) (node (lf 56628003266567) (lf 1116976278524985368) (lf 56628003266567) (lf 56628003266567)) (node (lf 16107962574) (lf 16643981376) (lf 16107962574) (lf 16107962574)) (node (lf 7852679219) (lf 1044957721042681906) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224988445433233416) (lf 107212584779800) (lf 828753596807315494) (lf 1224988445433233416)) (node (lf 63225878437907) (lf 85767007600668) (lf 63225878437907) (lf 63225878437907)) (node (lf 120410684874907) (lf 8265105228598277226574) (lf 120410684874907) (lf 120410684874907)) (node (lf 9298289549712696230074) (lf 1044957722653294666) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282175639) (lf 107214598045750) (lf 7453376426261984362564) (lf 12282175639)) (node (lf 31339638497305) (lf 123151745286184) (lf 31339638497305) (lf 31339638497305)) (node (lf 1892547) (lf 1004410478438940684) (lf 1892547) (lf 1892547)) (node (lf 3326211) (lf 1062939681140604936) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335443) (lf 3162439) (lf 1062926485121859596) (lf 1335443)) (node (lf 86441664369572614215221262) (lf 684626312492679184) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1035945575865442498) (lf 963865983540887598) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 110016824881924623630630956) (lf 11006804063) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9597722763) (lf 3211631) (lf 828760198977355826) (lf 9597722763)) (node (lf 1400875) (lf 8855247886883911794712) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 1117024657037197376) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 1062950674377465912) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 13087506460) (lf 1044928579018358826) (lf 1812111379)) (node (lf 64325255864371) (lf 123155772080156) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725987057693) (lf 14966620223) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056891) (lf 120952655151192) (lf 1056891) (lf 1056891))) (node (node (lf 48932092846089) (lf 1116999922454822970) (lf 1062957271984472132) (lf 48932092846089)) (node (lf 67623924949035) (lf 136347495530536) (lf 67623924949035) (lf 67623924949035)) (node (lf 15906709733) (lf 105012756643852) (lf 15906709733) (lf 15906709733)) (node (lf 3457297) (lf 828737106011947016) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221601413) (lf 3457359) (lf 90169886539796) (lf 13221601413)) (node (lf 2214830105) (lf 102264245534736) (lf 2214830105) (lf 2214830105)) (node (lf 1053962173398212802) (lf 136351522422836) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194347) (lf 990883183862710310) (lf 16175194347) (lf 16175194347))) (node (node (lf 42334217805837) (lf 3219847) (lf 1044936279626416184) (lf 42334217805837)) (node (lf 59926403964941) (lf 113259898847256) (lf 59926403964941) (lf 59926403964941)) (node (lf 103367511432038939215052822) (lf 131955757547606) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440393833) (lf 1044942878508122180) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1220629) (lf 119857706909736) (lf 882803391284674610) (lf 1220629)) (node (lf 1499191) (lf 100059182366760) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 882810539452432392) (lf 794719) (lf 794719)) (node (lf 2023647) (lf 1062977062656868447) (lf 2023647) (lf 2023647))) (node (node (lf 828750302635278472) (lf 14362894422) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16980074653) (lf 1008901980485435436) (lf 16980074653) (lf 16980074653)) (node (lf 16577798375) (lf 909808494965243924) (lf 16577798375) (lf 16577798375)) (node (lf 3473695) (lf 747687707492532236) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355786375) (lf 3277145) (lf 8560117993903508357140) (lf 13355786375)) (node (lf 1008894837687255184) (lf 702645109048705048) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 12249124496039062568972) (lf 1116992771199696950) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507192107241) (lf 1004423674591936554) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5301739535) (lf 878301992559493136) (lf 1062964971787092050) (lf 5301739535)) (node (lf 16040452263) (lf 9150512885654113337368) (lf 16040452263) (lf 16040452263)) (node (lf 1549304248956297240) (lf 1135020364117164108) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 136905708339384) (lf 990900776048754758) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10537345173) (lf 131952334995500) (lf 8560172056890246201400) (lf 10537345173)) (node (lf 9076653869361651826838) (lf 12080021544) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17248821469) (lf 74774576095240) (lf 17248821469) (lf 17248821469)) (node (lf 17249050873) (lf 8707493781512778776584) (lf 17249050873) (lf 17249050873))) (node (node (lf 1286173) (lf 138546787221539) (lf 1286173) (lf 1286173)) (node (lf 1441187619047669792) (lf 136347495432236) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 13282196222757368004648) (lf 105014770303018) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522861) (lf 6789167508031340363788) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 882782500563746828) (lf 1106053)) (node (lf 14832378013) (lf 1117012567442522202) (lf 14832378013) (lf 14832378013)) (node (lf 125357547602052) (lf 1008926169741606956) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943787) (lf 11006632024) (lf 16040943787) (lf 16040943787))) (node (node (lf 684626317392527492) (lf 3228003) (lf 1062940782531280934) (lf 684626317392527492)) (node (lf 100617059360903) (lf 10200907800) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728595) (lf 123151745384512) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 882806688410271800) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956877) (lf 963859940656201752) (lf 1044926379995103270) (lf 9731956877)) (node (lf 100617462112403) (lf 98966515908636) (lf 100617462112403) (lf 100617462112403)) (node (lf 9224371956933029675162) (lf 8855419057754612645974) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 122609103437898) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159239) (lf 981891933365026870) (lf 8117477227315245695044) (lf 12282159239)) (node (lf 66524816023593) (lf 622632) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925283) (lf 1004413776973873164) (lf 1925283) (lf 1925283)) (node (lf 3211529) (lf 6789167505832317108232) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3293511) (lf 1044912087149379596) (lf 872488965)) (node (lf 1564833) (lf 702640709391581200) (lf 1564833) (lf 1564833)) (node (lf 8486466157489704943750) (lf 9150404814656219037748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091621) (lf 1004400584578973734) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476787339) (lf 3482023) (lf 945853789289201714) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 819738700165857304) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14161584277) (lf 14630469708) (lf 14161584277) (lf 14161584277)) (node (lf 7986667575) (lf 891820491177246788) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570256915) (lf 1008913529384468508) (lf 7748461271151486107698) (lf 5570256915)) (node (lf 11363716797751741530132) (lf 981870486714155036) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 15101305051) (lf 12818571352) (lf 15101305051) (lf 15101305051)) (node (lf 974959) (lf 127558314950744) (lf 974959) (lf 974959))) (node (node (lf 84628054252200188107194376) (lf 1597504) (lf 1062960569982320714) (lf 84628054252200188107194376)) (node (lf 12550824091) (lf 1080981565829988392) (lf 12550824091) (lf 12550824091)) (node (lf 15906676901) (lf 90169886367764) (lf 15906676901) (lf 15906676901)) (node (lf 3277077) (lf 8707773004689676255240) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7231862348606289805445) (lf 3195219) (lf 765693306419363860) (lf 7231862348606289805445)) (node (lf 2214797329) (lf 9664299024) (lf 2214797329) (lf 2214797329)) (node (lf 8634058124478159274122) (lf 8855446060660679245876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 1062972118746890278) (lf 16040943823) (lf 16040943823))) (node (node (lf 81000834017453136196747268) (lf 3506557) (lf 909834887874822212) (lf 81000834017453136196747268)) (node (lf 164933992292364) (lf 131951596797976) (lf 164933992292364) (lf 164933992292364)) (node (lf 999917328870719638) (lf 131956025983066) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528306077753) (lf 1062957271447494724) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182836931263069331474) (lf 98966985670700) (lf 909824989048946738) (lf 10182836931263069331474)) (node (lf 93696104730989123407757334) (lf 117653515894824) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843423) (lf 1004411577682149384) (lf 1843423) (lf 1843423)) (node (lf 9445859000902036996286) (lf 127558315049064) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6107144219) (lf 16107462768) (lf 6107144219) (lf 6107144219)) (node (lf 138550948823196) (lf 1008905279020367916) (lf 138550948823196) (lf 138550948823196)) (node (lf 16040911015) (lf 105013293285396) (lf 16040911015) (lf 16040911015)) (node (lf 3211559) (lf 882795696313892876) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355901063) (lf 3490139) (lf 882786896731209748) (lf 13355901063)) (node (lf 1351843) (lf 8264843990133075312664) (lf 1351843) (lf 1351843)) (node (lf 12322920488879339945998) (lf 1116994970222854202) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974511) (lf 122606955954218) (lf 1974511) (lf 1974511))) (node (node (lf 5301985295) (lf 963877532305375248) (lf 11006804056) (lf 5301985295)) (node (lf 1425552) (lf 8265123213309972791320) (lf 1425552) (lf 1425552)) (node (lf 51133398212635) (lf 1135024762163740748) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615707) (lf 1062958370959122502) (lf 8389615707) (lf 8389615707))) (node (node (lf 99516339626117) (lf 11678277678) (lf 909828285704781880) (lf 99516339626117)) (node (lf 31339772813353) (lf 837769590141796392) (lf 31339772813353) (lf 31339772813353)) (node (lf 942181) (lf 105014367453196) (lf 942181) (lf 942181)) (node (lf 17249018081) (lf 8707529810309797806088) (lf 17249018081) (lf 17249018081))) (node (node (lf 51129237020685) (lf 1008919577168183374) (lf 51129237020685) (lf 51129237020685)) (node (lf 1597507) (lf 14362001452) (lf 1597507) (lf 1597507)) (node (lf 1117024664621465828) (lf 122607493218354) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506479) (lf 7231952416195958210572) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 909804096448970764) (lf 1597573)) (node (lf 14832345229) (lf 1117015863829921888) (lf 14832345229) (lf 14832345229)) (node (lf 56630151012359) (lf 1117024657037197356) (lf 56630151012359) (lf 56630151012359)) (node (lf 9224444023324234301610) (lf 122610311790684) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 83572548509828) (lf 3178857) (lf 882798996459388970) (lf 83572548509828)) (node (lf 1035923583015338118) (lf 1080947480969183256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 63228026183699) (lf 1080981565829988416) (lf 63228026183699) (lf 63228026183699)) (node (lf 68727597867061) (lf 909828286174543928) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731940489) (lf 1008913529116033048) (lf 6789203553321033809962) (lf 9731940489)) (node (lf 133603213631667) (lf 1008892084880932892) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332555817037) (lf 9150593984532266614870) (lf 53332555817037) (lf 53332555817037)) (node (lf 139105067180253) (lf 990907373118521426) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1253401) (lf 102265520652346) (lf 8707809066472044118084) (lf 1253401)) (node (lf 136901614297269) (lf 15033172008) (lf 136901614297269) (lf 136901614297269)) (node (lf 8929278100447367282850) (lf 76972190007308) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326217) (lf 801715506368626696) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3244363) (lf 801730903557947412) (lf 4630618117)) (node (lf 1564827) (lf 79167790317584) (lf 1564827) (lf 1564827)) (node (lf 58829979639883) (lf 1008905279020466228) (lf 58829979639883) (lf 58829979639883)) (node (lf 138554573168874) (lf 882796792805621798) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 13624500363) (lf 3195253) (lf 1062947379601047602) (lf 13624500363)) (node (lf 129205167055019) (lf 10201071640) (lf 129205167055019) (lf 129205167055019)) (node (lf 14094467220) (lf 16912449612) (lf 14094467220) (lf 14094467220)) (node (lf 16712130743) (lf 909834883244310596) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 10939105320) (lf 828760195756130354) (lf 12013707411)) (node (lf 12148170917) (lf 9150512887853136592924) (lf 12148170917) (lf 12148170917)) (node (lf 14832853149) (lf 666607518017028104) (lf 14832853149) (lf 14832853149)) (node (lf 2105583) (lf 12818743384) (lf 2105583) (lf 2105583))) (node (node (lf 88520954912905) (lf 131952334995520) (lf 1062960570519355466) (lf 88520954912905)) (node (lf 16845856923) (lf 1080987063388209192) (lf 16845856923) (lf 16845856923)) (node (lf 7449944167) (lf 1004396185324437524) (lf 7449944167) (lf 7449944167)) (node (lf 3490073) (lf 1062924286635638792) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764803079) (lf 3342675) (lf 7305712375291212873748) (lf 4764803079)) (node (lf 6509830161) (lf 123154966773776) (lf 6509830161) (lf 6509830161)) (node (lf 59929625469003) (lf 1008906378532094006) (lf 59929625469003) (lf 59929625469003)) (node (lf 1974385) (lf 828755794152849450) (lf 1974385) (lf 1974385))) (node (node (lf 702640716170477700) (lf 3408255) (lf 1062957275205697604) (lf 702640716170477700)) (node (lf 61026049777679) (lf 981868287690899480) (lf 61026049777679) (lf 61026049777679)) (node (lf 66526963769431) (lf 136354475212896) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445950943320) (lf 122608700784708) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 86321931657363) (lf 1335340) (lf 990889780731117618) (lf 86321931657363)) (node (lf 101717107859607) (lf 138546786959400) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843297) (lf 105012487979016) (lf 1843297) (lf 1843297)) (node (lf 8658067553) (lf 738667313829609480) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537361555) (lf 113260637044812) (lf 10537361555) (lf 10537361555)) (node (lf 1564735) (lf 1008906378532012076) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 1004423673115541524) (lf 1908841) (lf 1908841)) (node (lf 3424553) (lf 90169349439500) (lf 3424553) (lf 3424553)))) (node (node (node (lf 22541129293831) (lf 3277149) (lf 1062930883168370708) (lf 22541129293831)) (node (lf 125906229436549) (lf 810731499300388888) (lf 125906229436549) (lf 125906229436549)) (node (lf 13893197967) (lf 8855419042361449857082) (lf 13893197967) (lf 13893197967)) (node (lf 17248952557) (lf 882803389875388466) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892722831) (lf 1116999919636250640) (lf 1062977066414997608) (lf 13892722831)) (node (lf 1966224) (lf 9150666008041444212760) (lf 1966224) (lf 1966224)) (node (lf 104576584825608357357961242) (lf 1135026961187029068) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 945866978798223434) (lf 16980599027) (lf 16980599027))) (node (node (lf 6641530511650192507012) (lf 13087703092) (lf 1044936275599753272) (lf 6641530511650192507012)) (node (lf 35737953558553) (lf 1008906378532012072) (lf 35737953558553) (lf 35737953558553)) (node (lf 106994141370981130044981282) (lf 747674510333100044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 801730902752641032) (lf 3187075) (lf 3187075))) (node (node (lf 10478164982626875817996) (lf 1117005970372755534) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 680003) (lf 16643981356) (lf 680003) (lf 680003)) (node (lf 136355549880548) (lf 107763146154052) (lf 136355549880548) (lf 136355549880548)) (node (lf 3424565) (lf 828739303156154380) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 286725) (lf 3522871) (lf 7305793435686459179020) (lf 286725)) (node (lf 10537361549) (lf 1080981571400237142) (lf 10537361549) (lf 10537361549)) (node (lf 1613893) (lf 123151745384492) (lf 1613893) (lf 1613893)) (node (lf 8255266891) (lf 111063493541962) (lf 8255266891) (lf 8255266891))) (node (node (lf 9740061023700435124228) (lf 3440993) (lf 801732004143317030) (lf 9740061023700435124228)) (node (lf 1026919682161262724) (lf 963853888912687128) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15101190289) (lf 14630469696) (lf 15101190289) (lf 15101190289)) (node (lf 2105585) (lf 122607492595762) (lf 2105585) (lf 2105585))) (node (node (lf 13892968591) (lf 878301993096364056) (lf 801731999043043366) (lf 13892968591)) (node (lf 63225878454323) (lf 1008892084880736284) (lf 63225878454323) (lf 63225878454323)) (node (lf 138003542139083) (lf 1135039055815114828) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250203) (lf 990902975072010314) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838921751) (lf 1008913530995081268) (lf 8707908139066776682552) (lf 5838921751)) (node (lf 35737953542185) (lf 1080966172666970152) (lf 35737953542185) (lf 35737953542185)) (node (lf 1876131) (lf 1004403881369075724) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 90169081004040) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204363) (lf 3260741) (lf 8707809035685718540300) (lf 1204363)) (node (lf 221207) (lf 1135043458626453624) (lf 221207) (lf 221207)) (node (lf 12027736550504384708614) (lf 119858445107246) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129722466349) (lf 129753378816095) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 2885804043) (lf 3244397) (lf 1044928583045021738) (lf 2885804043)) (node (lf 57727112241161) (lf 810731500105793560) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698602707) (lf 1080987063388209216) (lf 14698602707) (lf 14698602707)) (node (lf 13724918087124272316468) (lf 990893079467360312) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1319057) (lf 89620667007004) (lf 8707691958588081111082) (lf 1319057)) (node (lf 8929061901273685835922) (lf 113260167282716) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605853) (lf 9298240000213807661152) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050845) (lf 1062972121699680338) (lf 17249050845) (lf 17249050845))) (node (node (lf 48932092846101) (lf 1008913531397734458) (lf 8707854102468317904964) (lf 48932092846101)) (node (lf 136351858475160) (lf 119852807847976) (lf 136351858475160) (lf 136351858475160)) (node (lf 7852630117) (lf 1044957718492545036) (lf 7852630117) (lf 7852630117)) (node (lf 3375377) (lf 828737104132898824) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221568645) (lf 3490125) (lf 90169886310420) (lf 13221568645)) (node (lf 1564815) (lf 1116971880478507024) (lf 1564815) (lf 1564815)) (node (lf 99740291233317385788735498) (lf 117659824472116) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584210991) (lf 945847187588923430) (lf 7584210991) (lf 7584210991))) (node (node (lf 24740957921293) (lf 3449251) (lf 945857087824085048) (lf 24740957921293)) (node (lf 1053937981793255562) (lf 1116976278525181976) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 65426915254343) (lf 138552290541646) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577650871) (lf 122608700555332) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 1597480) (lf 8117450195821876772914) (lf 14161240211)) (node (lf 101716973625493) (lf 9298140883638609985564) (lf 101716973625493) (lf 101716973625493)) (node (lf 16980353181) (lf 860278797419986952) (lf 16980353181) (lf 16980353181)) (node (lf 2056415) (lf 1062970465587028060) (lf 2056415) (lf 2056415))) (node (node (lf 720660063086346376) (lf 1597516) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9224227823600260169882) (lf 1135043453861691432) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7986798631) (lf 1004410478975811604) (lf 7986798631) (lf 7986798631)) (node (lf 3522845) (lf 666609716570521612) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9597689991) (lf 3178841) (lf 801722105317441556) (lf 9597689991)) (node (lf 10805780625) (lf 8265105194513416765456) (lf 10805780625) (lf 10805780625)) (node (lf 59928551661581) (lf 123157516910646) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657395039200723052) (lf 1004418177033715754) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1171471) (lf 734172510832263184) (lf 1044946175231066186) (lf 1171471)) (node (lf 11745452175) (lf 7896134288639582126104) (lf 11745452175) (lf 11745452175)) (node (lf 1549291054346977304) (lf 963883575726948428) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 140754200477928) (lf 108864469663814) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 12147925139) (lf 119857706909740) (lf 7453367412465659838520) (lf 12147925139)) (node (lf 7010591510958326464662) (lf 1008901980485435432) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106390194929471084095537184) (lf 1044909887320743944) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8657969249) (lf 7453115184498247565320) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550627467) (lf 123158389325900) (lf 12550627467) (lf 12550627467)) (node (lf 1564859) (lf 113254932676652) (lf 1564859) (lf 1564859)) (node (lf 66528037642281) (lf 122605479559188) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326251) (lf 6567788564747913576460) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 155659) (lf 3506491) (lf 8117450174931155845132) (lf 155659)) (node (lf 10805813397) (lf 1008926169741606947) (lf 10805813397) (lf 10805813397)) (node (lf 1459221259480481796) (lf 981902372551442476) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726091) (lf 115459727548498) (lf 15906726091) (lf 15906726091))) (node (node (lf 84122371432583) (lf 3539297) (lf 91270471680038) (lf 84122371432583)) (node (lf 56628540137479) (lf 1134990677302902808) (lf 56628540137479) (lf 56628540137479)) (node (lf 15034073232) (lf 16912449600) (lf 15034073232) (lf 15034073232)) (node (lf 7718199347) (lf 1062972119552196658) (lf 7718199347) (lf 7718199347))) (node (node (lf 1224996691971784716) (lf 10939990040) (lf 8707691956389057855526) (lf 1224996691971784716)) (node (lf 92487031301390908245950482) (lf 981870486713892892) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003407790235) (lf 9150548944137946316878) (lf 138003407790235) (lf 138003407790235)) (node (lf 2072701) (lf 1062960569982378058) (lf 2072701) (lf 2072701))) (node (node (lf 14429659287) (lf 13087719478) (lf 8707755023276515573828) (lf 14429659287)) (node (lf 66524279119913) (lf 131948912050216) (lf 66524279119913) (lf 66524279119913)) (node (lf 1892515) (lf 891789698409218060) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 90169081233416) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3211591) (lf 76973599293452) (lf 1597587)) (node (lf 1319067) (lf 83572547584016) (lf 1319067) (lf 1319067)) (node (lf 963883583311200390) (lf 1008901980485681198) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 110016382146554406048989228) (lf 14966620276) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10403029131) (lf 3285391) (lf 882803394505900082) (lf 10403029131)) (node (lf 32438747504683) (lf 9150395792063801491480) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929206034056095482002) (lf 1135039055815114816) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147507) (lf 1062972119954849848) (lf 8121147507) (lf 8121147507))) (node (node (lf 3422724115) (lf 85767007526940) (lf 7231952437086679138354) (lf 3422724115)) (node (lf 64324987412501) (lf 131951865233436) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725718491165) (lf 122606687084582) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056879) (lf 122610311200856) (lf 1056879) (lf 1056879))) (node (node (lf 84628054252200188107210772) (lf 524323) (lf 8707773038774536716358) (lf 84628054252200188107210772)) (node (lf 11585104751532957909018) (lf 138546787221544) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15638241477) (lf 76973599350796) (lf 15638241477) (lf 15638241477)) (node (lf 3490065) (lf 7453367386077380771848) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074183301) (lf 3490127) (lf 747678907909849108) (lf 11074183301)) (node (lf 2214830097) (lf 9664200720) (lf 2214830097) (lf 2214830097)) (node (lf 981897982089117834) (lf 1008905279020564532) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194343) (lf 1004423674323501094) (lf 16175194343) (lf 16175194343))) (node (node (lf 80999653353768227677749252) (lf 3375485) (lf 1062950678135930936) (lf 80999653353768227677749252)) (node (lf 164929764409356) (lf 117657945423896) (lf 164929764409356) (lf 164929764409356)) (node (lf 135804116164759) (lf 136353804124246) (lf 135804116164759) (lf 135804116164759)) (node (lf 70926621122665) (lf 1044942872669577284) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 29139004465171) (lf 123156241842216) (lf 8117459203021131530290) (lf 29139004465171)) (node (lf 31339772796967) (lf 4295327784) (lf 31339772796967) (lf 31339772796967)) (node (lf 778331) (lf 882780300131205128) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 1062977070374420584) (lf 2023615) (lf 2023615))) (node (node (lf 828750302635262088) (lf 14631329882) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16980025501) (lf 819754091852234796) (lf 16980025501) (lf 16980025501)) (node (lf 15638257863) (lf 1004413777510744084) (lf 15638257863) (lf 15638257863)) (node (lf 3490079) (lf 765702106002046988) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3359067) (lf 8707691946493453205524) (lf 11208351879)) (node (lf 319523) (lf 85772107743256) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 9150566945342316298294) (lf 1695823) (lf 1695823)) (node (lf 16175194349) (lf 1044957720505810986) (lf 16175194349) (lf 16175194349))) (node (node (lf 5301723147) (lf 89619861864464) (lf 120957285662808) (lf 5301723147)) (node (lf 131403384971407) (lf 8043744270026546003992) (lf 131403384971407) (lf 131403384971407)) (node (lf 1794139) (lf 981902372551442508) (lf 1794139) (lf 1794139)) (node (lf 1153058410315186360) (lf 1004423676470984774) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 99516071190661) (lf 136350381572140) (lf 8707746009480191049784) (lf 99516071190661)) (node (lf 9076653868811560468630) (lf 98961147199528) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304993) (lf 122604674252808) (lf 15101304993) (lf 15101304993)) (node (lf 17249050865) (lf 738671711876186120) (lf 17249050865) (lf 17249050865))) (node (node (lf 15944730714125) (lf 138551552344140) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441222253865320504) (lf 138546787123244) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 136905372803303) (lf 93469494992938) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359023) (lf 6789203536828359393292) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 7453376395475658784780) (lf 1138821)) (node (lf 10537312397) (lf 1135026965952036954) (lf 10537312397) (lf 10537312397)) (node (lf 1630279) (lf 1080987063388209196) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 14966620248) (lf 16846250187) (lf 16846250187))) (node (node (lf 79174032212100) (lf 3260771) (lf 91270471909414) (lf 79174032212100)) (node (lf 127005875364007) (lf 83567984345112) (lf 127005875364007) (lf 127005875364007)) (node (lf 63228026216531) (lf 131948912148544) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315699) (lf 1004410481391730744) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956873) (lf 963877532842246168) (lf 1062940778773020710) (lf 9731956873)) (node (lf 133602945179827) (lf 8264952078723155656732) (lf 133602945179827) (lf 133602945179827)) (node (lf 9224371956933029609626) (lf 9150566962934502342742) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227619436) (lf 115461539430482) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14429642887) (lf 1008906383028650038) (lf 8560199085085080240196) (lf 14429642887)) (node (lf 66524816023577) (lf 13825065000) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990851) (lf 945832893937762316) (lf 1990851) (lf 1990851)) (node (lf 3227913) (lf 765686709349597192) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 1062926485658894348) (lf 1409359877)) (node (lf 1826977) (lf 702640711002193936) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 102266661453876) (lf 1663051) (lf 1663051)) (node (lf 1135039063399416036) (lf 860288695038050342) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624270987) (lf 3506545) (lf 97867541446706) (lf 13624270987)) (node (lf 90068884532266470469812234) (lf 8264961083723387158552) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14832672917) (lf 15033172044) (lf 14832672917) (lf 14832672917)) (node (lf 16712130803) (lf 891820484734795844) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570453523) (lf 1080953531236483100) (lf 828760193877082162) (lf 5570453523)) (node (lf 12416622771) (lf 1008892084881031196) (lf 12416622771) (lf 12416622771)) (node (lf 139103322218715) (lf 860264503768612872) (lf 139103322218715) (lf 139103322218715)) (node (lf 115457138689183988937637950) (lf 129755190755416) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 84122774184073) (lf 113260637044800) (lf 8560280153176907939914) (lf 84122774184073)) (node (lf 16845856947) (lf 1117010363385823272) (lf 16845856947) (lf 16845856947)) (node (lf 15369543845) (lf 122606553563156) (lf 15369543845) (lf 15369543845)) (node (lf 3293461) (lf 1044909887320686600) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1105927) (lf 3227987) (lf 765693308298412052) (lf 1105927)) (node (lf 4362346521) (lf 113259361976336) (lf 4362346521) (lf 4362346521)) (node (lf 51132458688581) (lf 837769591349788726) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943791) (lf 105014501474342) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720907) (lf 3539325) (lf 945863684893851716) (lf 86321394720907)) (node (lf 1433647) (lf 136349643374616) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951382) (lf 136354072559706) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528305946681) (lf 1062972120760156228) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10182836929063844724740) (lf 100066497314860) (lf 8117513246216660074546) (lf 10182836929063844724740)) (node (lf 101717107957927) (lf 123151745122344) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827035) (lf 909801897895477256) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 129750157590623) (lf 2105473) (lf 2105473))) (node (node (lf 3959644179) (lf 16644333688) (lf 3959644179) (lf 3959644179)) (node (lf 16912957596) (lf 100059853537324) (lf 16912957596) (lf 16912957596)) (node (lf 16577781959) (lf 81370236518420) (lf 16577781959) (lf 16577781959)) (node (lf 3227943) (lf 891802895568650252) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13356032135) (lf 3539291) (lf 8707745989688981749780) (lf 13356032135)) (node (lf 1368227) (lf 9150287705672744402968) (lf 1368227) (lf 1368227)) (node (lf 12322920488879339913230) (lf 123157785346106) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 141303419347177) (lf 1004403883919212594) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731956875) (lf 981874338628845584) (lf 1044956070835716188) (lf 9731956875)) (node (lf 1966254) (lf 9150566928849641881624) (lf 1966254) (lf 1966254)) (node (lf 67626072694859) (lf 1008926169741606988) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615675) (lf 1062972120894373958) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537312389) (lf 963877534318641198) (lf 8117477220718175928376) (lf 10537312389)) (node (lf 31339772813337) (lf 100059853537320) (lf 31339772813337) (lf 31339772813337)) (node (lf 942183) (lf 90169349496844) (lf 942183) (lf 942183)) (node (lf 17248952545) (lf 666607519426314248) (lf 17248952545) (lf 17248952545))) (node (node (lf 10477894764999764770828) (lf 1008919579315667022) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 565315) (lf 14630469676) (lf 565315) (lf 565315)) (node (lf 131957033582820) (lf 105015709827128) (lf 131957033582820) (lf 131957033582820)) (node (lf 3162419) (lf 7305739392490930634764) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 8117477196528920117260) (lf 1138823)) (node (lf 8117288054694580748428) (lf 1117015865977405536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 56630687883271) (lf 1135043453861691436) (lf 56630687883271) (lf 56630687883271)) (node (lf 1941613) (lf 127556167958632) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 3211625) (lf 891806195714146346) (lf 1138699)) (node (lf 1035927981061849222) (lf 1116976278525018136) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12470512453668972421186) (lf 1135024762163740736) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528306044981) (lf 1004413779926663224) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 9731940489) (lf 1080971123154092056) (lf 7231925411090868355114) (lf 9731940489)) (node (lf 6863008549520194945170) (lf 1080949679992602652) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 68725987057755) (lf 9298167937122211463254) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599021) (lf 1004423677276291154) (lf 16980599021) (lf 16980599021))) (node (node (lf 13745439023113) (lf 927843788759089210) (lf 990899676335767620) (lf 13745439023113)) (node (lf 136901614297241) (lf 16107044904) (lf 136901614297241) (lf 136901614297241)) (node (lf 1876069) (lf 122604942458892) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 8117369107938839773192) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3260747) (lf 828752501322219540) (lf 4630683653)) (node (lf 1826971) (lf 9664004112) (lf 1826971) (lf 1826971)) (node (lf 99740291233317385855918146) (lf 1080962874132135988) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 138554371817700) (lf 1004410480183771174) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 7453250302387237781643) (lf 3277173) (lf 97867541676082) (lf 7453250302387237781643)) (node (lf 129204361715851) (lf 83567984508952) (lf 129204361715851) (lf 129204361715851)) (node (lf 120960373522580) (lf 117661569302606) (lf 120960373522580) (lf 120960373522580)) (node (lf 16577880279) (lf 1004413780731969604) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161191059) (lf 4496654376) (lf 7305793456577180106802) (lf 14161191059)) (node (lf 12148170901) (lf 8043744272225569259548) (lf 12148170901) (lf 12148170901)) (node (lf 139103053766813) (lf 1004384089891045384) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105567) (lf 7785406552) (lf 2105567) (lf 2105567))) (node (node (lf 101715631349909) (lf 136352529055808) (lf 1062970465587003480) (lf 101715631349909)) (node (lf 102816351084699) (lf 1117015860944044072) (lf 102816351084699) (lf 102816351084699)) (node (lf 7986815079) (lf 1004400583371014164) (lf 7986815079) (lf 7986815079)) (node (lf 3375389) (lf 738671712144621580) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617368583) (lf 3359063) (lf 7453286327881157722132) (lf 2617368583)) (node (lf 6510092321) (lf 136349106503696) (lf 6510092321) (lf 6510092321)) (node (lf 51132458688525) (lf 1116992771199598646) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129856946281) (lf 882810541734133802) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79174300680324) (lf 3506559) (lf 107763146326084) (lf 79174300680324)) (node (lf 11142328850567594852390) (lf 1008889885857775640) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 53332287348761) (lf 138553498501216) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643749955258445950812216) (lf 909835982755938374) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 99516071190675) (lf 1597484) (lf 1062947375842787378) (lf 99516071190675)) (node (lf 135802102669479) (lf 810743593928343592) (lf 135802102669479) (lf 135802102669479)) (node (lf 70925010313305) (lf 74773166751752) (lf 70925010313305) (lf 70925010313305)) (node (lf 8658067521) (lf 6124949611188743929864) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361547) (lf 117653516156963) (lf 10537361547) (lf 10537361547)) (node (lf 532543) (lf 1116992771199516716) (lf 532543) (lf 532543)) (node (lf 66528037642343) (lf 1044916484390510612) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162411) (lf 990882087370981388) (lf 3162411) (lf 3162411)))) (node (node (node (lf 22541666164743) (lf 3293533) (lf 81371645804564) (lf 22541666164743)) (node (lf 98967120789636) (lf 819738698689347608) (lf 98967120789636) (lf 98967120789636)) (node (lf 16040714439) (lf 9150566947541339553850) (lf 16040714439) (lf 16040714439)) (node (lf 17248952557) (lf 1004410480989077554) (lf 17248952557) (lf 17248952557))) (node (node (lf 11745222795) (lf 1134996725959720976) (lf 127554355626088) (lf 11745222795)) (node (lf 1466419) (lf 85764860084252) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357895706) (lf 1080987063388209228) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 1004418179181199434) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237015) (lf 98961147199523) (lf 1062950674377670712) (lf 1237015)) (node (lf 66524816023607) (lf 1080963973643681832) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892581) (lf 1004393985764278284) (lf 1892581) (lf 1892581)) (node (lf 3195139) (lf 828752500516913160) (lf 3195139) (lf 3195139))) (node (node (lf 10478164980977407000588) (lf 1135020366734786638) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1614019) (lf 16912449580) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 122608701177924) (lf 1925227) (lf 1925227)) (node (lf 3359031) (lf 8117396131735627300876) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p33686 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c2c3aa441580a21052416c28500a61f7e02784c08f2b1a640a483228c6315f445286308f0f0cbc09781588f070e4c1c08c5a8f03172403184268efb23343ca46f1823e025a04ec09d22fa16c4864409d813a43222f0c12301bd027604e8fa70b6e45a441687df22ea0fec2cf85b522fe116420688230f02227c410877d112220e430185dd0dda46042c385850afe3a8c2f08017003e027c221846f0f0648bc153910d0de20a7c2e0827f22e20cf491684348f0702747d3882d0fbe45d41fd85b522fe16dc8b484590c06167c20688250f06229c31587870bce2e523c3c5e10b3e02747d3882d0fbe45d41fd85b722d216d48bf8459081a005c4138787117e46042c3827f06521aaa2f0c09d1f4e16dc8b4882d0fbe45d41fd859f0b6a45fc22c840d104a1e0c45388230f02227c410877d1122180c2ee86ed230248bc2f086f10c56179c65d497f8e061d52378c97f0bd2189460446ed8de21cec376497f8d361a74926827312fe0cf489b45e1813a3e9c91782a7221a16dc8b4882d0fbe45d41fd859f0b6a45fc22c840d104a1e0c45386032302161c2bf85c10bc245c4315862f00ee1c5414e917b05ca448c9148ffd009648d610e80e2a45f16d48bf809d1f4e16dc8b4882d0fbe45d422c8b94905b00e492047df8fbe16142c0882d07f245c423c8450a44f1dbc395482da4821f7c04e8fa7247620843be882d0b0a160491a84508fbf02747d3859f01663ff401a923f22d20fdc207922710421df4448882d0fbe02747d3923f22d20fdc0598ffd017a448c9148271013e009c8c090c90c0a495c89b9235245d489638a84690c6102769208407244a0272915d207104102768c0922b0d1a44dc04e80170bba161c2dc833d04fd495e2c38583056e0eac19e8324a4ab1a0491bc7290c7948ae913809d0b3e43242db9169246e1024410877d245645d405e80b322463ff41668bf088130fdc204522b8c06027486485b722d248dc1fb809f004e007c2cf88391122110c237925122e21704915857ca4a316142bf8430a45709c4139922b2245229645288cb1121027604e90c8a49b0fec301857ca47b1c5435451f9808248f204ec09d0b0e01142da917f0b6e45a42cf91f91ffa119c01e924d24a6494413f525387ee1042928c3290b6e45a42da917f08ce161c2c28045006204a48c0859f0b022084412877d0f061fdc453833d226e09cc346831107560b248918605059a18ba927c19d02ad493632e9243824a0bf28fcc09d0b0e16140228031023e036c13f809302c6477408dc261039102762c38015013a43242db9169007e47e4835409d80d2019c00a85870b023a8c7529243224649347fe82c90236092c0f0811d0139046e00a811aa49b490c891806b221a48fc8b490c90b6a45fc03691710b820fe402b80210b3e119c20688210efa20b4212846f0b6a45fc233826f230216142c0924d0c0611448ba524d8b3e1034410877d112215f4346922ba45644da925c40d249318c4923c825248b230c453524380d6443491f9169219216d48bf860500da45c413783f90b3e49149218ffd08ce028c2068821104a1df43c187df0f42229c15a80d30c5e0b5c085865d05f1490e0348067002a3a8c75292428237084408d80daa48b01a403380151d463a941668ffd2487047406d8211040e092a920d169247f16dc864523d823a037a91dc59f081d48e62c38581058d48de22c846722ea02cc7fe523588de11e48b885c100ba1092919c787117e1aa2918c2b70fbe1df44108410a45f0bfc139859f0b0e16142bf8ea30d1a15f42e085c322e2443403b8435053e48b6363819906d548ae2c38583067a0ecc1925229859a489e8bf92258b6a4322911c125012d488641c88cb1041487e0de81b7049548762d5803f082119de33b866d0ea9486e0988158a4331b1c0cc84d6a42f0ff4345813109491ed645787b4a42b013420a52138e021452908c5b10501027605880da8137027400a809aa417100c905520f8ba20d74039829ea41b04e412581b902f9482e30d80bd08a104ee1a19070827304ec09c824aa40b17b43e9d2050fa547d62ad865909050026004800323e91f6e0c6839b03891e3e3c787da906b220441a5209919620e2903c77d10594816465889ca407232c3ef5201831e092a42cc78710b147fe2e08424a3fb16dc14151fb8f02227a8fcc34904fd47de2d78840905f1e0441751f58c06110a8f9c275068e09fa8f8c5b105051f5646687d4a3df1a142fb51ed84ea09fa420c3ff08291e2e3c58840a3d71d8436f428384ea0a0a8f4c8cb0fa51f8e46187e2a3cf09d414351e58b8617b28f1c11323c322243d6c8b50f5919060c98197006118f632085810c79477e0ca8191006147760c581890061476e38081e30a29476603b829e919f202446d88cea3af0f7c1f95177867604f4191437586ea0e2c1b9838717010dd68bb8c5f06ea2e428bbc379071e2dda1bbd17706ee0e441bc8ab086ef45dc62f8377158d45de1c5837307122ae28b3d16722d6116c8bb516788be11948b351d595c6340426f8cf2a3a709840c681cca3a3077c0f18452a2f347448bc846722cd4746230845b22dd473e2d186d50d4547363a0873f00de01cc125440b87ee102a8e5d1cb239a00d47df51cd9ede472e01b803b1eb947268e4902d08ca46fa8e4c46708c640a28e3c25f07e1) (ReplayFast.packedGroup 6 0x236c40447ff91b61ffa44dc8af117d21f6457887c90db22bc436487b918621ea41ec8c310791e8646187a08c9723343254869919a21a23e8c8cb0fa11dee465877a90a7232c429473791c21cda44cc8dd0e6d225e46f8736912b236439b464b915a192a2bec8970af9224e44a857c9123224c2be47d1912215f23e7c89b0af91f3644c857c845b1f3c11647c98f9a08b23c8c7d104591e363e4822c80cb1e4403240138f1a004a3c4c78900251e163c280128eff1dfc009477b8ef6004a1d7c3e1075d0ec61f083b089fb153c27e44cb8aa2132a266c551099911de2a9847688830fec220444587f6111221fc3fb087d12961fe84a48acf15342b345638a9a158a2b2c54d0ac94bce13c92f2a5cf097c97352138aae484a960c55525814ae613b92b8a52b156494a427f84ea09fa988c25d24ed4c3e3b591c6a4bb100c92e525f8806497a931c69924c548ee201923aa43b0fdc90e489f84ca227a928c06d24a1229e1f088a6a42309d4908478187f21e0220ac3ff082948561ff9214a3b714fc8ed51f3809e47ca178c3eb05e10a0613a82808907156c24142c384f20b0a163c279058d0b1613c82c48a23155c288445588061152227c403089d1136201844ca2ef09ec8bb436987d20da21b6c3e906d90dbe1f4836e878f0f9c1e3429f84ee0a7a14dc27705350a8613b82a0859309e4164431f84f60c7a191c27b064512be20284ae853309dc14c4433880210ca26dc55909b513662ac84d889af156426b436787d20d9a1b5c3e906d50c9e13d8326864309ec190432584f60c92165c279059510d6200843488631004218442d880210b2217c401085d1146201845088a7100c22944d38ab2134a26ac55909a915c62aa85708a33155c28c45158aae1452289c5570a25145e2ab8516a3a3100c8e852ef88024bba974c39f25d14b162da9170a54f09e4953459b8b364b12142c275050948662ac92188f2b09ec3ca522d87d248b2986c04d23ed483e13b920ea61704bc1879309a4e60562983c8870f77231c3dd530582da071a14ec5db05394c0e7f4910f059a440a3e5c7cb04594c0601f840ea5ff4a1420747dd918e1f72432c88d10c920064638800a5fb00fc97dc6a725f3103c97bc82911814bd609792bca5e70b9c05a82c6a5e31edc46052ef80ee176c21a52ed820603fc018440f87ee103a975c01d0b0a0a0a974c3e90d7a06341b552e78a9a1dac2b352e58a8215c2559d2e515662a0c1be8b7895670e4c55952e5957a31641c08b88a5c709d402292b925c315fc14152df84ea17448f88015053d4b7612881d303f54b6e2d685f8a5b3094c44781fb0f8f207c3e352c784be4b1a2b5c54d0ad54b5e2e885f88c9b193c326859ca5ab0fa40c6836696ef221c462c8c711892ac65588b7715020dfc53f4b77872e0e145bb4ab187320e0c1ca8ab0a5a701ac968c0430125409622c846720494a0e2db9282a59f1cec3a1872aa57b0fdc01f8157250a103a5c0cb8125794b3620283ff09794b2e56b808314bd4b263b788a5256e1672963c54d0ed6159c91491d6a58b1634012829ea58708bc11c81c4a58309a42b852bf8c0a028c2be82b511361f9e40887e697034afc1c9837d17014afe5c8838118bd4af655c8a8d06f62b1a95dd2b7257301ac14f52b78bb217543aa430f84e60c3a95ac261038922963b788a495672acc1bd8abca56716d414152b18b820174957c5ed01124ab6451879b91021e6a955c26703994aa613b85d105354a9e30d80bd05914a963ac869d0e314a8e2d285eca54318143049198a53f1314275529d84e2028c15b529b94aa2c940638bf0a4630b34918500f89c2137c66e5009a01206b40d28fc0a0133ff40d18fc698833104804900f08b240c2804cc412012115c809501f8b4a103a804c45d1883408c80f8463201130d67ca9053034a448a552c377154a31046188397186931061be838518812a961bb8aaf154a0dfc5535299809e05f294bc7430e721bba683ccf91a0e147c67f5295831e135a949c45f08b6469a948c03d08214a3e1178239038d0a1e13a8286882316a4208523188ce16a430283f704e2028c01e923090532204414528d845e08e40e642858b6e014c14247b791021eda945c6830ce61d5213fc04b04fd4a261cc86a6850f012c143528787ee11940fa921d0f0e4a1641587b990221ee2941c05305054a062c4858b0e1947662ed91d8a4ff1d243a28743052e0dbc12082f0a4fb1d6c37a86230a461c6c333927b91a2234c45843f38eba0f7c12f83f2a4f31d7c1f852778a9a1d9c2b452758d1a04bc0ab830f24e71fdc3d9527181ca1db43aa526f8802156c2ac8434a4db1b8c3728754a4d706940ab526985e202dc08384508fef232c3fb5267a4ce18943138d02a4cf301c3118c1aa4cb09d41a3804f0509073e86082a32115072e0e58231039d498e0a484ae86a70f8c1a9440d80721034042877d8efa208a8e3c3df238d498601c840c853b09dc03b82ed0539497e059844ea4bb078c0ef844ea4b7204c3f7c8db0fdd496644287c191a61f0292bc18f0399039637f86fd0b390386070801701c9493613b829ca3b309dc8ec52418452043a91fc1d509fd48ee0598452a45f153412f91c70ad248a640d888b911a222a8bac5b122e3012c14148a78df6076c1d748a58c9a1d5244fc5550a8615c241cc55707ce)) (q (ReplayFast.packedGroup 6 0x2b4c807d00f19952c3e28f852d161d508ea1184dd19ae147c6725423965214b466844db8332136aa10c6f526d1507ea0e8ccf09c62b3aa0ec4dd09be2b5a8dcc6b10dbd2f6e0c0818317b5465662088c7232a119c8dc414789c647520a1c1470286092aa0dd1b5205a116c8d14c1f8c4e188c60f4b478a5214ac28e8b46a833129c2694a71a83214a42968a70a8332b942958a78a82f120c24651c9a392467a586c1f516194c1e3b1825909c64c1a63ec6f70dea31f2a0ac2570ebe0e241f8541387ce07841254353830e0d4aa08c3412769503e1d8940d23ad4d3612f82af0df6076c9a683b1281b202c40a53ada4b60b829d4c25f269948be29786230eb6094c9d4922f26d117f6127875b01924eb22fdc5fb0afe17f2920c24f0f5e1f14920540ba75250268f0810ea80f10cc241416182c205c401847c98f92043aa02c04101b5500e25384d6a803016c14953ff8c320b229fec151049a07ea9fdc25327514fe637a871aa7c74f8c0fd53f783ba059410f53f58602229a9f9c13d063d4fc60cc84d8a7df063c26c4807900e1cda9b4c75d26d14fb6115811086a71ad41a953eb910615a29f4c02102f94f9e3ad824f0c4a031c3d848518f22214263fc6f70dea31fa9f2d37503f94f8e3e2880ea6ef074c37b937703f948be4448733245d4f862539218a7bf1e9441553dd8e661c6a9edd1fb10454f669488092a7af175c21953d58f8207f29e9c18d03914cd63b89334a47347b4140801724714f4602285b523cd4c9e9938474a79f21c444253cda3ae4f2e0fe93c98f8a206a9e3c0ed021d4eb631193ac90bf217c441856aa78b07740ef803086c7092c1b182f08f931eb43e4484b90e2212a9e1c16d03914f063af9396a77f212423a53bd8d7e1d529ddc4392773192423a46938d261d529dbc64905c14ed602791e6a767206c445856aa763129c28a874309ad4ebe3b888caa75b03ac32387b0a64f4c9c08753ab8e960bc29d4c52d274f1d742b453a583a61bdc1d853a38c220b12900c55924014e863af939fa3ae4e7638d939b915a20529ccc81109f94e5e12d80cb26f94e560b4815d00614e4e0b681caa60b097c9825333a666199a983c56b260e06ca9bdc76926f54e468f0856aa71f1bec21c84fea71b0fc43de81b2a71709442969304a7131c2c28c5387894e14629c2c18709994e0e0c6836aa70303ac9be537f809203729bed1d726a2043a9bdd35526f34ce433353598c461d6c29781d50dea10e438d935909fd4dde38d93758f8e235a9b9c1db0df60ec298fd31f021d4dc60ed84fea6df08cc12081c6a6db06341b6536b80d649329b4d3170ad14d9e11083b0a6cb4d448eb53638ebe475a9b0c5b505014d7e0f18516a6bb176c219535b83aa149c37a84fea6b3204446a466b84c205b410f46658cd61cbc332535784a615a29aac25126a71da48eb53518f5e206a167c25f0ed6475c40a87e9059e0b442349304a69f156425391da8a8b1514998534d8ed6475a9a5c04523cd496692c81fca6931dec3d98156a60b1dac9825347839606341d253458f5a04429a1c8af0cd14d060e981fca65b1dac996533f8166038a99ec1fd24b215a299dc7010a2d4ce640e88b8a66f09ac2b852bf808a4afa99ac26b11954cce45b856aa66309942b847bd8f7a206a997d291012d4cb61c991c6a657150c10f53298ad222de44588b6a64f21243d35325824a026a991c64905c54c862e892b8a63f1eb43e1531d90b2209a98dc045009e072a98cc24103994c5e38d9315915a2212982d30523ad4c4e1f893059036222c2b452e590521f32964c7e70f9d4afe2d891e6a577060c0d752938106031c08951e384ba032c8f18568a523019c034824aa50f1e243e65241a48207f293cc22d112d1ec608786670f6222e293ac01f012549ae2d592faa4d3146c260526184c24c12925c6f510e948fe0768110a47b01148f6522f915e199a912c809075d47fe15683b0a03f052434c8324970309dc9644ab184e24afa470c3f72495237e13b92ba91bb09cc93a440d87ee103246dc40324d120b613a882c91b300dc93548d38b4e48f2468c5a7244923361ef922e9197155497248c788c24a4a461c467252122fe01c901e914b1bfc45248b595622e02459c3df24f110461fb8410911b0fdc9304881807e4a1a43ac54f247d207e1fc91fe8f0f00fc3c346f180821bc2170c3e505c10ade13882b6857309c415c42b584e20ad2223c3fb088d15a62a6856888430fe4210442787f2109a1aac3e306a90a4e1378292852309bc14842e387ca0b8a221c3fb08850b7e1f282de862309cc18843f187be0fc21f7c3df07dd0fb61ef83ec89470ff4251442387f2108a212c3f9084910a61fc8428893f0ff424f44a187fa128227dc54f09f513fe2a784fe88eb154c23a4791903e1e4240ec81f1039201e40f88068fdb207c3f647b1903e1ec2116c88d04591f1644687c4908f2234423484f911a213a408c88d10e91ebe44687ae8f7b22343de40139022004a3d2c8110f491e76408879c8ff720443fd478991021e2243fc88110fd216e440885a915f22d4459484d916a21323f9c8b50fe51fae45a87ea8ffb231c3fe4863918e218a456c8d311a121c64698870908b234c422480b91a6202a3f4c8d30fd1225646d88948f1b236c3c6486f91b621ba42fc8db10bd212646d88489013) (ReplayFast.packedGroup 6 0x16b471254ab807e23043db945782b238660f680e298af3094706868b06520fdc2c8858318ae37b470c8e252956531435488bb10a61294277923b1c0e1824a2b54ab9c32389461294ab1b6616442c18e0d0d160ca41fb94c30d52531638794b4a98722ec0248c571bda1d2411e94570c12381c05994830a2a519610c80e2a8af071413787d10b86387c33d863a9c333864a5594569c333864a2bc33f1b6538662c88c251c1a1a2c194945711821aa43878e18a8af1a2ca2b4e1987ce1c546f4cde91c314fce61283e707d24fcc1f383d1043a12faa2bc85b1052129490e84ef08b248ec7034f5187ce0fa419e945686730ce4a324ed987ce0fa41a093f29b5b36b42d185ab1d9a37ec8ba8d889b5b3b642d28e2b1b5a45d47a854c1834e384aa5fc019004e037aa5ec01f01bd51e60209478a977006401380dca9731ca431f54b78586009c18f54b58b06164431f4c5787ce0fac62b54b38d0a17caa58c019004e048c06e48d18c0a2342a57c4f1088952b69038424a5531b6c2f64d378b6e45c2165c2cb007200d46c442cb9a9a00f469b41c5838a4aa416554ab825e04c46f98c251c1952a63be840ea90b00e4207877d010d0b2e0e294850595522e410840ea90f48cc41952a3855200e441588230f3a47ec0448385254552161f483eb053200541f483eb25c20a6a700c2c5290a0b0a165d48b0596387c2d28dfa8597522c0e282cb07d61a0417b430d8afe162431d430b87ce0fa409e8326859737ec7159487295238047128e1f0b821a3413983f707ce0fa41f5944d1a82017401c82990536007c2c482cb1bda181418587cd1c0e20d41868450a95337cc1f383e907d60a6401083270b160a6aa53c05d0346022262bc0b105950c362378424861718141fb827307ce0fa422c80ab24a620843e8877b061a0c2c62b54a58c3602f4165486590ca225aa45c1c529160fac1f4857f0535528e30287d0a9431b4c65d4147a93e33c40a38adaa93f130c8ea84dd09c22b7aa4ec58908a1522e0e2948b1081526e097832f25e3522497888d8a913168c1979488a933109c2bb84a2a92f109c251949590b220caa49c4df1a4152463b5851d119952363a083e90e9e5232a47c55301ea08b2a46c6e7074d522e1f483eb002a0a62a44c68d1af5521e1f483eb0bb601dc15052a987d20fac95454858b12007c15054838c1e48eaa3ec5af082951ee2d98414a8f30254a3bc01f01b951a69e481faa89f06b40444e578d0a1232728c479241538ee2e084209c6f140491d4e3380da10ca718c0ab0c1211126f4c21d07ad07160e28de89b7319ec31e4d7b8da61a9a6a3c125012930961f383e90293052434c83269547011c42041c5984a45d4a2781c5069236e20e2c1c51ca2395c2d18e5728f638dca278329250638ec01f9477067a38ca0e2cc2507d6071408e82f4838b05346128c751c6251ec71b824307ce08d41f58d47038a068c55d8aa3055e2a4a63ac3e707d651a2612d47b1c6e0f9c3a0874f07d6395ca3e94791af6394437486d518ea30941578e3129030b14161947f8b02005c1414d7ba8f235eca2783491b7200ec72b833d1c6651ec71b8329048608d494191f11c7601142d58d47038a4a240d18a80a8f335eca2783491b7200ec72b833d1c6651ec71b832928f251daa3ecd7b289e0d246dc803b067a38cc72b947b1c6e0ca4a3c947725122d3aa3cce570b5651e2a3dc343289d51e69418e3aa7470f9c1f593a2a8ef1a340979477061e1fe43fb87b71176055c1cb86a6a8ef0dfc1be9472a8eb4bc40ab52898d1a04bca3a830f0ff21fdc3db88bb2512055aa3ac381070651ce0ab92f10d4d51c610b83d0850f16dc143546f8b6a0a1aa36c0a301a951ae3698c4ca8d302c416154678b82017421354618b824a8aa2dc68f026e128aa2ac1a702ad514644d86a6a89f37a4a328e33050a38eca30945107d2395ca2a8db928b600fca278c310d1a0c3c3fc87f70f6e22ec0ab86a7033a0e5c1d18e36a8cb0f9c1f4945786420c7c2c1801923cd513ea27832f1c65515672b83e707d24fcc02794571c66479c19685b11c6e51541d254619cae16aca305463808e47daa30cde9050a38eaa2fc68d0d4d5146a2883eb28bb049417a545b87ce0fa4094812f063e38caa28c3e928a20e8c12183e7046a071c0b683d0a8a35144a2cc7410e9e1baaa28d45107d231341d28e3706fe0e0c5b554579cae0fa402791e70b623944a2a8c4d074a1b5471b54558e82514e3a786e6a8a31d041f4874f289e38cc6f48e57065e0cb46dc8e3724ca51441d2544f87ce0fa4a2754518b621b9aa27c321063e160c00c91e71bd151361f483eb00d60a62a17c4e1285d4df63b4869784b64df2349c6970d25512e37b871a83fb032412781fca89309a40c785710e7613629dcc0f52771511e2339074a88b063c0e35443911620442b4822109fd510612c81af0f76221c2b5543f83d21c2c28a543d8eda1baaa1dc7750dd503e607b80f9006150e62a18775266150de0ef81dd286b02440478030a6a34d441f8543383a61bdc1d754318eba147c2b441878d6a061c1aa542f83061ac42654315a3be00c418a836aa85b1914333542b915e1f0a933cfab034a41ba693cd2724ce305a92cd2590acd50a61c281810d660d52693d2671a4e18a467f5427a84e461c36b91c4a84f1b4c36d918aa84b))) (q (q (ReplayFast.packedGroup 6 0x9c47bc8f7b06ae534418f441d88de004c20e857c830b014c02380511ede19dc098868b082600641fe81850b1616ec96494b91f1919de029804700a23dbc098868b002e005433b8f8d1126216c3c584a5094613bc26184531f0a3e1c71584c508de5352449c053008e19dc7c685a700a23dbc098868b0066005c00a83fd1182234c35386a91f123e1c34f8f8b11263e144e184a3030a13142e78f829387118430180a510ae216441e8e2b08de270c3c287cd083b16ec20e94d2912704c4345845108a613bc29a84a510ba1ee490d815709c632dc31180c919b6122452e467780a6011c0288f6f02621a2c2098033002e19dc7c2845309de129442e87b9243607d47c4853b0c7d19de029804700a23dbc01994df0cee3e2234fc5a31af519de20994b8854317449e64065808e014c028806502623dba032c04700a601447b794e3054216243458413008e014c0198065065e35146a08f85030a537c42e88531f121ee445d81571f0e069ca448f7f1f1619dc2d394e11f1919de2c486a70d9617e2078c2e524990196029804700ca03c415085890bfe1a2c20980510066006400a83fd1f1a3e147be8611014a3dec0c2885d10aa215c42d87b90fce004c434883d083e3e247c394e50cee1f3434f8f7f0662515234fc5910bfe0cdc192832307560d5c15c828d1ef119de7c387290c1618346a08d450b2216242d18f8b112613bc34f81a71efe0cdc93683230be60d6c33b469f82ae054c34f81ed09d215742a448939f0e35046a285ff088e11bc33c94dd091a3dfc0e58535034e2b4220fc0a508be52ba0c2c04700a6005425194e51f0d03c61388f8d0c223dea032c2a10b22162402380530032005424a806501e23e147bd8f7d08c20ecc1938f87243253944ef40f18b4e17fc34583fd01e206143e840f180ca00cc2c8804700a600643d98f7b1efa0ecc1928329066e055c0788f7e830b00cc15085890d16011c029801507fa214c25184c3086606143bd80a51f09061620f8f8280cb00cc2d385ff0d160ff413882cd030a01943e84185859a028c13880330b4e16442ff868b008e014c00c80151efa224c94e83ab064a0ca419b81851efd0196051827124064a7403282b4854316442ff868b008e014c0288033003200541fe860f0c36539c15082ff1ede3e347bd81310b4e0b3413880a311264a7415a83ab064a0cdc7bf818500ca1f420c2c053008e01447b780330f66055c078c1a71f0d01961fe88530ef61294251818501e20a3420f88a710160192150c015003200cc0288053008e539c30d860f0b1217fc34583fd1ede3e347bd8f7d0262169c16682710146224c15a82d71f0e5394251885d10b21fec009857d061e0a341a682a11ef1539626184c529c9224e2c485ff07fa1f943f1885b0f12224c25184c3083e5392a73d4e729d33df41978f6ea9cf0ca430d860f0b22162434583fd064a0c8c1d58f6f1f1a3dec098833104e2028c9f98f7f0fca0d5c42d87891ef2128c03184c329cb10cc7c154e3808e014c7c754e18e525372a6fc0a5026207d422f84f102b21ecc9048853088a15e425254dd8cf218dc2c4860d0c1649b496d54db8b9e10c2a6cc5910591535e42987b2a9ab10bc7c152c98b4e0ca41978f7d064a0eac1d98f7b04e24b22a69c4311f0553461d583b31efa0cbc18847f990b61fe2a67d495093d53361d982c8a9931ca4a6454cb8e021442a64c6110c7d531e308863aa98b1a0431d54c38d46188c2f454c18c36114aa55c3290d4d38ae05286031c554b2630292c927e5520e1d583b327e63deaa2bc5c100ba10929f9c605059a4a729e6c357053d4e062e19400a5ff17042f647d58faa1dfa97cd495094138ae23084429c4b0d5c1914e0d90ba381e3dc81569be7119c92944db8d8e136a6f6c5810afe11e4218801f08a137a612893cc9b5b048c0704d75826e1a3c2524c71834a022262fc81d1191315e44d88a88f9f0c443fd87ce984720741f847498eca0fc20d5c30b1be637ec0d58df71aea0f9c3a48c2328e236ca611c749025e315c4608e2b0d1a0cbc6114c578f6e38ac1f3878703da0f423a4c3e706520d146d98e2b025e00fc3468c2311821edc0ac81ed0e920f5a611c5ab007e0f9c354870f07ae07b497f81589573209c2074a4b88f202cc280844e8e9338ac34685ab007e0ca438792f90d51017e13780a700be004a0d5c1ab0b5638aa0d5cdf30e9235d46d98dad157207141a783710e8208d41f4874f1c56315c70684b31c261bac2b886d7035a06ac62f8c711a821dac1f48c5f07d6308c6ba811f2702292a62bc68d038a0d3c09b8c569b5b0f9c1949470957336cc0e2834f06e21d041f4874f1c56384c37586d7189a05cc55c4c57861e1fdc45d86a70dae384a3a4cdf3038a0d3c097803f065653040ab87b30fee0c3c3468e2a86173d447158f511aea0c2c63a8dec861730947a88e0d0d1636b46ba93f3065237ec62b830b1b660f9c1f48327003204a4013803f005e09ec3a48de91c4a520c27784a510ba1ee4a2b4de9984a3d44706868b1b5a35d49f983291bf6315c1858db307ce0fa419380190252009ca5586a90e1e234c6f447499c1a1a2ca5586a70d960ab41fb81c504de1d243a98e070c1253142be94c30b76170c30e92db1c3d531601f87b528ad530e1fb81c504de209c2be921d0b76170c22c859d1c3e) (ReplayFast.packedGroup 6 0x103406e4419829a234a003d4eb048a08dc0038de1092e3c8c79a8419038d125e0048ed1007e53d441587b90ab2155c20292631d1a53f47aa441988322b6a003d4f11e1a2b9c30180091da21164a7a8821241211142d483fb29d62b6c0b9817109663c8c79a8499092e13147118ef3000e00e43e88d690b765426036926ea9eb2b9c0048ed10b5253c47868d2588b21022004c0091e463d54573861f29e23c3456d87470e7e15543a685571e6a1b9ca7a84b71e8a1cac27887151a4a137469154f580123c8c469d4eb15b6091411b8f35038e10662628f4f1de500265738f550b4e0ffca788f0d0c060feca758adb048a156411b855724c612d47468de104e61a34097832f09623d140e3845d11a63d3c45d88c11de648243e887b7083200240ab4f4f8ab2156c4ef4ae7a9ea369c7a785550aae54247a28ae7043254063948548a46748cc4134ae79eaa54247a295011da216aca7a8da71e9e15642ab8de115ce542c202926325ea3a32a85d5091e8a540425e4ae786522b9aa80cf4f096e5402a84d4f51b4e3d3ca848ed10b664852a84c51b29ea369c7a794f11e1a53ac20384572a1205cc57355099da23d542ac85571bc212fc01f921d080a498c4158e8d0f7253f6097832f02ad53d67a794fd29ea3d12a82c45b24a553d6a7a8f5529e23c3405294eb15b61cfc3a6855702e605c425b84b31da23c8c79a86e708b600f42d592531042388c24c8cfb0aaa155c26e8cf69c47156c2ac8adb098a3bcc9778e5304de53c478683fb0ef6015c937857f23ce388aa7acf550ab2155c6f0803b2a0a54242029263096253d47468ed1025e381c90e55099eaa3784a82803b1e4604c4a808ed1243a20ac3dc815706524d847115501a9d6091411b9500aa0b53c478694eb048a08dc22d8ed12a0316cc55181c6a9fb53f401d803d1bc2540476854fd9eaa53ac2ac855729fa5404a828f232a0f04fc0b984af0b064ed471155058a36540e24a84b8aa0353c4786845f15b612d479184f10e7e15543a685571e6a1b9c67b855709ba33eaa7ecde129fa3b44a7fd2831c4553f60fa94f11e1a117c440921d1d1a20aca7987b91e4604c40a954f1a9e253f479148d1859a2342a7ec5590aae156c227844d004e53ee2c884ae9c0f381c415440d82161032a7cc5570ab602f430d8454a9e32b6c79a84c529e23bcaa7ac5590aae498c2598e8d065e3782924c5550aae2bac21c924895d715542ad8aeaa9d715542ad94f5091a53ac24754f781de03cc3bd4aed91361a8a575caeb09ba2bb2a7acadb0e7e15543a68f350dce527aa79c5590aae5342a78c5590aae156c216842f0b12007c22a546f87660f429e1c46524a5492657a84dd15ed30b62ab8af70a420f3c53b4aef8a3e14745724ae7a8de388a56dcadb185a091411b93c3185a2bbc7558ed10a3615542ab85490e1e1ca49248f0d0aaa15642ad8f4f08b233c46738ae71b4e5386091848ea76f19742464ae788b216a430183f7007a230c41588250f4a4914573862aa493155c2ad925f089a482c2278f831b4e17fc2c48e6f003e3d3c93782cd1de60fe42d494e32492230a755c245046e12dc0e44ae7814a19145734d1d81ea4eda686c5590aae1554689855b1a1a33c492f94e095df091411b8c2d15de0722628c5590aae33bc28f8cf495df3d140b6817315de31443a3873f1a393146a7885590aae53ca577c1731d5615542ac8aef18a13476395935d1c452bbe39f85550ab21d343778d1d071e2eca573caef0ece03441298ae70ad153ce68c8521168553c62ac85570a3e14b459f54ef86860f6aa76c4e7238f21a44114c2da686539ca7583710d0215642ad8ce70aaa33c47a7812305e6300c6d38c91185a0b343b591c7275b03d432493aca9d753ac78686811e9e11840918da6a9d7155c2ad844d089e538c2c0801710823b42a73c5550ab6123aa72c21901c1538e2ab855b24be3e0c6d384671e9d4d0e2aa855b09194c469a183f095df1d9c9888ae7916e19a256dc5591532156c2ac8ae70aae2bbc56d94e529c610e46d38f4f1e1a0b349058e6ea6874d0c40c54e38ab61564573855715de3e0ca7154e58ab61564573855715de497ca71cadb29c310e478654df84be1dac37a851f116653769cd8718a59300542bf8840a01f1b2c2aa855909c6403a69dd4dd1b3e369c2d28db10da634ec194945525924beaa2ac5590aae1a243458d9927a304fc2574d3b87ee51544e188a3105222fc69d93d11af153766cf8da70b4a35cc01f840f104647ec6d886d313865156a2a8d87290635e2a6ac5e90cba18e2a69c357074553462029262a95f0d3418754838b6a51861a18280a8ab0aa46bc8d3b27b70114959539f9b224bbc6bf535d8b6a4ed2964c03f1af235cc94ec5b524e70d249da4f838aae156c6a0c60f0899277e036842e938716942ac855b28c2364497791e51afd15163b8854492ff1d7c37a939e912701dc9ae47fb8ee61bba3c5c76f12fd19de097868d065e055c9398310883b4f6c2f541858b4a019636d82a50bd9014e023805300a23dbca7180650cee53a419481310d16104c00b8495097606147c2845309de14f429d84a510ba1f9c1ea94830c7e3e320c2c04700a601447b7867706623dfca74832902621a2c2098033003200541fe80a5030a217442b88590ff620f4a5c8f8d0b4e180c715841d04de)) (q (ReplayFast.packedGroup 6 0x372c6e7845b007a169427a855b0ab24bbc6dd86cf24a6208c8fd843d0e1e11dc6f285611bce17b43698dd888ef20949228821241220a46e5845b0b4a156c2ac92ef1b7609bc1fd86cf0c0638ac31587cd0df2181a21ecdcf08b600f400185a524a6208c8fd8821241220a46e581f309ea156c2ac92ef1b7609bc05283fb0d9e34ac2a5843d0f9a110c37c86af1bca15842f685eb0ec2191423b46af9b9e13d42ad85591b964bbc6dd826f00061b3c22d803d0b4a494c41483fb0f9a1be42ad85591b964bbc6dd826f0d9e116c01e85a524a620a41fd87cd104248240528443104a491441191fb0c0e18ac2f4869b1bcd181e2ad85591b964bbc6dd86cf1a56152c32f866108ee0a941538dc31b6e34fc1a19251050111de41191fb104247a42f686af112e213c23b80f301ea0a422b0c2a50ac110f622d803d00061694929882b0f4a13d405285550aae180c303843d0a92146c2aa855b03da03446758ced04ba4da227acdcb0006091439f85550ab208dc3a685571bb23d3c0e38de70dce1b4c6908d1709be2bda0f9c0c1046e08fc0f98ddd1b9e087c27a46cf8ab2156c2e185c11b764bbc6e545619b86520c6db44f588be379c001873f0aaa1d346ec86e70da61b3c59c85211a010c0e598852119b907ce416830309ea07cc22f84b50e7e1d3437385610aaa156436791d51a0205b42908b388d9f155c67d456188be155c78d84f119f507ce416830309ea117c25a80030ab2155c2af85610da61b3c78d84f110a207cc677856b0aae07cc1b888870f762bac95d8adc95d7155c3a3873f02da2cd42968cfd0e564a7470b41f383e6096459a816d15b921462aa855719ed15862aa85571e823ca42788cf70ab2155c26e8cee8abf157c36a86d31d49157e7a086db1d6513d60018f150abe13d43698f048abf1cfc3a686e689eb3c142aa85590aae335c66e8ccf283a14840b68b3089e715642ad85c30b8239149778ee08993214423a44998932106c3bd44c781da09749c8811088e715642ad85c30b82107e71f92ef1d710c0e41680030e7e1d34373841f1d7e3b7476386d3060611cc71f84c71c7e3b1c12285550ab21d342ab8d171a42285425c84df24c62bdc73f836f038231bc1a78e96898f170c13786d30b460fec2788ec31cde2bac3448583098d11ce76e8ec70da6168c1fd85590aae156c9778eb90b8211cc2788ec3080a498c7378e7f15d61a242c18273098f1f4445d86a706524d2c6ff4473848a15542ac874d0aae345c6908a150972137c9318e6f15ee162c0e0836b257111c62aa85590a96155c2ad84708607000c76e8ec70da602941fd8d330e9a1cfc37385550ab2152c2ab855b1aa200d41818e3f25de3ae4238ccc519ba335c667847308e215842af84f509e61324263927886073b1c76e86d30b4615642ab826f0b860a9c02d85ed113a22848f4877b11364e0425c840524c639bc73f868906061a9a20fc74d0e7e1b9c41680031a1e107c36a86d31d4a47cc70b441f807a16949e1882323f62cf420f4d118ab2156c72592ef1dd5343e0018d0f0b8617044514d0f80063d0401e85a52786208c8fd874d0e7e1b9c20f86db1d6612e4737858324ca38ba59ec5a50aee170c2e088a3007a15642ad93c3104e226c3518715167a4bbc77b929d1c092cf672a929d1bd5228e2ac855b1cb64bbc77d441f88ca00f42d283f70ab2155c4518f151e824f0c4109209083e12e420292631d2209cc3e88cfb15d715542ac855b087a3444687852109be2cf40b68aea9cdf15642ab93d0883f15642ab85790d12107c9e88f28914700f42d293c3104e226c45184b89c4704f419248a38b4a15642ab813f095e1a242c885830d461a9c387871506524ed42d294d51c5120b600185590aae3c247a580a50b46388c4518ecb1cde3c7c2029263027e3a2c79784af0d1a1b4c2c192fb065220b470e4e6f9e1202940018f4b1c46228ca814d65809e47b2451c0031e96168c39f874d096a3c7c3738f2f0da637841fd85550ab2155c2ad8cf3098a3bbc9778f4f1c9e3594137805b054e17b444e88a30ef61e6c24c9493011133ce2ac85570ab6345c687843919e5388e6f08001000a00f401a8ecb1aca12d47a78f1f1e5e3bbc34584c5292d37862ac855b0b86170472792ef1ddd369e30886389ad322dc3334d0d89c217b2573d1fb0bd12b6e2ab855b24bd234e10b817c8833047c049400980c6172421240038006234c6b4841929fe3b444698d6900720024a718f0d08b6369c22b8f451eaa16ac00185550aae12cc10c8f351e461524345870f081e209c44d86a309c2138c68648d3a9fe3b4400494e31e1a156c2aa845b1b4e1e1608f848e892f21643c244199e6a06946f0440d829a12f2005cb770dc1002600480030aaa156479a84e109c633c2004c003033a1cfc2aa85590e9a3cd437391d4800f086c1ed4003a9e23c34573860300123b4422c80071e8a002c79184f100063d5434584a5001e001422292210821000e22c860310ae216441e8827088a000c208400b95ce53c478680091da211642ac8557080a498c746800b1bc200fc097841110561ee40ab832f1ea9002e2ac85572a0e53aa003c0071e4612cc24b8de0800f53c47868007015639bc13c80a51b4e027c0058ae700123b442d4845929d62b6c20c8de102da05c479a84c51de610040b0806d1ad2) (q (ReplayFast.packedGroup 6 0x50a495e44738b82170c2ee88a309e611cc6798c7e89e733ec2e085c311461b4c4e1874d0bba1cfc37384f30ac205cc25b8aee89e733ec2e085c311461b4c4e1874d0bba1cfc37384f30b7605342b98d1709622bbe2ab8af70aaa2bec6f08c2d15dd345e1228237038e0e6c7a792b91c8515ce67d85c10b86228c36985730aee1a9c46087b7167a04c40ab862f007616dc8b8873699f713cc2e085c30b76345c0d28cfb13de34ce7a78e4300d64f3268bc5c30b82177445189c309e60d142b04cfb8b82170c45186d30ae615dc35388bb0fee16ec0d289ef1e9e390c74192b9025e52ba679c6d30ae615dc97e44f38bba13cc63fc3410c5d13ce2e185c111a6344436d874d0bba1cfc37782450ab208dc2ab855b029a069c0e4892309e604c40978b3d24c62bce74192ef1c6913ce1228237029a07242e085c31a22234c0d3874d0bba1cfc37786db0aaa156457985570ae615dc2ad949f249213cc92f8737114600ec62bd4751af52cf62ac855b1c924bbc77249ef8ab2156c6aa92ef1a95270e2e085c30e7e1d342ee86e728d63442469c5590ab63a6c9778e388e6f15642ad939e8df347a43c946cf87660b12330c13d0c630124469462f8ab2156c37c4621842e21422efc1c1023a4b4a2b0cdb706830d042b085bf80960f822b0c00307f60d0439f874d0dd2379c6e186d50aae156c92f8dcf258a37949418dc708b232ea1fdc3fb06830d040698d7323e6000c2b08dab0b4212cc6cc83fd1b0e16fc6bf826f0b860a946d886d528aa12dc6c689c3113a1f4421e86031b0653e46ca45bf9b0e12cc6cc80030e7e15643a6855b25de36443748db10daa33cc6cf45619a7612dc6c6443d84e21684a51434199da0d021fdc34904fd0d061a080d300061d1c39f85590aae156c6b986cf1bca377402585a11bce1cac38a925f1b9e0fec301845d13da27bc67e84f11ba6498c6df868d0afa226c8e78dc307c30d0c8f6434181a64a749628d7283e705e407040d383e63e0c0698dd901a636dc21e81f300061d1c39f874d1bce1b9c36983411bba1cac23487151a110d066f386d329f236f430282710d9e168420183410962374c1fe868b0fa222eca558284868315642ab8dc7097a0fdc4619263104215846df40d3887a07cca7c800301a637c41a08e1d07c237fc25a8e111c2e38bc2d086d30d16234462b8b0e87c335447174341a9f237c430282cd0146168425b8dff007a119c67d40d3800610f42d081f329f2155c2ad8d3f0c6212cc59e834101a6398c2398ec304e20b3430283fd11222ac441782d7089e113400f858924de3ae42628781249a38fa069c00303e610f469f863106822cf406994f907c239d22bcc6210bd10f862d0803d08ce494c413889b0aaa155c36986a30e1e086c2a440d3800610f42d0803d08ce07cc69f863124a62094922882b0f4a208490183f70682146c39f854b0e9a155c13880a3059a18142ef93f301a62384a36862f0fa21b9c1f083ab18fe074c127865f0cc216fc0fd87c70e6d0d0625985a129f215e43448d17007a119c9298821240634cc345868f1d2239d409e834127e60eac1924d338b4200f423394f91cce028c1668cfb91c21c3c67d4b3d89662cf478d868b1e81345e2598d171d852cf676394f91cd60fdc2d082710c0a230c41087d1144b170c2e08d108c6334fc00194f91a6618c4731803d1cda11a42d09253104e226c5128e75161f1c543514a258d1239bc733868b144918c669f800329f218c43448e6f1ab228965878f4a8c6334cc69f80030b421d1c39f874d0e561b9c3188dbb167a3782318c605059a09c42d084731d963b742348715144a18c26ddc3f70c0a09c46dd4d598c0a09c42d08d5907ee35446f08f1f0d1636ee97288c29ab3181416682710b423b0c2398d591d9534ce69f8d329ab30ff423487150d1618c2699d4f9000634cc3698e6b1d8e3cbc6a8c3f711a2491c4614d339e96000ca7c8b0e8bbf181413885a107ee494c41088250fa249142ef862e961f11a42d08edd1cea00f492982cd0c0a20ac47087a528da07b4587443d800610f42d18f58887b000c0f98de51c5234cc79394f91ce210f42ab855b089a17fc2c08d3f1dae00f4a4583fd04e21f4434794111d1d34fe1a482849a67013c25a8e6f1dae3cec34485830b4a00f47ac86d325f634ae19491e6887b15642ad85c30b8210f2690c02702f9345e3458edc961f15542ab8527161e3052687c13d02f933ee2aa85570a9207b406ad25327be0352573cae7104533ce2628cce99d748247154b399e9e3812576c5c300b60a9c1484aeb896e37fa303c82710da4a7a21ecef725de39520f9cb39087a07cc6768e2883e710f40f984b703e610f400185a119d612cc2aa855719da37fc708821b0a921c3c3038e2f104e2bac3458aec99db013c6374ceb896e00f40198dff18df0d248f64b39887a07cc2aa855704365402575c6d31c2d21461a283da905b184416446078aaa156ca828607024a123a37cc5c30b821abe6f592ef1c09181e77f8ebf1ab20ff445f447784be1dac1f8922925cd10f60f98dcf08ee10f22b0c2730fa21a346f344779bb211dc6e3800308b615843698de68ac3371c01e80030b4a494c41191fb0d9e15542ad84f5a76e17a223bc0030e7e1d346f38dd90dce1b4c2588cf3098a374a21ec43d1b8e4a0c6db443d8006) (ReplayFast.packedGroup 6 0x4b4e22c8410a57704c4251529383320db2782cf0518254a268dd903308b646a27a0c1451e811be637c8aeca4f309444595275a38240ac23391a0a4df21c440a422383aa4f949fc420187660d2a0ffc1ff044208020dac4a7287d06c60da82230361498e3b291daa49f2b141c88caca4930e64562524780e60a7a5bfca8b171e0df45bf51db84ae4e32871d0e320860cbc8584ef7815e3bda8ead0dd1fc6116c87451cf868648f28dec625193546e63128627197940e60f483c6a06f01dc9264ef380e63bca807c6250c4e2eba7aacec3266203823e9c05b0ef917ae2e18aed0fa617aa7a7d4e91f1d3d1612b8c5f87e2317c3704e8d8e8a1cf47464f41876a0c9279dc4e319c13cd600b801f01313c9e3ac8f238d66060493c4f1b8ec60964271856a9e1b0054a3b4227844e2f7c1b98bec95332a6c26e8a989e0b138c2708c109dff425c81c832f210d304e54f8c1909be304a77bc20701b53bce1ae829e9d37097c74d4eef815e081c0714eeb902e3b9640081869dc3005c93a4ed187720b221bcc2571da1089e1bc838b17ad06be0d7822703ed3b462718e9a9d8f04f41914ec3843a038275cc13902f93a6e3b58e91a7664c3a746c5410e553a0e36a91c29ceb050c257400b801615aa3bec0390ef939c603694da8efb021c3be888c96ef2ddc2b54e6f905235ca736ce6b21aa11847ea4e6b88ce11647ec4e678162037a731d1ad237a116c81b4e558072016c729caed1c9f1be40434bab96b22eac3148bc49c931a349354e4585ae2bb2721c06d086138fe346812f0621107620e92529c7304bc4694e35803e0b1a6f2c33125113786127929295630b3455848e18b522382587c5a7161d237ea2688de91bb0cbc46e48db87d6236a692c5a91a4934462e58d1098ff051463f485f89ba217a6e9c03d2a09373e2d293008f170f9c3c541858b8606126e5c03d2785371e1f2948e9b7f03d49dd4dbd83b64e3a15ac2cd056936ee15393809b3f09449b14d9984d2495a461c3f7118522fe1fb88be9b2301148f843fb829a0fea6c1c55723b501860308e529aff0f4c6bdc3db03c20f1a6b9c5a511190ad60518605056935662d5840e9aab14042294d4b8d8e4fc269fc5cb0b9a1d52078c5d101e134ee29e84a71a67078c28a4d2f80ea10ba68bc2390462087a688c60b0b5a167267dc5d30861333e038824a98ff08fc11e8c578d260c92616c55b01fa092a514c257035d245e13b84010bb6039248ac915122e167250ec25104b6095c51449cb89ba272a504ca0909be2872466c76b11992cf605d850908a52bde05882c895e71cf43a2872a95df1db43734ae584a607ea512c251268127be12880c701da4c7c9a049cb8ec646e2469c68d061d217e3b1825910be50ba451c32f1be91b6628f8ae48bbf214c25144f5898a516a238c52b0a4233ba20cc04100d61062030ce4b083e17740308e3f08e215642ab855b01a615846bf84b515b6392472284c5197e332421c8cb280c3177445185dd11a6169420f8d2f07f20cac2aa85590a96156c20788211056209c411920710a61ee444d886d23f627bc51285df1c92131425089cb197e332c21394f700c213d40a9929f0db207541298aaf8f1a4faa2efc5590aae101493185de944b15642ab8131025e3924a688e3489eb0cac2aa855b201e13d24f7c51b029a101c26048d3807e228e1a08dea8e6f000420745df9c6a522472d4471829a1cfc2aa8559046e08fc3a685570bba177c72784711c8a2b6c6bf821f03ea2ca45968b2b09ba1b9c18145df883e1cfc2ac874d0bba1b9c2ef8ccf096213147244471883e34bc7278e5b0e7e1d342ee86d30dce11c22efce5b0da6392a239c037294d107e20f85a31145107e688841f07fe228c2ef85dd0d5e0d0439b847313de00dc0a682450e7e08dc3a681a50da6071c37388d30652315a469caaf0662270c469441f883e0fdc23989ef117e209c44d85dd0d5e0d040a688a3097a177435783410ab2155c202926315e6522468846af8ab2156c357441f8ab2156c20f4737826204bc39b8b3d0d322bca460c35707491ede09294e68e6f15642ab8129026212bc59e462f842e4dfa239cf4f08e5177e2ac85570d161a3459e926315e511ce70284730afe15ce022828288e71774a848e4300d611cc57994f31a662cf44698e050682011445183310daa15cc9418eb88ae71a2c09885a5007e1a9c46080990f6e493a239d5091c8601ac122874d05fe11cc1b5829e88e7542472192b908e6228c19788a30b46390c34685730fee22ec6bd8d1088e7390c2ee80d30ac2177c39b432b8bba16ec2e185c1144a27bca848e4308e6034c2b087370c5e2bcc19585df11a518be2dd85c30b8228944f78d3315dd11ce2e185c1144a27bc23983290b7618bc9a5858311460cc419788d319f62bca512c473065217042e185bb0bba2894154862f11a60d0463f926f15ee30b47414c7f8682053414285590aae005401091e70b0612bc25e4c2d865e228a195c4730bba0cac63f4aef91a62bbc4514a25944a01ec2e085c3048a1cfc11b874d0bba30b40a681a5038e228c37386d3151933ee7218cf386ae0c8c01093cc985b177463f4af7a4de4f347214af38ab2156c5794aef88e617741988c7e88e717042e184731a21270e1a182848ae70d341ab8e83025e0c3a279c03f081e20843fb812f061e))))) (q (q (q (ReplayFast.packedGroup 6 0x12661fc84988f9f09cc3e7436387d60d8a636c6590ca20bda62dd55f18da316c64c4c6d86f60e546364c5b8706316a62cd56719f60e0c1ca8c589a0b05cc2604cfb98d20dec646447f88fe33ea336c66d2a65304e87882a5211d2a666098f0515312b865708d0494075514abc8a03193155e61ca8399157d55de3b18566a053467c814845b23652b8667f84e315c142462c1946a94130a948484a0387262b8a490ca0314122482501d57712361384501557789c6137448a55758b9616bc2fb55738b3a24144b584df12c942767ea82cd213955c6309844c8133006c0118098aadf2efc5d984e11511196e2e5865a8f7b06cc3de83ecaadb08e428a556b8a6255a643d88248e7b19d439e50a3a14643caaa3c39515f54d06aac95249ad31d9c6b493409f13551c7c445d58baa0a6a99cd3392a194ca626f8c9c99232afc26f8c9098bb31741c08ac28ccf1d9c9948666aacf2e245d0837f16f155465c48ba1072e2a0a9c8d391151a1374543539189c64e42a8fd5512a19308ea8f876904ae308c45c55658d1a00f4935553d8b963a362d885f68e7b1cf4746953caab35504aac91a0aac72f8c4668bf89ed72e244668b9c9ebf3dac1528f5e96f72a145c5837d16f555860b981caaabf2eb45c5837f16f555765a78a7b072e2d6aaadd0cf1f1a0a8c84a4e4f806a393aaacc2cd2a915506aa08f5ca147428c1668fdcaaaf2e2c4668ba8aa830b347bd5525aa823e3239ec73d0e524cdca9e5339a6725492aaad55126a5554e5c68b7d06fe2efaa9ed53d0919554699c951eaa9f068c1a78a7eaa9b16cca35554b80c64a1aaa4cfe1054e3f32aa3d0f7054e424295ec5ab257955165428bad072e2e2aaa1d0e7054e4232aa0d095054e43f2849c39507062f5a7c5c0391c913de68498f8b1ef20a947bf5093aa820aa41519092aa83422415390ccaa7f16a42d290fcaa7b196417b553b868a1302a9cc03924d539561538e54aa6f436c84582a71f0154d634586a8aa67172ca98c5ad0bed54be1ca8c80aa5b2e845ce84dd17314b1e5ab92c7169d54ae5de92c7171d54766408393159553fe886917d054e3e9aa78d51d19754cce5d08b9d09c62a0a8d0d0a7054e42125c0c5a10b524682572c73d0e961baa53ad047034643224f3c03f24d5269e53a89a693371d9c4cd49a7a9fe53c24cdc6272665266612f825715a522de45b899a921b07542908ae4920f26644fb893513ce269c50886b30a4a2e0245bc907072e24323f9c8b70cc90b7e1aa87f305bd54a62718c88aa4f097c914c76b0ad648a49d455258ed2198aa91d33926a5548644d8798aa3f1da4333551d89c62b2aa8dcbf909c62a5253ad4ff04ae094453a51dba3b61c6a9afd4030a91266e4cd892293971d8c26e8b7713954cf611c8241017e477298ac61308f611328ccc53b0e5546560f1866a9883097499e48c798824654463846908ca4662952d31525494cf6064852b2679233e46793a4937f14e49af48038eca26fa3f9c7f3100528de12b824d146d546612f856a8e631dac398400b8ec61ac426e800aaa2f0844136551582d64ad2973c06325cd544e0208094aa2310ac03c41af849a05440d7413f827e12e2483c90d06fe241a4dfc7591955266e4df837d1335543e8c3900108ce45b2a86c76907e1542e29d8ac093a3138c4e8550788b641da35ac5510d695416825832f2179540e3b18765194d317e3b28c5e9e8b1d947a254ff84be094c12c8a6ca9fb352ca0f54f5804e0c92927d24f187d50962e9842ca83f507ca1253f1a88e4fc2a78cac3049a2c72a75c9d913a613744e654e989ba3212a73c52f0a4e33daa71c25128da4f240fb54d58c261142057c0af015a092aa57c145076a0c7aa55c615058d529e05c824aa94710141ff84b8a85350a425e549f802e0b1a4c6c39709c614ac23b48cf919e512a4afc01f086124364868385131923b6476838511c925764af895d0b39525e2e585f6a8db09441f8431787360c5a5c0c5531b7a1beca364753871231323a8c7530e8a1d443a5864d170209e413d948aa9270dac1b481952499522ea45836ea91f08e4909548b84720f1aa3bc04902f951d63058638a8db21c444c53e3a866074c9f1546b8c1618eaa2ad17f22d2119c7fe544d89ae134c0cb8430a88f101420084d2a85309ec20286990b39241648189050b3925c64b789710b3925ae4b4896b0b3950760c6839f25550c5e18b9382a8230cbc85b53f98df6076c27e53f18c821362254c4a925293f1e83e94471f8d158e3ae8562944b0334512531383c6087a36fc69d0ec61b7a398c25f2625158e29485628dbf158c4438885118a22b436f873125494fae234900c9b7f02d4163484b9b7a212c6df53758dea075438c91dba6ea07ea38bc18323b51bde46288ad0ded0de61cb83788def1a7438b46b58dee1ad29e8c5b723594f3606681510a5607fa9e1c53f26bd4eee3b1856aa76f032458553b3862648b29cfc19906dd4e6e39e874b0dcd4b6696c8568900f412440390fea723137c5db47178e2e1cc436f4807865e42ea35ac3e30d6a201c0c3538f845e145279dcf3b19b54e362968476a703150426053138a564c4a266c6b109994d8e3b3856aa6831d9c2b153318a6e145a98fc80106a94bf6459939b27f14bee2718c8ca5df1acc1c286e0a2f345e48018ff508b23fe2973c5c90851) (ReplayFast.packedGroup 6 0x9bc41092030fa2170c79891751b36028c15a828d007a1dea7c1c6050b52101c1fb81c504de3b64612830b1baa3c5c01e80a3118604c434588210ef6480c3e8828d056910f678b868b087a3cc42d88e12887b16a41fb81c50b8610f441084089ea315649de43278d260c9a7a5c0cd1bd12a9655288b28dc313046aa84bc844b1a2c098947282270bac926410d821a089408944f98ec2205c40c88c5115e13e43704f4987c606043c84f2f846a090c0e34f1f8ebe07542938de89e1303b49be4ed38ad24f3c27f4ecd8b4a521271ac29b0532162471a4ecb859a44a275dc2c3016a529a75ac6bd0ddd3aa6754875315c53aa61c5839715553a4e09b95b89cf7183c2294e5f8b2a161c31f4dfba7be034267cc62519f136262d485a50b5647126a6c395249134a657e83931959307e60f8c1d0c5234a25bac58f0b0e17d25b1c57f086517ce2c485810be52d8613c957e8fab352c67d8f04866b0e2c34e83348673427486e43018faa0a42165cdfb07d61d047a88e7b038a0b2c749834f06020f9c1f4874f1d522d7c5ba8b4d055e397c9d18ed30dd2362462d42cb86860fa41d183a5033a1b2c0e283eb05ea0bdc9088281247a47b413f8ecd0afe167c6a682cb002a122415392b108623ad2180cebb06020ce473d430187d60c04a2e8d4c860307141f383eb06023b2c5b14b5f8d0a0bda180cb611d7607141f5830105ee1a1476682a706862d7a5b0c1c507d20fac5b08ecb854e0bdc3428ecc9d7707141f483eb1d263d4473d834f16c23aa60e282a3054a35346c88ecc9d1709bc02d81a32691387623c8e709b130f9c9538c751d7611846c44ddd88f21142519c25704b628ca2f6c18d07d21d542f6936c98ff06341f486c71e0a1d542f6c36f07360f0c63f430f8b860d3c15285ed113a47a43fb8293001a0c3a6d1c04f23e10d1eaff83471c3a0fec2604adb84e2028c3bd43479c3a4844aff8ecb1c3a58041a38f0915b6368c7c18f4908ce3a2c1a48ddc868f57fc765960106523874b018da308b63a2c6ee83471e963aa42d595f71ba6209c44d86a70dae3cba745c3291c3a3c7c7a585ab2bee4874410882b104e1fdc3dc889b02ae1a9c19e83431d163aa41c288d2ac0745d470e56019c3a16c4aff8ecb007a45c46d1554b84de552aaffd2831c3957ce2ac855b2be557f62c095fb802e2102afcc4c528cd0be609282f89e3f04c40978f1eabef1a343458f1f9d1653cc78f46f78ebe0e2c45988170dee205285fd03d217e485c85a44a58d161292afac269039121c635d84d290c321c4430525984a64962af9c5cf0859572602095c8abe3063caf7c261038d4f969f28718abdb235c40e91d6abd71944a4b539da73a0fc2af4c23b0a314e260f49388abcf12cc77e55e5894e33da6e5c5ab1b955256a4a8422ab9b16acae655e385ca33ea299c44103ea20fc43e8532ab8f571c24f55e1894e33a2aefc03d0882488492955dd8aa6153c0558609088d56ee21f95bb2b95576e3b99592abb31dd4ac955d7816647e2aeac86d1141574e79284b31bc518be059862eaba302cc06f44418aa6153c22055cf89663c6298ed31d081d5736207931d093f1a2c2a78551093d572e2a7854d2b95572605980308823153c2a8868b2b921042ae5c7150a61572698e849eab7b15442a681a509ce56f4ae3c85310cd57164368832887f154c2a78603087d570e0d284e69c77154c2a88e3aab8321b42734441814a1102adfc1f50a6556f62a7855102621282addd20910f10ade11884d483af017421140a9a40602a415b81d70ef556e6347830eab6f023c9554087806a021aa00c4790bb54a8e2e1805b10424a8c8f49400ab6b1dd496047f581ea1fd2ad9c04500d6025aad8c3e90d7a1d52a60c0bd2981176e03b85daab5f17c42f7859cab5b006c01480dea76f032c9db45db8bb610c2ad5ca6101062b6226cc6c309b14ffe1dd93feab53410419790aeab4f1a4c19055a59602020c53746918d2a1a443aa55a38b662102ad0c3432421567e2e8829eab3b2b2c52a808317294c8e38183c682cb05940bb92ec9d4b03d49914ea39d4a3a8c125559b8f8220541f64e918ed2097c74855998d721adc2ce535184b64d42acbc3a10bf556561cf936cab271aec373559184b6020c9a8d351022113360c184e10999563e3a18aee912b1db439544f98e6a19a21f2c64907ca153c40b881b1026218c6e3889509f2132aac6c729043d562e1f483a7116a37da046c6bb09b1022e0468001011556265f1839517f9561e21694252b0b175c3aa5583a51e087aac0c7750ae105760b4815d07d64bb412581df272955fe13b82f0aafb4a9c178557b903a0fba9d5d3ab06dd55e612d91d68feb19249dc87f505c5559e9a8810ea6cb4d9408954dd8c8a056aa0ac06d012d503e3af94dd28294eb630b844c909f17c42f780e485c306341d44221855e1da4323822105c20894114940e84431fc43f7880b10260ec411093528feb213c3fa5379a75a4ea20adc76926f20fba0aac15b000a0552aafc5cf0bed55362d685890c1a49b42fa5545826204bc8a14ab787260dec55b55338ece1d7465755038cde5532401c763100528de12a8a36a7a31d84a8153318e024cc29e1c5b527a1232e13488caa52700e46ac43178d820c5a81bc701278512a635f84a89e0b1b1c9494cfb8bb640da264c5530991)) (q (ReplayFast.packedGroup 6 0x451c13880a30c0a1dfc44886890af617146a584ae8b8b450c26d849b093a33222bdc50122861a2c8a6431188c2119c029914108de1fd490583108af3014c23382d705ca0c4615a911e8257119c0299149025644142e88685062217da212c46108ce014c8a0801f017a493488f82d70569105e30b850708a504ae029846708c24504095847d0af60464248412b80a6119c20b905b08d2451c23091410af244fc2e480630b8a11bc095911f0c3602f4a608d5509de55148a19145098a4be421442f9817a186c163412b88ce014c8a4868508ce014c2e2846f0af244fc03185c902561f9441a84248257119c0298469228e105c82d803b0af244fc2e2846f014611848a0847b05120ab417882f9059a4fcc15a82d902550be603185c907f209bc3bf882f084904ae23d95450a020be4aa2812908de018c2e482cb1cfe3e6409584930aba15b48a28691034a12bc21284c3025b5704419412b88de018c2e4803b021604ac06794ad0f3d04ae095812d1cf239f40f887cb1016229c5fb45c580a6119c2bc913f00c617241fc826f082e416c01d8e7908c24504905911f059a028c30291450af6124408581251f32069404287930f2e480c90380a90ef61e8415a84250256033c16c82db03e213222bdc05308ce1a148a4457980a6119c8a482cb1cfe11a48a38461228211e4a6d801f00ea113c284824b0ade395a293c0b708fa113a20bc46700a6105c8a444278d0a17ea20bc46700a60b2c73f8469228e11848a084171f32010c29391ef0b02109a293c05308ce11848a082cb1cfe11a48a38589084f2cf40928685092615bc997441788ce014c2349147096611848a08427082e44fc23c85cf085a513435d94b2882f11a42338053228e12cc8a684272286451420b84c5215e013c8a291e724ca05cc89781ad0dae2b3c4388ad6884f119c02983118b6242ba029c4690622109c02992832079109e20a84b70b5e458a188c52700a611a418885a120ca12c4833906300224182188c5a1096e12d48b2915d22ae004626285c107f21b4c3458311002200342138833240e20bc44d889d112215e4351452780a6118423485270186417425b914e8a4f454c25b905e818737b423c8841002a005ca4e843080a71184029801701864a0c42090b31bda42c2061c053002e47f406143118d1617042d384c50da6128c42a885323f622eca6140c38a4e169c18884b107f2014c23090b5216e42cc098868b098a030c05e84a31efa426442c946304e218142be85c12175149e18884b100a645848ad80c31f460f7600f801724450c46234831080a711a402984b106234a0c85c405380a64a0c85a405380a64a0c85b405380a60c442c0858908c2149c420801501864544218847922a9030e0d2813107fa00ec02e84c507ba15ec2bb8427106e1ee43ce801302a6030c042452780a604c4188803b08c21a2c29392830b890f760d281310076017426284a307ba21722e2d0b32162186c84c8271014610f2293c5810b124a0c42090b3002a11e4218443d87fa0174262801310ba128a029c4690622160421e84b115463e6c0298840887b2a8c7cf4311a5060c44234846108791286342849289330174262849886234a0c188884100a6128423090b31bba42c2250c13108c2017485990b708a6114426284ef08de1266a4a84a0862316dc2308469062210f621e90b4862316bc2db814d08c21254859845308a237b4277846f217642dc85890b5217e1704262831110a910f685c8d5521650f763dc879d02a6032404243ada40e515a188c82f08410a3e35e95948447096c063936483b3149c111405f83b2017c16582851c2507667098243048e1d0411a823d07d21d3c1a483431d46072437588b480bf07141218247046a08f41fb805f1e6e384c9d18e69051e00f405183ad1baa0f7419481d91d0a04bc1a18ea31d160c420ecc3ad03b10f7602f8f37051e03041d683e7046a08f41e8958d07a50eb602f8f37253a384a188d3db1ab90a3e02f8f371c264b146cd41d9984a101c25e405f9e7a16a41fb83e707d20fac02f8e69294a3c04301845918ea366c01e88c3014a2084415882724121ee444d84451c5611bc0ec8dd5051e0ca419794b71d090a3e4298603038a09bc69a83dd051a3a146128f170d1604c4251953509ee12643e886a702ae1ac426687130b8a2192146c7f704de1a3409787d10ef60a3c46941d9838a09bc69a83dd1c26013c76c8e850d1a1f442e485c30b8e17147738f311ce2357402d8013026e076414686a70d521d6438887152732225a146c5b11a55017e02f843d1e2e0a34233845908c6366c7808f2b06170124059946480bf18142d48d35038a0f746ea830b1186017c7098f831d090c2e6ea86050b52101c1fb8d35038a0f746cd81ab0616012c742868d025e0cbc02f921d08b2118c6a88f011e2e0c443d9878703da4cfa188c26f0fee214c3e895b9062235d4a2d85c90b8e0eb49b888612709017e197812f0d1a00fc1fb826f104220ac41387f70fa21ee402f889b11a60c442e2878702ae1a9c35481d3075a09347934d518d1a012c30285a907ee0714137845908c63c0479580b30a02113c23c8ee70b921f443d98e190f0d10f61f38e13087a366c1a49470887b35442598f2a851b384c7c18e850d1a125409b843d051a230c8b88d9a851b18142d483f7038a) (q (ReplayFast.packedGroup 6 0x44d435086071ba522de10d92cc8d4f0014194819d0bbf4b34017801d139900161ff8403259a086c4be8e69067e22dc00291551fe6177c8a64005a59a086c4be8e69068a22dc0a685930b1a05cc2c28597122a24c473c833f07fe001485745df88b62782002c5ab1c261a2c353926b117600142ef4e79849a146c1ff840309c6281429a854113c2280450681d50dea1d648ed93750c3e1b5c8bc48b7a59a086c4be8e6902e60d1419f8cc90802101426d88b7215939a6017801d02fa34ac4c1497d9c320cfc4be4e318d7a50ea70cc4011c2613148584e13880a42d26f4d40d286527660638de893a708fc3aa49cd843605f24a3c68105f9244635e836888ef506c23b919308c240322cdd0290b36464c22f900c883704dc20588212412214c3bd84430836516a23bc45908ed166e22b8465203911de233901c881b16142c6840d0b3611dc8f78911128e445415189d321e124464a382a9054e4434709908e88ef251c23b8f931f6e0a947c38e131f4d103620692eb1f0d11de2c2858d23dd1036200840509b6273423b83ff25d63864718839b073a26d448889d904ae060c3b283f1102e1eec2068a289c63432470cc9470b0a163415491ef21e1384e2c292652599274e2c283ff080a45f493284bc88ef25f423b89b5070e251a23bc40507fe12f425c89b50a3611dc4e9821b0a820f6a06dc21701b537762d5948493371d0c39c86ea89e313c4718402b805600742f046478c8e266a6eac25d021d366e12e8d5da81215a26aac35f053d354620084050aa2154c4898d0d13e134d669a8a1f0ece288269ac7610ec6286a695c401080a34360c784d499931aeca234c758ee2232a618c6590802100c0838482984b041c8fa4acf873e4f4a558c2612825234e73691d4913b09849894891873a4eca432c019002e082c0f5471d8e461c743aa48619896138c55448358bae1b1c71947e583a614ac06692588fc3094c29092d88f9714b412993688f433f6401e90d48f3f175c35d8e328f3756a486f47978c1618343aa479387222daa3c4c6bd28791dfe5629329194d1d06a9f90dd0b42436a34dd0f10daa43d2344ce83238118b6130815d0391171e1f580ff0176092a2e2d3912add15ee2a48501097915e601f925281ef03f407b8450883b00f42d285c3083913ae86686d321a1130e80f922c893b063c24dc6bb09ad11fe12985210ad110a62e8831087070e0c618442584ba4eea188c18d248d0c3e346832d061d0b6e5a88a4501062a52095c6c7273d04a68c58ecb2009031638483c680cb170c032406380b6018a054d4cf28cd021e2d8926480c70a8ca27405388ce014c234914708c2450409585a100c602f488f8271059a181404380a90ade04a489f83f9024e123c249846f0cba03147cc94571062481c4179245113a224431685e90d364532062c46700a602a409384612282018c05e911f059a031413082d9a76e2912094c56f08f2049c24740a980a6119c230914100c602dc05d801f059639fc2349147049602a489f847908fe04a421884d10b12113428387550ada1a1c24640a980a6119c188910508523e64230914100c602ec05b82cb1cfe092c0bf9145017a447c0958e7901521b4c8a640a987f20a9c02d80350c0a0b3413885a125624bfc0d4889d2406481c05482b528ae0b6416d84c88623014c233812b08523e64230914100c602ec05b82cb1cfe092c00b90af06220aa489792e11de50c46029846708523e642309141280244fc02e9145025600d404385a106221f943f088350f3647eca338d0d01110c462338053025611848a08063017a447c2148f99280244fc02e83f9051200d405d80b7059639fc12580870c0a09c4013801f013e16841888579084a515c5cb82990b1620dc417844b033212bc00985c5112110a6029846708c2450403180bb059639fc00b8125265d04a623c8d2e818b3cd403140878b8617048829401227d018e029846700c63e640958087220a0a9c230914108d2451c24d911f059a2d42031c05308ce11a48a3846122820494031844f0a6a123a031c46700a60494230914108d2451c0958087220a126c88f80a30b8609bc2378479227e018c094857b103e11842338053228211a48a385090472450c0439105227e018c1fc812b0936447c30280a30b8609bc2d0882f1122451426a84c51992296424e80c50efd04a61fc85011aaa1644259905b007610a4433881f106e004c09484af098645148a686d309d6067404d442987f2481c3bd84290252130c257457b80a6119c043910508c2450423c913f00c611f4237812508d2451c095849b223e028c137809b07f20b2c73f921f20b600ecaa2877f105e207a24dc5a10c3639446aa913f22864514008914c810f014c23384612282500489f828908d2451c20b812b059639fc2bd8589256e2cf4228856d0d0e11bc23e84930216049c092824b239a3e6402e9457093620dc3f2879d0af2021c14c82a906ba44ba2bdc12b00a6119c2309141280244fc144857b0fca126c7cc81252b6642ba24dc8350b820fe42d0846908ce014c8a38461228200d402e945728ce11bc3fa920b089e447c280827101462ac48a1849b0f1115ee144846108ce014c8a08579249a0a6c9b5805700423e64188857b05f2447a2bdc05308ce11848a09401227e04aca2b882f006a17041fc85a108d2) (ReplayFast.packedGroup 6 0x14b440793e31116069c26447a1854e423a3c8c2e505ed1e3610c80b326fd1c6666f94e716591c264498705906a4db2350cc4b119a30e231bc047012d17f629688cc8bbf001438287092b5d10f62e4954a826f3f8c85490e121da00d405181370879165e1298251049e294a2c9c27b04f21c2c1e3458d820e03f417a40258ed24c4200ec5ad0c6d0016012801d244600122c2c7ed111d159e065810e8a331db437444fbaa823e3217dc77305f513263ae8566892f459c7ff440d83aa14947a544059cc640948cd84612029100e07693968803095ca8643ff82a224321fac5a51b9e170497243d58a8e12fa1a9c39724c507f62d19487103d00ae1c683991899001620694a3005600120ecc23903910016975800481e713b48e3840a805f151c31f4005938e001401785850b2618ec00289c70d0200ba009c7670c8a004a017c3ff08021014079802f03b211840fe900a81e7100420280f31196116c81384c5203107f6262900683b30ffc2008403080a2012017c46708b200ba079c3ff080210148ce84c5231d03be22d918e805f10042018405202e131480d4005800a271a009c8b7112d001620081d9288e1d2c201840509aa090424182390e86146401783e302fe34ac66484db000a146c1fa83ff01de03cc69a83d5092e07b4126854903fa287c50a89fd08fe10e444187a110de004a0fec24d03da100c202851907ea0ffc2718a1113ee286c0ea84390c8a1e84009890710ee0f2c3e393fd130d03ce0fe854103b2001407780f30802101426a817f005e332428d84c909f609341f183f507fe100c21c87a1002621dc40e858d070a0d4a2c6ca2726b22882079c401288e1d2c201840509aa090424182390e86146469589191226247c9ac8541124903be20081d9288e1d2c201840509aa090424182390e86146401783e302fe34ac66484db000a146c2c680ef0916165c48c891311ca093c079459783b2100420284d501de122c002858d005e0f8c0bf8d2b1992136c28d824d099203cc27dc401080a135411c8403288e1d0c28c89ce81e70ffc20184390f4203ca264c401288e1d2c201840509aa090424189c881e707542a783f5002621dc40e879101da23f4476835281df00140ec858d0802511c3a58403080a1354120848304721d0c28c802f07c605fc6958cc90a360fd41ff8497049a03bc50f8a1513fa10e43d0801310de220c49d856881df05fc1ff840309c628444fb84390f4207542a7824d07c60fd4009887310ee21343c893b901da25e417988f880270754139887509f61ccc09b945b0992217407780f30025125e13983f507fe100c48e89231232244c6a8876304a6075421c847f0f42220c437878d09f603bc0798137092e516a2c6c1fd07ab1004a23874b0806101426a8241090608e43a18519005e34ac664851b07aa247448089231232244c3b185470872249437a9443103626d412f837f07e10f5620283ff07aa138c49a821b09790f5620094470e96100c20284d50482120c11c87430a3234ac66484db0a36287c49c8a1513fa09642a385df144e220c447886f103a36f44d689b507922a920fec543125907664bb81fd141653ac50687590a360ffc20184050a8614d449889e114021bd40ea83d511ea093c06481d927ca187c36b869d097a45e41a2898287ab2784506848b140e4d6424389f083fb25dc506851b07aa28142a185351262278450085fd03aa27c421c93592496281c43b848b0f8e07f447a43d5800a25dc28d85970b0a164c1ff858d080a26d41ea8929097a24c40a681730e3224543e08815265a252a1eac9b504be283417f851b07fe10144c183d514021a84196832f097a22cc10d881b12621f1448646a19402283435094df25d20dcc4c949778a360ffc20285470a8214ec25e8931140a28040a6825303aa4b6449dc76b136924a60bc92cc919710042018405236213148d748b7911611fa2fecc31090e12144bb88f50bfa281a402d191098a46323ffc51b2609181ea3495788bbf09642a39431144d0d4e3a489b4866b10e4925402f8802101426d898e800b0014194802f1a56177a017d2cd043624b400283530652007410d802f02fa053428d89b507161d9412883f1102e206c3fe87c5066a07ec38c84dd116e0f5450b4353800a0ca428d802f003a100c202860706e24b340a6821b02fa26d41a9839f12721ffc40d87c525ba07ec4d6938914291ffe987927928da287c513875711950d4e194801d043600bc0be89b5029a0dc428d835312620944acd87198806101496e81fb13464e245004353936a146c20184050e320d4c494825107da206c3e292dd03f6262c9c489948e3326d428d88050ffe1f14409930f116e1c640fd893b12671d7c1f748b78a361c9c465853b126a28440fdc25103aa07ea38cc9b507aa280450b899506a61ffc409930f24f228442a189328d4f1bd43af871887ab100c20293890a7a0f52350c5970b0a164c2c689151402283437a940e8c0f00141948597005e22dc30383230d42282c3c483da8d43165c194802f064a0ecc1d583290d420ffc20090d3213e3f5c91890e10e520f6a350c5850b260ffc20284c521ae3f6c8509231297243b2303ce1907fe100c303872911a62782303c0051416164c2c686a70b0a165c48a92e913260ffc2008403080a28344da8373227a44bc7f791332262)))) (q (q (ReplayFast.packedGroup 6 0x24b401482d706e21d441cf82f705ea256c4b780f50eca0f4449383ef0b26094440d89671116122c4b482e30a4255da47ac92d04ee09ec014828b12ae04ac4b289391206060c16b8371073a0bdc17a895b12de23d412b83530d620a9c62f493984f609dc1cd92d4926f3f341669084925b24b449ac02905ae2d7a47ac48b11e91f3e097868d0f9d24ae01482d704f609dc2c7827912551d4601482d705ea00a416b875101ea0bda498d1a11ef51d46002802905ae0bdc2cc827b0b0e09dc1d183a907a20f6c35e875106de09143c5492d80520b5c17a812300520b5c17b827504ee09e449695590d025492496c02905ae51723dec2570f7924ae1b3949304721d0c1e3492982560e9a205c03d081524960e28e1f054a37da491c23d13a5241e2c18906866b148c19a492188b6577a48fc2a325452476380919892371daca8c4919831656da48ac25f1465244e35b8aee921b1daca99490b800a0b5c01492ec92130f8c79149078b1650a2479c3971e8903d609188f301ea09d413b82791cbe1a14092934091e7258407a88f312e614a4982895a91e7122c4b44351a63e205a07ac02906a203d415787f085c7001413d8277025625944b485990b0e16542c7957309ba23ca07ac8e70912122c13d83cd005209dc4ce89a5133e097c32480f505c60a2c4c4812b134248a426f84dd12120a3c4d547f18b32161c2ca858f12b90d4601482d705ea0f341e780290916122448383510fe2256c9bc89628fe30f342458489079e241c4858351805226944dd89f5070e34743f887ef1016204c1a883ed0e5a4d9a485c489136200a49d482cf10261fbc68e89dc920f00a44c2897b26f22602480c6bb15dd23fe243896285c74ea492d82e291fb1af457748fb90360fb247cc777113d23ce147897091cf00a416b82f490ef078c29e866a8f633a94244896286a309ec13b91d707de4ea412b8371129e23cc48d40db85ae0bda014c351005226ec4ba87b105e656b443b8351005209dc4ba87b105e6253c34280db004609d413c801b012e556243bc351005209dc4ba87b105e6253c3428681004609d400d80972a491ec606d835112ea21dc01489f504f609dc50c864505fa0494091894f0f62095c48d88e702b60dc4479c37b25aa265a473c02906a2286431389e48f631da41a8897510ee00a44fa864501b609d413b827926a6555440c9559115e23ca06dc35112d200a647c897501b603ec5b0864302460494179802912da256c3b3825f27524c14aaa8819115e19a42ee88e708d22582014c9b112ea036c07d8b61024604941798587005251ac3d8402992ea036c9d48819115e4c143b588f901f62d843218123024a0bcc43b88fb0cd200a42ca845113d214742958529142624dc81b8a2291f709d42c3827704f21774153955928d6425247cc97501b603ec5b0864305e6254449e894304be5554313894891ef0a8c84748f58b3209ec2c3859504ee163c09588f507360e7449048f584f609dc09585990b0e16542c792d512222482474c18f0119036e17e88e91286008c13a827704f2006c342868112b6036c04995252b5a556206dc27704f225d432982f1048208cc4ad86810d0a250c13a8029003623d4a9281c701b6556247ac0230036025a474c8e905f923ce2ee866891d34ea440d87af260a1dac12f897504ee09e432986810d0a0bc407395ad11d2044447988f491d3008c00d88e911d623cc04b87b091eb24f49cb894891e701ec13a827704f25524a9284692ab22582478d32307a123be076935091971914a8f48b782f2087a3e4c257072600923d8c27504f213ea1efc27b04ee09e411c823b27550d464ba887704ee09e44e288cb0f62194c17880e7047623c42ca802908a20d44ad6802300360f7c4ad894301961a1404b88e687bf1654014845104b60f7c49e80cb2782043c4a987a70f5a4cc44248819129a10e4abc872f08e90f7ead680230036025c2cc82750b0e165413b858f04f21a0434288b686a309ec13b827911e6258c4db825b0196159c1ef93c10f4e1eb44ff880910324cc499189f3133e153c0ed86fb2af21f241d7876507da0d444fd837112222642473c27504ee238eaa48f5c8f63232c2ca8877005211442c395ad0c761ec447188e50a8a239c47a8927019623ba47ac8770192093c477896312ce19140768439264d239e47588e7019a23be3138877204623d421c88f3136e096c477937c91eb21dc4f988f71e1226e2472c7710a6e1c0439548e38ee21654014845104f609e447d89f912da227c9d78937045e4cc499189bd142626a429289ee8f6321dc47a887711ca23e447180cb20461ec44ff8f0913811ec606588770eb623f44db864501da1ec49f3892a91fb4f0412d88ef81ce55543218b608f63191407684391e121ec44dc8255137e14e447e890a91c723cc47788ff0c8a4dec93e955511ce23dc12b89bf0a72238c47ec739258123e6472887711d6258c4b9875b285a22e440e957912b523d647d89f9137a25b451188ed81da4f02465c2f30246232a472c6270c4625ca465c5950b0e18ec2c781250bee251413a85990b0e165413b858f04f222dea92955912b9225e1c9959090ef041c32c8b608363054404181b090e714ac982459383d2164a426c65705e1207e3ba86e6900b010ca0a47ed84ca4caa3e3c005109e4a2a264c24d2866) (ReplayFast.packedGroup 6 0x1b641a383fb0d1e086c2598329010e384470b86211af213d425b8dff0b5600f44bc898f083e38124bcc01527d113d604386d9068e12cc70881c11a8a25e46ff92931042214c27a898292f31b6425b83468c431b641a380870c4206740e08aeb1a8a1b641a384b31c22086c01c9293104220ac429879d09ea1abc702805b131e021400f810b26fd188636c83470436188471484b31c22155c2ad9477096e00846ff898f1c0a13d442c88271a4a497c705468f9d66021c717441fa63a13d21fdc18507f6107c6fc46218db20d1c2aa85572a01107e36c834700060fec4ad832b096609cc7088e2f07fa1a3c70b86d30c421c3c39486a31c5222ec4bc87d0830b061420f899f865248424cac0152499107e0c2832900060fec1a08331050a3b746e7882b0f3a48f41b88995083e35ba48fc91f117d06161b88185070e0e3c3a6873f0dd632321bbce11098a1aba0c2c3770db20d1c71781850d5e12cc70883710e7e15643a68e170dd6131436b8bb6830b06141bbce2f066236da0c2c3710e9a1cfc70b86eb06e21d34122828906da1b641a384b3030a384471786d706ee091411b855b033a07347388e05133b1e04ae2929e93231ca46dc418593220ca400186db029a034c36c834709660dc43a6824505120db411b8e111af237d40248219027a343c191819d039a3aac2c58dff2a12061470295d5253d265ea0f8ea288e70cbc97a430f8daa0c3a20fc2a9006e0224239841e932b3acc4ca8de6870b487441087f7025e0e124cac1a31add0e163468e390b5648744b48827070a51424c9c6790bf5263e2ac855b131d26461968e2e931f173c21a498b93160e341c38abc93172a0c1c48b8892af09241228237047e255a4c4ccdf12da2b624c3c08707f518862b080d30c4126163c08983abe638123c0c4c50f011c66a1187189303070404d497d8aae15644ae94d11c2125ee26e8cd08c4318846bc49758d161a344ba8e1092f3180c3028e0b29f237c24bad4f31be925b626f8cd092d3487401f8e0692af3a8c6b081a31bb11e161538d448e8f0d249da85b107f51b664ab86d90aaa32da36cc9690f0a255c2ab89750e8e1b644b7839312d91d1e4ba878512ae0f3c3a389779d52326455f839118751d1e28d897506e24d0c3a3873f0e9a25e439549758f0a25d41e789570aae314436c84df12ed25d63c2934312ae146c2aa85590aae25d40a3897b18a2137c36c497b8e8e1cfc3a68aef0cf21caa4bac51b12ea385a4bcc67b0dd125de74d896e883f016c20f4975846e08fc908827f07f6087a3c2c78512d125ce08e8971808252f404b47858a3608fc335816d0f0925be649851f19351e161228555046e156c3c281c692db2ebc28f8ba692d7007c04b496992d2255c592496992ae155c2908cb492cf060ca2046d98db22b724b2c9611676147c59a49639d1e0cbc7ac49618a4214b467e495d9b6e228e4518e2e92b316442c1863a92af4d0c2ad855712ae11342aa868129c225624abc68112ad1afe02e86be92b7168c717495792ae25644ad895d1e22115c76b495d88c6117475f495b8b0248524acc9591b56117c788495988d211746ca49578b02155c2ad925f089e57ec4ab8ed708d236324abc46308ca36aa421c36d06de0e6c19244ff83aa10e42358843109221bc23a873309fd255602093d892a714a4466495199f6352a35fc4c5034a04c42738867240e214ca4c4105820204140b041938d7e064c26a494f818e502a170c2e106dd253616691008c0f096c0ea86068e2f138438b494b84c219ac0b681d89293129c26a494381b6071a49ec075199d24ee3b3935692730324920492d818e1a5a495c64d043d1cbe087872f277e1e9a493d34724c1191632286272aa924161cd93d29207035c06c80da91ff1d7c31492fc91eb129ca01853b291d23ae03686368d7f134c6a586bf06450036000800d02ad213e11f8c7e8fdf14d42b8823128051ec62e885f68ea300dc63845d38ba65612316c3870e610016002862c8d2b0014ae44165800a0592326c00527891906002884e8b3b0014acc415d800a05722c9c0052679163e0028d10899b0014a1a43e5800a50da07cc00501f10c56002831486a700149ca4161800a0582171c0050c9907f6002927081cb001407240f5800a477a06dc00523b90266002864080630014018407f800a1672011c6950a0612ba00dc02905ae0bd400d892d00460dec4ad4023925a026401482d705ee256c07a892704a20fb440987ef0f61006e04c892d04f6008c13b801b12ae01fc4aa82e312564b54481838d01b61d44475809303f901fe496827704f6255c095896500520b5c482894312de036c03f82f483fb020c7c8407f925a0e641f2895909c21ac40c18329013200a413d827504ee03d447a892712b61c3c12681d30eca23cc1a983ef00fe205c40d9087212e218c6e3868d03fa13321f2c4e10d62060c01482d70b32161c2ca858f07920f2c2c9892712e6259c17a895b049a367c3ac938d07ca23fc4b549058b32161c2ca858f12ae24e448248f581ea0f5a06dc0db0051026649d8029051624b42c3858f129224ec014828b125a24f449d827504ee026447a8f78929317e44ab894384f609dc1ce8910927b24e44ab493b80520a2c496827b04ea09dc4ab812b12ca0b8c96a8911120625bc01584e121911d4607a83d085c7)) (q (ReplayFast.packedGroup 6 0x193412549b58242045412549b19fc616847f049ad84c6078410f49ab81ca1caa08dc0db0235089e1138bcf17a20dfc62649a987ce0f2c1dd87790aad21864308c4c91574fbc4be487f90fe22aa4d2c09909a9268eae284e4934321b427240b7817602dc2ac499f89be2a0a4cec4f7064517e69b6828f0b9a17e245bc3d3116e0f5a22ac50f08a9265e339949688ab185c22a45df87ce177c1a7498f868e12ea4c3c1250c6d26167e990cb03ea40fa4c1cfd721c20b3484f4981a14a3f7c16690f892fb2ff45fa84dd17f125d6296851f165525960f381e50061258e5e98c391892308461b934d1895134626893d6914701240db81bd015e228c06e82030949257605d845292b70fa40c6824a92af0e7c3c4495584c613d249ec15f02de242a497c26701f6092a383c4490e0e57a424148df87365452460c679114b16b4aaf48a391ce02bc024835301b920a63b885370ae11fd60c781c88fc3242c17842f985ca0be2039c07300de092a3e3c5a3081d1ede2d191e48f2f0efc125478b8b564c023c3c32f1c711e163c392851ab113c622b84f082ef02640bb8d168f0302e412547558e9a2fec5f8862317fd1d368dc8cb90c52338a357c24b0c9a1aba39fc73f0e8f1d1c0d681a5207d1d1e7bf81a71edd1cfe53a8f868e3b0dd45b48c4d06fe2daa001c00312791b6600189548ba7000c2e946d180061f1a366c0032b4d1abe0018eb88b8f000c2e3469380061e5a348c00315611a3e001871c800b000c002466180063aea193c003064d17b600185ec8c57000c62b415d80060572057c003015d188600186908c07000cac3456180064cba2afc0032a99156e00195b08ab3000c90f4557800634fa2aac0032515152e001878a89ef000c34944f58006504a0a1c00302850d8e0018362894b000c94844738006229220fc003256d106e00188de87f7000c93641fd800607f21bbc003241904e60018138869f000c3aa424b8006092a1a3c0030d2239d21a0c00304063ae2195c003127a10c2150cb4712c9092601d903e848b1694207423f823e539211bc1251301061614587f480071edc001413587424c92009c58b0b0617da001c0130006385a099c1d50fc102262c185f480271cfc3a680890dce004a069cc8509be2af2009c013048a15542ac8237283e071c0b98c471896137462640898aaa156c72b40618b5611ca001c0610006022412482450e7e15542ac8237047e1d3437589968007034c0448061000616c4099813524e6255a09ac1330e9a018406980890026091409a836d1c960a8c53f8a7d067a0d3c743413580c2022406980030b621d3439f86eb25ad04ce09980610112034c00185b10e9a1cfc37585550ab21b5c2e282a325ae396a099c5590aaa02243a680610e7e1baca0f80d301121d34030873f0dd6004c626834902662a3415180030b624b5c7254133835a255a001c74d0e7e1bac00183410552157c0d18a8c81a70224030873f0aaa15643a686eb283e3582044c061048a08dc0e640618686261c1228237038e568403086cb07510186009873f0e9a1b9c6264013802601844c38329048a1cfc11b874d2b42473c37381c7075101860308e170266022406980571c5e38146a286af1b6e00dc0d295f300060cac4ad82a70da64aba069c1330ab2156c2178e04811304cc04483fb06521b641a3814d043625e46fa8e050cc2034a099ce17030a1b641a38e2f12ea384426281331bfe04d44198859094604c425b8db6826b385c0c28e1107f637d4044801306521e04a698dea8267385c0308d45030a384426283fb1bea38bc4ba808900260ca436c83472526208490388530f0257e495d8deb000636dc150821b12f1022670b8061030a1b641a38245046e06740e384b7011238bc7088dff1a8a16ac01c840f104220ac413920710a61e74436878102650226122823700c2071c36c8347096e067470b81851c5e38446ff8d450d5e00e4949805b104220ac903879d01121e144c2800281a735e44c780d280c301840c28135097a518c2b0413580260fec19486d9068e086c02181c11a1e37d2030c185029a0184a3184bc80c31cfc3a686e71146004c19481351182018209ac73f0e9a1b9c0018013065238bc70b86d3075206740c28e111c2e267459c41339a5a1a2c36c854b0d5e0ddc02e929f0946108c27380850da204cc09a80ed04ba2aba0c2c6d9068e1254259897c802706146fc899f030a0ca400982811bf1004e3a6873f0dd2061475983fb1cee106c6fc86d9068e1ca4757870f0b02000c2ab855929a23a841a085b71d2e107c0094435804e0b22009c1310b460cac34583fd1a6215542a585570ab6113474f860308b24874410882510a61f4492284a513b624bc4f589e30c5613dc3668012883f1b642a383468837160436c8347083616d42db841f043a06146c38e971d5e3acc00185a306561d3439f86e90aae15641fd8e7729a23a8434583fd0ab611348bc8e9f1ba6180c41487cd13da1a744f5441f8aae1b641a385550a91106e0c28df887f70fec19781851d660fec0a682ff12ba473c1fd832f1ade00dc19782ff04e60ca42ac85570ab60a1413f94831dba36c44b183f708ce51841f0857f0b02160c00a80170032115425784351e2a3ca477d80a50c06106a1fdc2ff030a0fec6e1895d2b4215821fdc18507f61d1c6fc43fb830a) (q (ReplayFast.packedGroup 6 0xf246c687db283e11da1e2c3c5290115ee0be857b166a0d0c1d24b73879215225b4ccdf2a4e323a59ac125039629f6027817323d915ee53e817d0d0a0bcc091848b09120e9c2bd4797850247b42c0801708a11c66226947f089d15ee45a928310962cd438c879706920f2426083cb0af52cd6941828123da160400b804f09821b8428d91791a55212e891917f059a3ff238cc8b525060d2438c950f283e04a426084bd0da6146c253884a94fb05f409282f3247229f41a19561247129f6179817d2472122490592830246122c45a83a70f2f45e468e83490e3349a4695417d824a048c085848909160bcc08c86850cea1a1c0938b3502fa1e5c53e895b073606340ce84fb21464a3c5b985db06be352c9308b69096e26041e888390a961c625b4c74116d20ce25b9d341109e54b25b4c039130601746d54a7da14653f499985db26811e5e3cb8a7c96bf1d0c3014a7da1461f54a0f417d82fa0b1616283e916be0ee45db43c587d20664363824b078a0d3a4c6c12b0bb6352a4afd41f29fa176c09542c587d20b14330861916d105f60be8797a51a256a0bec95f1ac226343cb941f2192280c6a8817c8f2f0fa43cb417d87d243240be873f061f29f4540838b151905f66b08ccf082a04e4028859f0b0205f4163801f07660f349268b730c52445c8e091c3061e457a5b9cb73151e0e445e3498da766507c8648a03079243cc314898d1aa343c41548f86931b0f2c4c6495fa4160fa44af8d510f2f06643cb922c9aa3507c23b8a032191257e905895f058a0b0ca7e8589003e49347bc84771a892cd60938685024a0bcc091848b02162cd46a883a7074a36540b98db12682361a6d8c29b25920a626cac33909f600e43a083a7033a0e946ca93410532015c6d5d4a9010936561a28d87a88a35bea9690a29aab2ea4a938b8a9aa304940918c7106ea35441c1c71d189a0e541c14d5198e2558445a4c71a19e3f4c166909a966b049c3438685024a0bcc2458c71074a249438e8d51166a54b48644d518e3a0e9499990c898e3049c34386750d0a046409282f30246122c2448c709a7f2e245ca8b9d0e622c0259ac127024a495a492cf79124a355470083c5166931c69058d51074e34fc6b78ccf18e20f9c6b0c2c52bfa0b0a638cb5f18e20d3a667c57f0b12333a638cc711ac135be2c88583199d34fe1d3834516be34fc797834516be0d3c6b785890d860b141e583c91b1a107c6c395249b1b32dc65e8b250a5a35e26c3c62908ee33944bd8cde9af332dc9828c809adf2d7c1a78d610772480431086c89ac30b143308591031e1b2269fcd3f17122e743ff872a9aa32d7c9058d511aaa35846b78051039535be42081730b021b3c1a54d559ef224946aa4d6198b245e45ca4d5196be22d46a88f792b16355620f829a9aa3482c9998d4522f2354400b82c307962e8c314917e9aa302744204d45950a2ea45d6837917150dae19e834306d534fe62c8d3597122e545d18953173934c60cc86c706260dba011c023097931e614a803092bf0b14161858912bd30ae56195291951212e63c8c2b19ae212c6624d2d95b22af45378f1f15a134ae65b88cd25f62afa68ecc811d3632da503c24104660722500ca07140134461198241020607340e48043012d343e05c8ed0999f527c4204cc98c3a01fa655d22707ad311e1ed8c4707ad155e2ab85f6993f02e41644c998b5a18ea63fc0b30905188631084bc98e30ee490086c898bf18446d3859d0e4a1baa62bc4572369314618983d69893173c26c416782ce00c2432c59d0dcd142e1de850b10c9311e19b83c696bf18645af4c37849630c60a0899c97a31c2c81c46d980823bdc36c4bcf815e038a4f7c01f13dd2ede1258b6986c20d3a5b0c01501bd2d7e1dd82c4968f0f1c1eb4b3b991e30e434e8c8c9673247422944c38986486236ad02b0daa40ba3ccc0030865003601b808b0f321ed40068157025e04c4aa28ecd22b12cd6039829895d7098c10f4ab18e860edc1b74a058e422812557c76f155e1c7c20d4aaf8ca60b5c01483eb0c661dbc31a871f0d831b041a74aa58e7a0f5a53fd0d1215a0cbc81f4a7582c2071a519c36d06de0cdc1d445198d7a0e7428c4a278eda156a4e9d1ed050200544e94a23a96251da510c39b270526365848b93151e2f1c5e0898d175d287e20f829e94370d7c1a741938f2a064a27fc52509fd285650a8caa94333d44361807e942f411ca0890f4942b2b2426f8c9e9427012c7334a1184b228b2506c2c913e716244f94a0b93923dd40d38fb88d13509c3444a07a0123d6c0d38f68940b1c9c1a74a01a0123d8a4ffcffd0da640024fed50720f527ee7e18fc908b23f12362c5d308611b0636286c100fd27e616b802907d60aec1dc80db049527de30b834e93eb080495349f38b221b224f8c61100fd27be013819a93d70b5c01483eb059202644f549ed87720f42416c3b9017220b24f5c3b90495034e0698c8893d31c7c392834e93cb1cf4a3a44d180ea13424f1c47924b927862ce86e893bb03340658a3893b7031c58d468f8da6449231fc6930d1e18fa4e9c57f053d273e2ec8d54939b07f431c49c9835a068c83e43158d8e066405783148413084c104824a938f098490049c58b662a8a0fec59d03f927062d9863a937f070c0dd80ae937b070c4ddc1bb049526e605780de936f) (ReplayFast.packedGroup 6 0x1bde12b86f692a30c441338073125e4932481c0bb089d23c606b80d900611ed65f7852917c91e8e1ed895507a51e866a5809e8c930e4c1bd8a9089170e1c1ca8c4c82eb3a6c60c416382c605d4018416f9f0e1e84878415f82de057c0184489980e549c5f2409f952a2fe426f8bf4801b00345a886490d0a049c092848b013e003437686d109120634955448989120552368d25712f91926342848b013e00345a886ed083e18761628154899b23c41ed4489a1262fb41bd8bde883f107c5f68393153d107e1ca839915250f165ab8b53258e14a42958b5d079e2bfa1bec64d12c90b16a8d8bfc85872d3c53d837d16990716144829b0357071420f409f8586027c3b7800d09160b141338681024a06ac1e8870306e22f3439541ab86e20d141d081aa858b122c04f8371001a12243408685058a0ea41d3833712be0552162c37115de2f3496742c3813e0f3c16183a9074a00343f883e91206063413181c7023208144ad42c3813e0f3c245800d0fe2045c1d18125024649841b881b90c91045e1f486bd0da22bba04fc00d0fe20b0c04f83d707ce045c1ed83a110a2099c1b8848b035751144be8154822f099c08b8091186626ea04fc48b013d055630e8bf8819f081c4da409f8586099c16283c5031e027ca22811902d613d41e9409f831e07b4133819d001a1fc408591cf023a045c04780910382240c610892b0e9e0ca426b84b109560b2c0d584cd007a027c06787a30f6a05546d943c58586099c00687f112fa017c481812302320f141e983a5031a13d21e2c371068a4a3c1e2490384ce045c1f289ba858b0b0c1b8800d0fe20e841e982c524c205b44818649979a345a179c5d30f310b161338117037613d2161c2f305860ea41d38345066e192424581190cea049c34382c516ca15241f48951131d2f765ff8be316163c7c5fb464985860ea419b8345074e0dc413183e905e6003424589510246046433a8687078a082c0f1898e878b2f3410f42c3858619240938675023200343f883d70d6a0f9c1ed839d10a21dcc17986e72bb61d0c1e281e91a56263a1e2c3d707ce311c1e2824a935b26b41e946498d0a048c24584890ee60bcc00682c12bb60dc41d18bff068a0f2432495630a36147c2948aeb03c63012161c00d058621441b8848b09822f3628d95628c3b3a6c5f142c384c61a04179800d0912048c08c86750d0a576c3b986e70fe21d0c3a786bd07460d141a183c90b720b0c432861d24ba092c10f89ef0a7a113a35ac7730ce61b8c2ef4649979a303432486b492a3254409546b598362fa45e68b5718222f745f0875f05161ad2601ca971806137c6034b7996f22af41ca8ad69ac3442c1538fa4960b2e8c5ce852d1601102e01e8dfb0815278628e852b160919fe31a86330cfe19ec4f04d2b89161522630cb9307023182510ca89171a0df45be4505898212f410585050a910c4e1ed83d7062628825dcc5250a4232da583cbb90a4a2c1a006c6810019318e6598c6319752a9e01f8fbe805700ac5538387071e2b1a553caa71899333e152908a954f0e641ca8aa698c7137465b4c458b3a177a1c1c3e704950dd61ba838285630ac494341438272050c25e4b47867a2d1a61bd5431f0930ce04783e512cb25941eb4995850247b42bf899498430f4c1ed83a903761a425bcc399072632325b2c3db07ae0cdc5e84b5f89be32ca147cc812a3a0dec1478c6292c745bc7fa82cd2241249663884fb054624dcaad457b997654bc5ca443d87f210f2028d54715850036342800d05be01421b9cb891d362e7216fc77305831af4373405182460b04028828123da0bcc91c858300320c8c0278685024a00343b986ed0dce1d0c1d1928f078e0f4c1e88547259d0b0602883430d0a1bb4006417f9712549c5ce4051801a1dcc2458b5f00a20bcc092868509f605fc37386b905364d045ca8b89173a23344a9851b259e2e8a0bfcbc716da2e241b98b7880f31dcc373874f0af501465af800d09161224092868505e6046433a81270ee60ab45b2892507460dc490586e72bb61ab43a786b70d7210b414d9525058235840288079038e05fc16f86619e9e201c1538efe85bf30846198c450516192416f42c18e9e09e42dc807f0cc20ee4160824b01b606e402a46618e9e0f4c1e8866106424b3c81b81b90a36258c3cd8e6b1af12d965c48b9d172e4de45b2407987ce0efc61b405184f206e409c8051049601e405c8030978f0aa45b4d0fd1fc20b348534b5f96be1a1409282f3001a122c37683a121461dcc37395db0d722cd414d934096bf1a1409282f3001a1dcc24586ed16d2514c5af4b6986e235846d883c91a7e54941e58d8d0c52337c647873116652d7e245800d0912482c1798685024e1bb41d095db05860f2c1e488d31b190b0e16189ef0cc12cd65ce8a8309be2e623edcbc12a4e2e4a2bdc7730dce576c5af43c593de0b1c2c08841002a00640cd417d87ce0ecc1fd834a801b122c244812305e6049408c86850cea1a1c093817d250615ec006828123da15fc2c08015002e013c2188451078a4a3c4ad43c5a9fa333a006c12702320494091810b078a0ca49418349067a0d0c3ed922d283e212c5e384771f8e49d438c8bd1123a0f5c5b4925d043e18a42808fb913920aa400643c5a506482ca4083c51669333e23b8bc79406347259ac3490796)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bb40038e2f173a076c2ee899f07022a1c35d943d151e068445c833315010e060038e2f173a076c3248b350d7650f45d1801d0c4a282c5598179112248b417f838083b72a2c26f8bb50d7650f45e28b7f171e22449f0922d07e62e1c63e8bbb05fe204c0ed92249c5f1bb42ee8b9d166a2e7c35d943d17461d1c5c44ddd9f5645cc8b7918b00ba3772714c8cd157d27fe4ff90049a7717cc64c4c69857a0bd2611c2e9295530863118b52978f2f1c27d47f38fe649da47bd1d9248e02323a3d30f103222bc0d04177824631c2003c00716a2001c0bb8bd2861f1a143fd4177800e05dc54a838d1799001e003802b000e38a4003830f005634ea187c00702ee0c3c3a38ad2861f001c015830f001a21847bf8fad250647b413f82812422013c50085b51f5230cca504861a596020c2718a5c861f001c015941f02ee17ec79d830f23da013c4308cdd0bce3ea40d2906c90c3001c0bb87478a3600ac4668c2a8aab0bf417a80fb27fe0bc2187c7471ef212cc3ef4007861e34ec0bb851b000e2cd45418b9d0d760964a1e8ba30dda1bac2ee877317122e7c31293390e663082003c177000e2b4c28d88cd1579001e37692111efe51644cd81770e8e020c003800d0aaa297435d84df14b1001e376945915ca001c66d92110b9a433c3fec627196d001e3fe86bb0dd61db400347fd8a36233406947dfa432476426984d50bb2491a39ac2d705e90cce40e83f283431894332417782ee23dc7148d3b10c238e43ef800d1c5e3dfc2fd861f1ef213ac1448ad70342069466e941f1856308c9878735102e1ff4400833306aa0bfc9168c689c7305dc47b8e290fbe3dfc965842709d538be47b8d3b02ee23dc00685fb1c520b143ef8f7902461e446384e29a66634ee04e8281219123de0158177861e05dc3769211219105de376945915ca23dc18786ed242205dc4cd88951a7643447bf90cb219e1c54ad54d3b966a1aec4b6ce1f0dd505de4cd8895061e05dc04f83db1a762fe45fb8bff0a3e558a0bbc30f1c52266c44a86ed2422434486590cf0e2a006c56c8cdf12da048c08c8c710f460f6c1e982f5057605da714cb51001a266c44a8b35173a2e8c5cf8625230a147c5828d3b173523de33d85cc8c7323dc7c345cd8c9216b431c85f70b9a27a270fc77305f905060a083249c331a1417e4baba01e2eaa615caff18551f7e94187df23d9385e34286ec9c271134708c4bd0a021302705c50d09750fae4668c9085ef0fac17ac2f705e9381e74d8bea9c0b32342f38c8a979f2f3c2194dff991e322428f8c869bf7162495c884c85ef003417b4df986b20ed41254bcfa502174a169c0cd05a5085610a820b04951416260854705d6141410a824a93df143425c40e381c627bc5e7427b84f61932630c211040e092a0a0c14118c11abe13b835d0d5d37663ba8eb49a3b0ea41d18775058127f60f189fc892f459c24b8dd908ae3fe24fec53d15d527ee5a88bfd0bce2fea4ebc9fb13fa11842339072870f0e1c4eb49f78f2611324ebcaab072630ea4e8c9bb1a390e0e25e84c10dc21404a7d4145828a05041c1832093171e4c22946138c26185c1fd85f2870f0e341c38abe8f27184c4fb430f93a2262c4eb8c38805700ac18787930ea70e5c3a947938f262e426fbca27074537d62ad8a1e937726ec65b4df18ab60e8a6f5caef0c79379e5fa8a9509c22ff26ecd1671fe936ce7f38053221135362958b329a531ccc9d04ce18b3a50f2611cce115ae308c6464b8388f2527472146c187d21b02264c55f19310e065418b9d16022e8c2648b8285870e041614bd797ae2a2c6d98b8e97af353469446498b1216042fb43818c922f5c1c08a9298a331441a54aa7807a2a9a6e9c7451b9f1cf46234dc78e861ce43734dc398122a5c5f28379180d002691580088113162c0444b7b8f062dea6dbcb951976179c65c4db3872e2f0a5bccb792aa11c5e3b287169b63130425e8535095d36ae39e89e89b2b1d7c4774c31a08e00ec7ee4ae78b4a2b9c20745df8ee6177a1c2c32f0709259e26f89668e2f0e5c38b4843831a210a47fc52311fd0576130815c93cb090c6184961801a27923e3c03f0f8d1e1601f8784920f14ac4b047078b22241a32ac6550e0d24be1f5892e91bf063446f4635867a0ecc2c1858129ea0b22319c6350c660034473807e83570a240d5430184de0c026c3c12502dd00462d180109aeb0984ac1455f8c16157a2f5c2a70bd529c66038e9b17c928665388a190a5614a41c98b08883f107caae4d2ba386457c030907c85c7003447382e299930d2c0a484bc956b12f4260853d095d25ae00b896a8f071e0c55a4aa983a64ff24ebc39315511fe66ba87f91d25014602889d699532af40a88b1a8733007c926405180a20e4c1cc8ca893af2e345df8397151127464c58b6c921f275c4e8890e83fb51640fe4c61828a092a55acabf06f62ad221ec68d087930ce7d284671f552b266308ac898431d7c9ce4c1199be32dc5968c8924f214bc606d3c903fd2f867ee846121c92f7e04c84d696bf138c65d42e385c6332255dcac915761d74a254affa5f62af254fc259157d158e294856295232a447b384591ed92a46233845b1f69008e01184c0943314a42958b228ac71d7498b856293772d7c56549b597fa2f8c1bf8bd892cb1b1c9f7495f94320d3a4aac64107f5) (ReplayFast.packedGroup 6 0x16140ed941f05a20dac94182cf0d020206194896302520d2419e80810d5617341f98e49059a1a3a168d28311ce45c4025857f297a0a7c16883150982084c136473f867a48b22c2c1db283e3c1445a804f0d020b3c0e781db283e16149999283000e1cfc1a484bd0982129c28d94c122f235e23c1ca5d018e2cb2071c0e31ebe0aa41518fea8e7f0ca4071873f067a0b341f94585839e012c027800d0cea284c06f80ad0f05073e0ed941f059e076c02781cf0b0a1f0c17287d500a11f0e99986810d4b2f1c63841cf809e1a940e787df096a013c35281cf0fbe013417b800d11ce001c3e187d5052a545c18a47c3800e013c006834b02920f2407041cf801a001c78280e102f20d2c1e48ec3039d1e0e17882f48d4b161417b804f001a239c00386a500921e0c3ea8295062a083413647838b0a1f7c35284b303b6013c00680072666129c0bc88b51efe432c4308ad114de148456946a5809e003476184c08b0b0b3c0ed8f7926650faea788cb686d70b9417a43338106298a168c8e702f205ec1368314859f1a1402741db9c2e013a0e7c149097501461728e34809f013c3768051039e22d4782941e839f013c3768051000e076c19e81ce851f007c0f58072839f073c45a41db85fa048c028804f0dda22d40ed82f505da001c17b8791051e0d2c1b28bc713d218f2147c8b5067e073e916941e8343189c501404f8bf61d6c00381cf067a076c0d0879112220ab48f880170b6209d4028804f051e0b2467083c9121a1e0c4d382cf14322b2431485690b0a0b42147c007039e0cf40ed833303421e4448882ad06924a0c028804f0c360a3c3c182cf0c4e275c0d38ac4851f001c0e7833303420ab41a485dd009e1a9416887eb0fd2206445893a90cca2b120d0c1a1044b2b9409041a1800e073c572899b067a0d2419985dd009e4b7c35e8a2706d648b411c8b47078e345c28d930519221dfc50a862703421a9493d8aba839f001c0ed805106660fac11287912ab6073c1d992a71cda0a3a0e7c1db00a21b2c0e78006844b1b2c194833909f624940d685d115aa2b2c2fb88d30c4e17d46f6848d21c24a4ca9c846f00ba20842bb94ac839f0ca43c882250546073c8438f8b212d17d67f2894d21550fae2d786490bee105442085d10696005ca668924844b3e047ae8f8f2aca3df2040c039007e3dc200ec5fb0c92338400e40518eb6013c0408051044a0fac0ed800725060cf454083290d5626a4941833d0bea1e446b0832909820fcc28d84671c5117d6836916d2312018489c43eb8eb608940ed82f71ef21e440288a8718e108960288081000e0ccc112928323e245d42d8833d002e26a41f585f30f8617d21f5c007044a47c400b804f01020144199928322ea0cf44d493ff07d6001c199822525060cf48f880330d96001c1948755231644ec724916e9353258c09485cd00c222e68379053059a3f022e6d13b223a0b347f742258eb60ccc0ed8c710f22556c02891cb0102001c2fd86cb207e0ca41a5899b15ca080486885a7044a431c0a48a270b99224613c8c5e8e7f44947ca82a7220501465c380508d5740048028f631fea3fbc3698f8a81c740047b182a71fd1014602881db1ef21e4435580e318e11aae00380510d56020402790cd21a21b4c39f83cf0c791cfe53b8ae310e62b1a355c6ed00a317ec02880e3842e36b2028cda301c6014404081db18e21e44aad85cd95aa189456c417795ca1732040c17711221cfc35286ed009e138c3558007010205dc448873f0dda4a0c02784e307960bf409186a514020b3461a92a722f232ea448c1770102001c8f891750b62005c39f88b90be622442fa48b9810247c400b817722ea280439f86a5059a30d49ff9283009e0fac3a647fda4d223323a3d1bd192d0fae00383cb112a50f4953851b0d760faa39fc081150205de5c3808183b6020439f81771ef11aae60f86aa8e7f18f4003804f01021bb41e784e316624bec4398b5e8103020439f46ab95c2189468440818bf61d1c3558333009e138c0ed80070e9a02023a3c6ab009e16bc2ee84df0bee173c25a8871190a33443a38ccc8d570ccc028c04f000e50f43b686bb0d7a4b3c28d821b02f6247425b805118e253041f5d17907d50cce0718d3a82430bf44d482f481c718f42d6943d0d7217da028c2f701c20484071404f8666014402786ab0666076c3fe8af915f6179c45c91868ffb2dfc02786a506661ff479d4b7f96fe2e1e1a4800687e7509c7d5916f07e6462a5bfc6ab03b63de402781778f2205dc17e404f866601440274a87800e18f44cfc34b0e520f2c25d82fd02920d946d5404f95a6267c959804f15034a0c91b84c093530464178499f933e1cfa4d0c8270da626824cfc00703b60ccc3558f7902f2507c66e8f3b165a1f7c25385e70966334c5dc91829173189c56f489194021a941668c350f8726a4164478982463b0a0b3c04902cd1d6e09182fc8d5717ec199c3330dd91a9650592668cc71d6c31280cd0a5e07fc3e187c5115e23549ee866286670ccc56943f3aa721a3489d4333800e0fcc35240819f56020419946a58c92007469386a5035a282c0bd91f11f191a967d581a5196e41bc0bc8b2d019a30421f9d43d0f121ae435d85f70b5a16c44dd8cdb0c4e2acc86743818d5615d43524333a3160ca48b7926b0d1a0cfc89d41dba666)) (q (ReplayFast.packedGroup 6 0x72c67681fd25aa065ca968234832f001c0be822505ea0b940c7951103960034473819685a313442414243a14631c4a968d4b18b108d686495532a4e1a6c5c84225801a123a0b0c007039605b4347400b9c32001c005941d1232567c0b0868504490586003928d046a386413382430402002c572817d1232072c13c8e57090602f40b042438d0a001c0c792ab05f908d611a8243039902263a186b705c5002e00381cb1b4617740be805f0d0a02245ba82f505fa2464955818d031e567c16882f10b1e048c0278b5716b62d3c5a68b5504be0dfc00542d1800e1a1417e891905ea2dd40e5819782e605b40b082bb07a105f6119931880bf017c376819680bf001c17b928d00be001c0e58197054605b40be42a385460034112417d800e0bd4173817d04ce072cab082d085470bd417e8d1105450c560b982d187a205c44fc417d85ea0ba400381cb032e006c17e85f10bde05cc0be42a38ce60bc2100c5cf0f31065e00381cb14fa001c94682f7032e0804151800d061a2542151c9470403109c1f982f5032e0bb400381cb054606348e992ab05fa08044be922d0d8e12a40b98e230a960f6a15fc48b191a0e3c61c42a3884e0fcc0cb8007039605348ec816d04021b444be88ab0462099c3ef89490e860bf45fe8b0b17f22f8c52284b317ee489c40185210c0d080600381cb084e0bd40cb816d05ca080409186a484030bd40cb82e5084e03843524197800e109c0cb81ca83fb0cfca37419794fa3de202fc5d100bd05f61e883db057a07f2027c04f18e105de8508fdb059a43b202fc9511c31013e0b98374803b0afc1784007800e1bb400e805f000e013c20f817682f7196461281072af905de4fd917c80bf001c376801d001a013c20f82db1f4d007600386ed009e0b12003c0070cf616b402787f10039001e02f85dd009e1fc434285fb0c92001c94185af0bee33842e8831516ae29ec5ac8b5d04b21d9c2b58889115e308433240078d0a19242fd804f00be128409181191cae2b94003817723e2368c2d880170bee173c370848282ef05ec0bb4007809e0f1400341778bf629ec54e8a9728aa0b0c0bb899b144d05ee864839317c505de879862315420e4c5f7405f809e001c3f88177250616bc04f82c5132e1aeca1e86eb0ee619242fb85d10b9e13640908871047208c40cb805f096a12c410088b682ef013c3f880070d0a05dc8f88da30b62005c2fd86492a7a027c2fb859d19c213042e885cf283204845b982c882ef1a1417b804f000e109c04f86bb287a0bf417a812302ee174447b87df0f420664a008bf1118e4d7c259850482ef1aec17e82f501f62b943f88f0505e205dc0be817b27e202f4a0b417d95ca266c0be8cc882ef0bf40bb81230b9e17dc6f681a1a2f22fc20bbcf050585059e28489ee80bf02c457b81670401013e0d086ed05460684168804f00be05da151c1a10dda0a8c2d7928303420b440278007070a428c57286490bee4bcc2e7848d082a27d42414385a61a0a8a18ac63921910a8e0d086ed05460b442d6831504ee007218ac2d103420a8c57285ad11220482151c1a10dda0a8c1b582d1009e17444868e8d21450a8e0d086ed03421b2c168804f000e0c543be91f11b460cf401989110b0a0a8c3e18fb11ee63eec7ce859b07091f0e3e1911120ea553c8a247c38b362dea151c7d305463ec47b98fbb0f863e723e9d111209e446488387c38b5237923bec007009e0b440d086cb062a243431c87d28b37189c231952a862b0ca47d3917f22d216a418a90c928aa2234413833d11364604a2f9136862b45d486441a185a2013c02f800703420c5494185b30b3618f420a899e8b370c540d085b305a20bf44b08121081718444e04315800e013c16881a1062a1f0c486836b02162de47fe9169224618f40518729219245ec1a4846520d607d4205436d9e0a10b469785d706d90c563e18007009e0b4449281a1121a0c5491b863d14061cf41e5859b254e0482355c0cd019628d218acfa722fa3ff488691690e6a2bb472a87d9019639ba0d0c925009e001c4a6890d0d561df41b5831510960d243ea8a8d03421a223bec7c30216013c492890d0d562534941877d0fd647047dc91a3123e445a3f5c04f124a2534941890d0d561f0c085877d03430b440d08bd68efb3e9c8bf945522d2443402d8b810ef91aae3f5836b062a212c15488b10d551faea7f88610fd63e4a4a6c2d1009e43245eb81a121e5249616885fa8fa70bf40858f8721b243cc7ee908f0b52119c3e9490d82461f0e16882fc883b19640ed42d19c2e0b420e7c433003e073a168c04f000e0b4434287c3083a0dac34083150692212c3ea884b15062b5c1548689116340ac166912c883b1a0420e4861854a0a8c7db47eb85520a8c88a441d8f861a14168804f0cba4a0c5bc841c8fab40244e481a3059a415220ed4551f4e44348be8ffd22d20a9c20e47c385a2013c8b88b7901391cfe22c91b28d5747041548fb88d1f003407045cd8a0e4a022c2d1a3141634aa18acfb91ed20b347cb42d1809e0b441b583150d02428a1f9cd5121910c56168836b05ea0bac329800d009e001c86488b52a2e0384103821706c60d2a168c04f0d0a05bc167cba115062e741bc8b8883b7041c17841cf801a2d84219404f839e076c003941f009e1cfc45a404f800e013c00681cf05ee) (q (ReplayFast.packedGroup 6 0x1df600b8d208ed3308c1a741dba982076a3adc0c916a50c9e193834e8cb31da420642ef85de36fa0edcd411cf619640ed801f053d0eb61d6882089431cec250474f96260e5c53546ada9ce1ab2179c23305e502fe0ef80be8e3b005c22946ef965a2ca426f8a6e8dd701ac31b4299a3b2309414c46dd9e82087a18fc3e7063d1a5647394bb0d291b4625c813f095d1b0658d8525190d1ab668185251a4504fe09f84c08d57530424146a58e66199a347c2530ad519ce14a83a48cc709a453a46398eea2192303c6d31f1d17de28e852b1655175611c83b506dd0f0e1ac835b0786248c125429999f60a642ea806f090517be26e8ba48bcb278458345938b26071a170c2e10749166e24893370919163e0dc824a8b0b476414e86c08787092c1e181408a27127490c83a48a0b1cec282450783c6144a282c7430e96257a26cd177064606240e344ad9f1e43fc15390968953032408644a18e861d2c3a7895e891f183c4ae4145828a0c8a245c41d23b2309221ac16d25690f0622d846723750c9e30c83c1086a0c9a179c23b048e0bca20fcbe5119a301a1f9c6d70db640d21ecc25d129d0f161b693050f050e3e17a867505e10cae3b18b770ec61b72001c00304960cac0808030816b02d43c04385827a18aa1bfc2d92535068600681a085b3277416c436d93b6293a1b4cbef1d36306a1a8cc9b1d36340a044c6b901110c563558b03018e2902189c79324750b6e0568c7e858730cc7b142bf9486291c1cb8a2a82cb08cc0b2821e82d705ac15f846508ce461215fd00308c63ffa151c70307a10a3e2568d32844f2d3ca938b5681bb2ea45c58b03174e148446640af815e03720b5d16f22d611a47fa416997422a0c2708b9881030e5466e400b857e2e245b6838b1741001e003800b02d20202027c26b009d05a6340800b82d21bb40058b51000e089c135816b250605a47bc828f03960734188857f08290a3e0b59283000e089c135800d0016107c86793af0ea9089e00382fd0eee001c0b582270396090e13484b70ae1089e0b592830016001c20f889f01c22c2c5f88a4501923f4a0cbc021051d05ae0b486ed02d605f4946800704d2256c00589b5032e0bf40b4800b044d05ae0cb81690016001c17e82430eea3764377812305861ab435d8bf102d6543c5a88bfb152a2f8c5ec82a717b60d44200424382d2065c17e800b083e089e0918bf113f6543a0cbc1690dda001c0058197039609a40be928d12b6090c0b982268487001c0058169032e072c134817d251a256c3bb85711b32090c17a82d7001a19740b58b5117fa29145f18bf117b22fd43b2825b2a1e0fc42f285eb1dd5065e0038169001a002c16d81971bb20b0c0b581a1a87203820cbc00b001a001c16d8777083e3d540b5cf6318662fc20b4c00b000e1fc421381690b5e1a140b54169800e109c3ba800b05ea1a1432482fd15ca09ac2438119266e048c0b481a106264a344ad89192b3e0a8c0e580072872065a189ce31058505a63ba82f7241611442268121003e141c6fa400b801605a4376427d8d021d6a0b4c1690b5a19ec324863a82d3002c0b486ec8487048ca72416982d2001c63a81690396002c00395b504361a140be928d04d2256c0e6818b2b3e368c0a685dd0e9a556c5ca8b9f1602198c5d14169800e002c0b485af0d0a24d40b5c6490b3a50ea0b4c00700160bd416b80290d0a08d4324816b287616742d88007001650ec35e8ab305ee001c005877528761aec4cd860305fa09ac0858c710f2205a49d7874c82d3556c6ee400b800e09f40038243001605f4134928d12b6072c676816918e2109c35281730e3905a6003800b02fa072c17a8169032d05ae243848505f905a6134854502d205ac171c9f907a5065e1348c75032d002e003800b04fb1a04040d23705fa4cdc3b8863c8017090c13e800b16f2212a005c27d001633b494184270486001c26093810a860f6c5bc9283010109f60058ced25060bdc00382f505d20b9c260856d04ea13049c084bd113e14d42b783d7068e0f6c15e82bb0776257c13e89ea8017109c121800700161a9427d8c71214606b454686db21fa2a14313862915162a3c00685450d563f82005c4270486001c17182f505fa1e4416b800b021609ac24393af24162eac189836d005622d418a93370e7628cc1b48239076622da18ac54306290db68019187221e3eac02d8e4f15d90c4e5bc831286cf2e8c9ac8b9a862745e46db90cc85c7109c12180070cba00343bb8485113e0bd416b800b05ca2e5435582e313620c4c01588b5062a15c4118836714660ecc3a18caa862b150425b8c50862740047b185eb1fd10b8e90584270486234c1b58f791729090e003823582460bf43bb8f5480bf176c1b6404fa75e18f2005cf7905ca1a92003c00b0dda001c02f81cb02e6013c955818d031e0dd40b0d52d06e5013e17e8681000e4e4c00586ed02c2017c00382fd255606340c7804f16ae2d6c5ac8b4f169a2d541bf84dd1d21013e003816105fa4aac0c681cb19da08d4091804e846b0bd4003816105fa099c0e5817d062907f64fc83d0832f05cc0b889f907b1058600381cb02da002c3768197044a1944003817d00be0bd41788b51000e072c67682250ca2058402f8243112647643ef922d0d8e0c4c0b9854b203d065e00586ed000e0bd4172800b00be) (ReplayFast.packedGroup 6 0x11848cb40f981f2099c01193af10a1055e6bc8b25177232d207cc02302ae06e4006827b01f23124a9840f9804605cc0dc817102ae09ec17a80fb125e0b5c01483db01f21c94ac983a484f7008c0b9817102ae099c17a851301f612cc18441fd975a35542f78ba881bb3e2406e4157801a07f4324826702ae008c0dc808505ea24bc17a848d184a171c0b3845283fb0034042802302e606e40b881570036046417a892f06e20f6c1e880f9295e27b45e883a512261b4428d9237091a079e237956303cb0ce45b484fb13060eb445f4157804605cc0dc82f5125e04644f6889305e21074a12402382ae008c13381c703125114042800d05ea0d0c14091ed0b06005c1c18db1184a12320abc02304ce4a3c79794450f3215fca30414b8b5648ca047c74717c9022e0e3818d0e0e1362011c08f04ce071ca228f2f26de4a3c04284c1097a0624011814b06d6003491b833707420dc4acb808b02ae54920a5cc471ba61c9c29d8346811f099c0e3818d251e4dbc0428055097a1e54047401b8036251207cc3d1077207940f383b518f24eaa042c125010902464ef8e430d864a52042c085000d023e17a81fd099902161ef811d07be024404781bb010a03e413d892f05e903e61ef809104ce02140b6808f03762a8c2c383e5125612c40a580f90b170bdc12543df824602140b6826713fa0f7c797936f288a4a3c4ad87ed066e13642c585910b06099c006848d0f32210400b845318da120a2abc3d3074a27e46e38d7a87bf02140b68d750a8e4a3c3f689fd2506099c9b7800d091a4a3c4ad81c7288a3cbc0b083df0aae1674303c7552a49167618882990afe162438e88408aaf099c6ba851b288a00342ab86070b3a54b21efc5af2bd6080435583de8c0f1d54a8291008aaf099c9b7800d091a35d428d81c703164a3c4ad94451e5e285c2ab859d874223da2abc00d0ef2155ca6082f5074a30941e48bce8aaf0dc485195628917168c3034489881643f42d390fe8817168c2d0910087bf16bc3d8949702410dde1fd85fa810b046404281712b4605cc25b826706110d9e597852f19c50c2617b82f510a20f441bb870303ce0c2444a83a4861b11a422f91b486130f7c1ed83d115e627e40f28c7905e10b4609b8e9b1c0905862d9863b28d60c34ad1860f002a501a09bccdd0bce336a042c557066e0d0c1d08267024a071c947800d2b2e0d9c0b08dd30d920034092936f04ce071c2ab83a106860cdcacb836702c24a3c6e98121062216244e0857f0316273ca2282f512b63cbc4208017010a04dc246848b08a62d945028b6912fa43bc2448fdd08d243ca09bc08504ce04942ab8343066e0034acb91cb0b3902161338125038e155c1d08343066e0034acb836702c24a3c6e98121062216244e0858b0316273ca228893065206247978371033a04dc38793af140a021209bc00d16ca1d5425790f313f613ec85e91010d1a04da0b0c26704f21be49b78267251e256c028800d02ae102ca924157a6de099c947895b038e014447182f505d2472c1948f2f033a00341688677091a11bc87f90bb02c2412446e83ab06124a9c0ab90e719d61eca168cdb708d23e243aa93af0796281424692a705a10d9e00685572b2e0cdc1a183a104ce04940e3928f06e21a8c1b38dd3001a1b2690a857f062204821b3c371024a155c1d08343066e0034acb86a326de099c947895b288a3cbc1b385b30d9218f21b3c267288a00341b38d6f044d0d9e9d7848716ca0d9a351c26704f21a8c37cc04d0162250a351c00d0816022e13382f505ae4dbc947895b00a2511404586772a5a43c233bd1cb04ce16760ce93af07ae0eac0b0d0ff209219dc85d408b833a00340858db70116121c0b0408ba4161a8c5d0808b0b3902168e5800d02161be404284fa8df31be449e85e70da61e0249ecbed162230244398c188df33f94826910121f611a45864085a146260c2fa86d300ba0e04a908084887b04bc21e422796b62d545ab84dd044d022e37c808a8d47423484a84611f99181e36986a28b3b181c7c3455784ce04940e3818b26de4a3c4ad8f2f001a0e941ed83d10eda1c0c50f859d0b5e155a2cec2f505ae00a49cd8aef024227e415e84130b390d9e5cb8b9f16020d9c5ca493597e22fdc2918bfe88e306340e343038606137423843038606335a238c471165124961288644923f256c1d2484b922a212a45bc915116e0954529491983be47444f9898a92232ef45d486231781243629389032401241e33a831e91ef2dac9828b70916f24544258ac2889b0fa44fb844f089a0d7c00e48b58b062ad2286c50d089d1ed674d87b4916344ac051901291573dd42338f5a91233ecc7d784611ec912ae01384ab17bd064e6a58192911b038410989b890c3169420446c9861a2564a3586c913d11ab64b785290d59212e12e8a10863f0c7c4ce48038d1a0fd23f8cbd106b620e23f5ca1d14d91f66650852319291ab64b7851d19490a8635682a1166e2d242918b448e9f1d3c62647c38466090449e81c88be32adc62e43418be21f0a11ec23d06811a5678686948d5b241c356428f8a7a0a3a00ec0ff00390bbe30a82ee88ab02ec22a47d58a36231a3e9c27913e11f3e473800d13a904de1398136851b0cbc14647c38ee631121a0c22f06811e0e19787ce87eb0fe41fa468986e21a223c0ce07182d)))) (q (q (ReplayFast.packedGroup 6 0x1324003414589ee0512491c60f1381244e12682511525242e19e923c91ff1d14a4548f78046227c3bb82fc85a31d0c39d81ab05a10c7e39d835b063d141628284d291bb297c52c84dd14b9235e2d887b0917f0dc4003409580da02523edc125282919ee3ed91f88abf19ec2d6855f25b522d603586f09123011491147efa7b6001a3edc9bf1dc108f64bc8067002a08f410684a48e7f1cfc8df47b587960ea23d9c5510a9e33ba3bfd56924a513ae94b872a8787497c481821e8497010c0e4404f809e251a113cc130139076e8658a0921ed05fe27586db0dae43fa027c125009e001a0b3c6c7074d013e340863d024e008c2d6824b15de1aec02793af166a05fa027c6810c7a1dfc2d6824b15de1aec1ce82f505ee049c0918125078616cc2da857f009e08943d982270532059c0ed47b38046238c6c3809f059f26ec06686ee809f1a04027424b8d0218f417b812702321dfc01185b50b5a16041d382cf04960d7c6d5424b85ee1cf401181211b0e4ebca0f8d310332327c12542cf80464ebc167479997d232540668b1c8f03008c1d482c107451dfe092800700461a042d683a907461af46f543c38d020f0c31e4779868a087a1e1c947004616b41e7872507861da416083a88ed3008c1d143c3928e057609280068127010c04981b702b905161e181448ec3160c2bf8cf28eaf04943a6c04528291d1e00688e70dc625542ef83d28e374ffc44a436f89ea0dba248c679193102460488d0c891b089447c8490844b089424646cd80460bf2364c88904564d12355c07b000d186630c834e8abf157c4e645e7a7fe1da21c3c38717162a141c48b6e81ab00f406a459d9bd2367a2b1c563192a095c56f456384be2a7a23dc47b2391155e2338459202d11ee23d93eb234513e68f0810c89b3026c003447b88ca118c81642c78a6a129c3f785710e864e3a13cc34f06b61b3206dc27901b60b24163890b0d210da61978e3e812f0064010809686cf18846d843518c7a0c362a2849285a30d7c14d41f9849e03240fc427b8e8e18a4364422780e6273a09bc36b02dd023e13d837100460d0c1e783c9074e048c17a811906ce04dc28d821503320d841ae808f044e238ca92846105a24a9c61b42d180460bc4aac86430bce2a641b4422786e2023c00687790046155c11385c517561f6c16882e9069e1bcc38d856311ae55ec5c642d180461714851408f804600346a2808f2a4904de13d83cf001a0d9c3bc811905ea098c1a18023074e048c19b837115d6078c1a8813706d60ba4095898e826f2bac0f181df1a2e00343bc8023074e0dc49d5835f13160c341688023001a27ec70281370d56147423d42d18046003499982d086a32bac0f18023001a370c6a284d906d604ac7c49525028e341c312835089b300346db8b6886cf09ec1a18123090e150c1e78aeb24ba0d9c006875521d243e422f8fe286cf2bac0f1800d1b6e43dc1b3836b17e22e541e0c74d2a490d9e5b4893484f70cdc1a1837100460e9c13d836706d604ac011800d283e0b44878436784f6048c1a18371004600341b38b6907820b446db8c2b10e604da1b3c023001a179c49e89fb058a1d8427c83ef17c509ee99a827a861b136487b427b8046003417a8119024e0e9c1eb827b0ef20c3417483b907762eda186c00d0ef20f5c093848d083a0d7404283bd185909ee1a1800d090e09ec1b586070efd09ee01183a702320bd419b834304f6167411c93aa84f72d9424383d700460e9c093811902460bd4006835d06be0bb412581d112060ef4491875704f626343bf830d16d20f046db8e0506ce3d2a186c0231bce0c345f8477f801a0efa26cc4d908be11a48dd44d9a04211748194367878214bc26c83668ee3129c150472799963b9463346198c320b1a38ec45d232519666278bd518aa30f458b865918a51c1e5b188408df32cc46468cd71e3e3392364c627195d1aae466899919be23fc669436986d2188c35586c880ab0d6402a824a8d9335a40ad8be88d57056c3da8be882eb05d45f646a3a00e4634230918e8cef008c006877e8ce7130425e81430a7a082404c84ae86df05041b745ef8bde11da047cd27119a023a2f7c50f034a275a029cf6100a63e8207bc79301ed179e011800d153a305c60e837917d50d4e1a981c88b1f08142c742e385c60bd22e9c67305e9171e31394dc85a30b440bf45a18b722192186cfdd061a43ba2cec00d1ba604822ccc771266d10ce2e984328b270a847c44557a7a22f0c3b38bbe8a1f2a4444844d98bce339223dccd70bce33521f2c47b01710f7e24180b9817602e449143c196022cc42f38b2e877f2c045cb8b9f17122d444928b9484cf383490b407784ee01dc01840b98a1e114a045c9b502a902161768a1a80ab02e41df94d90281008e092812304ce008c0b69445010a015493081cb031222d4a304055804605b41339445010a003402a92610312004c55a4055810a008c0b6805513fa099ca22800d1aea49849b781cb1e5e151c2a1818901160e843bc82f5097a2ad41a3859905d24c542c9408b84ce0214011816d0396022c930818d00aa35d42a3936f0aae0bd21dacd89076a46ac2d391a8876b16842d191ac875b2eac5a8430988c6315a13dc56d0ef1008e09181250046001a09bc1371739008e092802281f314244814023804647cc07c41718782) (ReplayFast.packedGroup 6 0x17ca1aac1bf07510cce1cb8748865b093c1288abf00462942192c2f704c226da002c18d00090c6e3bb847486030bdc0238aa312d615842c08453167a382a0fac0470fb501fe18d807f0749003e23281f5001d0bbe1a1876123cd0b461a1934a85970ccc5d440f185ee03c4172801f05a21862149c04f0c1d0a3617b867a845b0dfc0118a6f1596033454a417f82fe1a6c86441bb8b8606ea0f7c2f705de18620d1c431146e1faa0c0c32d28bd05660d186c880b7016c3a886d3255a052a0a7c14f239e3eccad091a9068647cc1409077278618d48a5832f10ea468a0a7c14f239e3eca0a7c5bf20260564ad091a9006a053c063818105ea444c16b805b054e394a0a7c14f222606062df901302b207b4165834323e653bc17a89d320ee0bb41af81f5140a469a0a7c5bf202600d445881592b4246a41a1805b0b860a9c8f982f5169624fc83b82d7029e0c020acc15923e641da0acd1cf02b2452c09785bf202600ec1a18181050247b42c093c3002e0b2419783ab26120da20c0cfb30b7e22c40ac914b025e16fc809803b2b4246a41a1946127860bd4197868d05ae060488989d3069a4c2a0c0c05b0b860a9c4a0830082b316fcad091a90686473c14091ed1f6616042c186350ec2005c00c912b1162444c191832500b6170c153834d07560a4c3eb87e305ea0b5c20e82b908a24a820a5c2a70f6d01662d3868d006e052c3c589e70e261c44410882b10461ee402c40a1807e0fdc346812f08ce1aa4461896902b21c4c3888821104e09340f787f711361e1c1b4945f03024e94359880d101e202c400822d11320d5405086010519023e00685fb011d0b7601f814a84e71404a604213842602cc2808e370a4e164433940a78046023c1f483a680b31e14030824d0fee0da40e987870d1a04bc139803f07ee236416e83b10c0a1f4402c884b0b7a242202cc059014e1dea16ec6b307c606040978273007e0fdc406880f10162004462822d113213cc97794f70b7a197c30082dd0c95228e0e9944b26ee233c46a8adb00b208b2446c7f706d121d609792f084cf04c413348658d1a4c2a425cf4911924bba424c2510e91052e0a58d588f3b569451c45b58b6a183e30794c48d53169c35492f7118519ee08e867a8f1314ac5854781824a22fa3add2110dcd0b1616286bb013d1c1e1f486c708e51ad602386b48cb702c491a431f823e08f618f823c82e305c422c845d0cb6469494190f68cb7196c0b8845908c21e2480846af86924a6232dc17108c21e2432b4095823e3b0a048c11f068212c40268d0d012202543c084928caf4a0c7f041718cb6408430f865702e1196e09180e10cae465c231821d236d08f6968947902f208f232bd28321cd091e30a865a847b0bdc11e40f7848e03da255c01909550c7e17b88a282271d2c18f406f80de044a286c8b70aba212a05dc0bb0a19007632b801c8277003409d458587d21aba1c6c2770b0906c61c681b08df329ec0118a3c8d930cc495e45d184d614d4ac0447584d214d42b8443981da075421c81f90f7e212443784750e6621d226bc6c9260d132618a8b0b0eb628f2218c24d049e094451641538da61be209dc04f298d036e17b84c881ab135c26a85d70861019603287630eca3222032ccdd0ed63232007c03b24a620ac3dc80d5001e054a031d04d20fe174443290790276420c2d480db1eee1c1c828806322ea420403285bf20e1018e383905110ca41e483f80db1eee174409d90830b523f2c2339253104220ac8f4879d00c641c4ad082f51c8a4202383c36b20ae036c00385bf0276420c302886520f217442d48fcb08ce0b3405188e101aa1c3c0f694ee8ba3219483c80390ba104ee82680db000e41341b8813b26c10d461a88dac815f3334659862319a1025608f88e7008e01b438380950902063c13492010c9a02ba2e8c5d11eed019603292ad00c52196941904c8f03063c006888c8ba3036c826455f8ba209dc2af46b580d6488a2efc3fb000d036e9218045001a25ac04b809b2566420c94190790ae647e42c08fcb08ce0dfc5f880db059a415a2bbc5b7154515d602095d0883345c42bf812304ea1064035936b0622001407044a58166012c2f043e786a20dfa1e3c3c70a5e14a459643c79a9a337a1c7d36f09050d06a89947900ce01a410442fb81c205e413f41f383e60a1215ec38f05f9071e2bb857505524aa20ddc2a7240a36ea0acc03f02b24a14929410984c2008c1f381e102da0af40dd81c70d22072425286e30d9a239c2ef86510ca625ac08441bb857a05b401188e70376072c35a86cc83770f2415e816d0482098456781e1004606ec990899b15ca0d041e382f105f627921a0c1bb15ca0af401188e705fa31a41a042bd8dda01fe0f0807f03761a4415e8dc7078e0b8e17382f4857b008c47382bd0b22160c43287730d990af603f802304c205b456783a1012e0c8a03fc16d26de0e8413083e700464e6c03f8e1f028901fe1e6816d2bde0624af8936f07420784130802311ce1b343b98dc70dce0f1c35c86b7156a0bd417182bd082601fa394cccf2181196e174865a89ef049427b46938ed2001a27bc007095f008c1d4416782ba013c01184f7291a00344ac87250e5218eca3594c70c1e1a4c99d8781068a12ec25786bb02cd12be2578021139e04823c0c7250f0113de17b8125001a)) (q (ReplayFast.packedGroup 6 0xa4c77844478aa215343698e3b09ca571c77144418aa2153442c886d093e13943698f2088433ccc2a8854d2b86377a207ce1b07d312c470743278aa6153c2a895e119cd0a4e211805d1acd029636989a31c75015e0928d38805f0294299827d0002013c01780570b5624846ce8da108ae08dc6d2867905264a4c69c8d911aed0a4e2a7854d1042209c904887d2bba111c29842378aa2153436984e5238e218202bc5510a9a362c7628ec908be110441f886d09ca1b2c36989931d9d00be000827d0a6602940278057046e0a4c6c58ec50aa615442a6802f1cc2577441f883b10da20bc2728e3b08421b2c76785bb25b500be09d8611005e0dfa149c237009e16ac2bc82932bba12446c042938aa6154441d9209105e208439b8422846f3adc2bc8d8e80af013c05280570a6609f4000840f096608dc760849f10ae20f4aee84911cc108de193804f0526000413e853300ae029420784b307d2175c2bc8d9d1b2e127c11b88570e1e20f4a5a95dd0fa63602207cdc50af235c2193c67d0e4618f2149c66f28d508de000827d0d16127c42988bb091623046d240a580ae14cc149827d0002364c75e8dcd007a02947838f03035a264478540a59b9611944109207014a3b7c0eb8d57046e103a052c03d009e3c0c0d68f0b0cf2557a02bc533052609f400080a500ae00ec1938ebd1e0606b62a8854d03590c9e000827d052614cc05285a300ae248422d883f0882117c193445b80ae116c05244918d02531a22dc5a3124221f40d38327a4aa3b220d3c54f0a9a117cadf4057814a362c6c9803f0b462ae4340887d0c7a1c3c02b92371b4102962a8854d014a364c6d285ad0cf21244a63946b0c1a17cc6c083270d9657746ce8d85107e069c43684e8888f36043878da6814b029475e8f0b0cf236e4387845b246e3c1a052c579014a3b3c33c85ad0aa6153c6dc849128d61c3c2ff860d0be6111c3658327107e3a5444d8331070115e62d589208a6751ec9418db504fa0a4c941854f0a9a15e46bb8e091c36117c299457985264a0c25885b30002383c704854f242e215c41e95dd299237ba250c6d309c9116e2a7854d1b961194ab5440f8aa215342d5803d24a62084413920910da110474e8f03054b1b5c2724291894250620d6c9a11ab1015e2a7854d08ae14c2000c0011eae015c13e8dae80af38b402b8f13000216d47ab4057835a015c76d41ad835a35b40008f5708b6110441d92090d0220bc41081d71ae63be44528f52835b38b400093db1ead000600081ad1e26030c76d8e2d094a36bc23384790aa6394473982cd180106b671680571db616a449084590d9236bc41e88250af2048c17d806280af4a0c71640019df238b40d68d6d0da2481c410800128c6015a000c1ad1ada38b42078e59008a3d4c00082a507c23ac2000ce2d035a35b4368840f1cb2172400088370f1e1cd4148440f9c5a06b46b686d1240e2084035898700af3b6c20788c31b5d000671681ad1ada1b4490388210002015c4c38edb081e1b3c6d746d1808a154c2a8842300ae488a207c1ad1ada38b42a98551023e0bec031840f1042481c21180570de1103e01f85a9081d06b671685530aa201742118831107a1b446d781ad0d92129478941ad9c5a154c2a8805d084620cc436854d03591b462a9855100ba108c9038821106621b4716854d006a1b3c0d6cedb1e7e139c0d689c31d611b3e2d48df283af154c2a881d68d93116421f430986121c748d146c58e7e467a359cad90726323a354d0c108ce433a1a8c12306a11a6e12d95668c7f28342f343539962320465e8a5501da1d7c34b410184c2008c473824100ce04041a9432582da35d217bc2f70c7d092e0c78261064a092c92b468385ce1c042c8467b9aca4d84837467380e610c2333c6250ccd197e7df82cd2075192e151872a83a7074c1d740b5816a4ffa315c62b1fa518fe39490da85ef0bdc31584670c6b43f415290948c573f841528fcc85ef433c2338fd281230bdc048408f85ee023a109c2f70425188617b89bc8abf0bdc2af434185ee0d0205bc2f7016d02d617b80b486df0bdc1b7450585ee14122f3c2f70bcd09e617b827888670bdc219414585ee051230cc2f71bf10d9e17b8366810b0bdc042461585ee2432309c2f712310dde17b837686270bdc189420985ee0822001c2f70005180e17b8bce82830bdc0a0420185ee08020cbc2f7032d180617b898a82870bdc0a1421585ee08522efc2f70c2516fe17b8c608b7b0bdc3c9459185ee27da2c7c2f71be9158617b89e8819f0bdc067455985ee2812279c2f70c4111d617b86d888e70bdc362443185ee287a1fdc2f7138d01ce17b807287d30bdc31f434785ee0d1a1f1c2f70c550ec617b8602871b0bdc2b0438585ee30b21aac2f724010d3e17b855886770bdc239432785ee0fea09cc2f702710b9e17b834e85c7245c1c6421ba806129cab641ef80da1bc209ec10907a504ae35e839f004625b2078ce05171102f617b85de80ab0bdc1a282e300aa0d541d283a90b1e27b44ad405585ee0d141b580550dc61b941fd87470bce0eec17e8017017a0f441e98769206e086c37e812b23ee1b4202ac2f7027a0cec08980550dca07bc078832707f60e141ac8ab083df185417486ce80ab0cec09e811306aa015419d83a480ab0bdc1ac8055016a4bcc17381ef0d06) (q (ReplayFast.packedGroup 6 0x2ec0008277050a06b4024821909664cfc6ab8efd007257320d6c28500020a2c0d68d5704ea3732145c039007e34f20d6c00d000215442a681ad2b9a3564413886d09ca1b5c1458275084237446e085df1c6d09de10980bb050a09dc6ab878d051734f4000803f035a359c2a8854d0f16573441088271ab6481c43685011c6e139492f85810d9611e46a9841525ae352213bc00100724a4c13a88212b9a481c0eb8277051637345258dd085171e34af34285800200bc142803904ea069cae695d2850b00040178d6b08b208dc6b391751a8509de76f878d1b9108fe3ed8ef4846300bc79c8dd71e0600fc0d34213805e084c79c80bb023e239c0208001047e375c01f95cd034e3c641188f02842702ec08f94e504ee00bc6f182131b9a1b249108d24842702ec08f88e700821a5410984bc84ef000405d811f0aa215343c5882710da139c0ce83408463084c34a40bb810e00bc0008da91b1602ec6b8803f034e364c6ce81ad1b4a12f42808273262a149c13a8d39046235da13ac5510a9a4a4c0d294ec846316c4043854f024a0b44ad993250bf235f41788c6517360a2c61341a78d92488496940bb810e35dc04380010966365c24f8859104e02ec9498d388177021c1a48001257e36946ce849f10aa21a404cc5510a9a1282043c001034e169c04c803d08ce1044929882710fa11040438f1d0a9a02ec29a8cb68177153c65a4087813200040d385a708ce248405d808707d212cc6e64087807a169c2339253104e21f4220886d1bb615442a68e1b1e5a08dc7a18087054a3a9a05dc001034e026401e85a708ce494c413887d088221b44109207046200040d380990176119c19382750a6a0a1213ac54f0a9a33dc602848519f102ee01e85a708ce494c413887d088221b441092070a9e153405d82310a0233f42a08cf6846315442a68e1b1e5a08c4ae18d6284631d5c09295b31dda10547264181824a56ca05dc5a712423c0c01e85a708ce494c4908e09104e226c11b8f0b01760e0436b95a11d3902ee2d8833128c23a7204cc18101324a0c05d8e09092a103c0d3802f0002154438a8469088221f445488d1085a37ba05dc099030202ec9418e08817702640d380010aa21534061829b017608c4112844b04ee33c423482751dda000425d8f2d28fa0ad213ac5510a9a14f429d827484ef089432a928310e2343413b84d509a60adc11c87430a2a12dc6eb890f0a0a104c4d242779dc61054723827708463c842d782908847029478c4231818608c4a0c873b058d08c601788e5034e154c2a88231197d0ad60528f428463154424280ae8177154c2a785510a9a02ec3d98d131a16121468a8627181d02eea6080c30aa6153c05d8231056a343457442b58a9e030c05d80c1090e0ad425b84d51a1a08e456e8a310fda032453942b58a9e512456842318462399415a88d110fe1102118d28309aa134c118873b0ae212dc6da82b78aa6153c0988e151c0612640528d4328c6388215ac4db1e3a3b8c25b84151ba2134c78c8e47034a1b0c95c8d5a85374a0c419885910fa127c220840e8177153c2a68cd28133060400081a70b4e153c2a8854d1d7a02ec76083fd0d16127c42e885510b21f9c4178423044a11e475b84151c7a0264a608a0f1a26398426d8605056a15f416b85bb053502660c08ebd084600040d380bb1d82089423c847d093e215c43d84411d9237f4284844b0a763b0424f885710f6110476485510a9a14f404c8cf104eb347c5a086230192346c0068a6681333adc760849f10aa20bc26d82b7082a38f413a855100e6162cacf80991d9e0114a338d4e884700040d380bb1d82127c42b887b08823b2429a81a7000202ec760849f03023af42938dfd10ae21ec2208ec9087a15bc2a9854f0aa212f42a185410286115c68c8d0b167e188c24284870845115e3578d0d08f2185221ec56f0aa6153c25e85430a6a33a429387b308f2050c68686ae8177060475e81a7005e00042a880bb1d921c5423495cb10fa22a44688e61085b0a14a6088e5094e33d205dc1811d7a069c2a7854d0a0209cc73082cd182a060475e82731cc2028c0d386050a024c542938dfd0002169c2b6856f1d8a0d1c2598dc5007602ec23c84851d6e0294767842d11ae39f421e8e3c885b0cf40c940bb81761644267858a8847032453443e98a9e140465a41818002069c23085531c5620fc43e95cb03023b2442c849f1d820c9c230854f050a150429a848519fa33e460242858a9e15442a695e519e106062a98e2b107e216424f818125060fa20c0c4610aa638ac41f887d2b96226c2d38f2d1c360a1419e83431d123a9c36b8180882b154c2a892e6834f00bc79c802f085a3b5400081a71dea108c6b580a51e9a16bc20a40a58aa215340524423805e10b476a81a71dea00042a985510a9a0174211883310da139427386d3034a3d34a3e8de2834f00bc2168ed501863c3c0d381f51ad51056017842d15463b520d3c02f085a3b5401781a70b6e389a0d3c02f0aa2153420a8f25096a378c0d284e710d621ec0d384b11e8d105601795bd082a378a216c02f000216ac01e8f39035a24847a68f0f088e3bd421695cd1e49111e01780010aa215346ac8821104e481c43681d709ce35ac0ce9324885b154c2a785cf08f210b42538cc0888311a4ae542938aa615442208833088e) (ReplayFast.packedGroup 6 0x23dc22e8c62812327142bb90cf024a011c733909b0c0a518c86686eb2112170c13780b30912018c863809107fa04c434590c30f9a216c25184c52191004600884b1138a08bc008811f01660304a3192831546432c4c28715164a0274376817f1a12252c2a283ea823f271494190cf096211a486540118182518c4e2826725062a8c05990c7219e433408f80c32186004404e4267a8c61bb4941817f197508be94190ce823f433c86284611fa502ce94190d080c7018c13b906880c7018c133906e80c7001c0318fc1023e02ca031c6ab045e3dc4031906a845f1a141174277a50640fa13ac125264a56d4249426784ce001a059c6ab12e23dc2026c0b3009a1782048caa30afe38cc04884ba84cf0494340835107ce3f02132c6cb15cd018e83685a51186209c44d903f008a47b403183290da6517c4859058827b04f41ed4039807a00e47ae42478d1a0cbc4f341918be22882015c3710056091c00688e70cfe0642123c371045f057417e41918a8e1db439584eb11ce190417e40cf819e0644478402b879e00aa106c625274107fe076869a83b308bc0ec41cf9b22001a02dc2a700b506ae0d58ef28353008c1d483a30d7a0d742b087a2804b31b411284272872109c32185dd004606a40e78b0b12262b941b8802517c5073e0d4800d0b9654c41238e8d0c86049445f8123024a13ec2138225024e1774011800d2b02428c28d83bf039e2b2c55e85c71599073e3e481a516363204066862703fe50ac33241a9801a109c2e59531044a091c09181271d1a049401181cf09f6001c1b895810a362b5485181a503522cbc65c8c8b019a30341f641cf801a2fea0d0c4f90849012678680690419000e34281cf0342000c0248224847f18a4a924049801a0b6c06f8049009a52fc070877309e6576c55a41cf8ce24e6a02bc225013625ac47b940480071a143b9800d00ae1b9c47386b90462000c78640578d0a015c90a857f2bb6073a02bc6850ee6003437387430d7608c426882f300ae130211bc67505cd08c63a186bb08650876319872a84370cdc494421980ce120a109cbe121e5083603385be841316ac929420398ea08920f9ca7714da0e2c53541d786ca0af206ac12101aa0bd20e3c42b0449024e04982f4835b0e8c14b812080b306e40db80068003000402c41a78002228a050c0010141052e03492d0825b01cc14f40d5810a0e9a05dc6ad0fb102a62cb83c5260a323c52793fb07b2221411493d4814b0f1c65b83c7014a14b465e40a5878e2c9204cccdf14ba2cb46448bf90ebe0256496822913b1021e06a842e80eb0c24362405784123c32001c07500420124101820d00050106163873b0e72086a017c53903c6099410f4001810e00046bb928300810006020802f000202a425880571e723cb40d38f03094a385202bc041015212c405d8095005e0004052812d00ae376c6f18dc9034e030c6e6405780020264433920900820134017814b018634dc7048e2700ae386a0a5c001013221a445e94890da621b4450814b014a00bc7768ef51c82380c7408b0f05de071c74c412d8002010405484b1017602940968041015212c40178001018606b46b18d57034e35aa0d6c041009a1f6a096c0411aa615dc70140bb812a0104986802f00023d346ef8f331e86069c78580c31de202ecaeb8d66817715442a681a5025a075a054c09500824c34000854f015202ec6ef8f331e4200dc0d2826706520a1c71040bb808202ec69b8e1481770104000809910ce214c69b849f1c1d02a604a84bb00824c3400080a91e423c646ad80a515463b8c2bf80911c6502a6000849f10a622ec4b980010d1601049868d671abe1a7c19482871a8502560918041029a4c3410c8041261a0c7c04a80bb00021a2c2a78551035a07cc0548ee883e7125414941ad808200bc00080c3096e127c42a886901323c0c79681a71e7102ee000868b008200bc6b38d5f1ad61b4c24f8853117612dc5878d62812b01040f98e0f096a010202bc45d087d01060208057012a087401c81ad04260bec01780011c3602ec713421d800200bc76a80951d92069c75e80871b16015c3178213812a1302020c057012a021c01780010082362c76a8ec91a9e069c2ba8ebc834f1174add40418426015c04a80411ac6069c6ed82fb1c35069e01780951e8e015c01f81a70aea3c1a020c213005e000410e803f017635ac0208f39088e08fa10ec21300ae00bc10e8de305f6389a10ec0010b56118c10e887d104e102210ccddf05f63882109c00100ae0254043802f1b52368469c84632b9621e490392091aee1b246c995b31afa10546ce8d8f046e38746d240578426048c0438056842702540438213043102ee2d580ba842700e4109421d88c6572a10cc1231b15084e09181ad800216ac043802f1b52368405dc4630efe572a04ac54f0aa2153405d81ad1d8a025410c8dc50426008c08f8d4f034a087457a84a715e1087601185530a9e121c29a8ae88427084c07080ba843312cc04ac0bb035a02546e2804900023b0424f8857107a196c73095dd06163af204ac001035a3b0424f885d0f723b1405d81310432236404a8d4e843306b405d832904fe37f2109c21d017506b605d8001042606b46af80390432375c11895cd0f163c644108501240e497c0eb84791dd108666af803900025734ae741ad8426))))) (q (q (q (ReplayFast.packedGroup 6 0x272020c2f50e020bf4329819709b100de01b8041174500de01b82fd11f2061a01bcba3006e01062948b9c806f2e8c0c394391742008c00681ed0a46064454180f1072e2e6c0208253102e1eec43188c5075a2e645cf81690dee060c3588717285e47ac51480372436535c90b4191973650e45d0802300822e245418b9909c21ac447941879602061c2978ba2830f2c0418083030a3617940c382fd0d021c04913418780462a24126800d177a2e345ab9355019a189c3228817103620545d8886310021f1442387e905a60ab419781d103d207dc5c2814d055e2d9c39e841d0512061c5d0832d299612fc21b840708d9061e380876d034e156c5d98191030e2df2197c00d177a4d5440b886300462a24909832d1742059c149432d892a129ca178bb28607146c2cc830286430d1404743038a362c0429282fd17361c044a39226860314ac58042e99b3e49bc9ad42dd8d7a0e74a1d42cd8a5e4f2c93c42b3a66a00342fd8023000e0ea431e8285868a029a06fc3d101be0f6a044c6810111063e0f1818e84ff039c11491ff05e103163a180c482fb509c344809c81bf4b3c2a540ad8ca61f82025c27f0686003402580df015a399c15e8419000d0406080817c817316f405c40b1802e02c213ac24d0659094e12b8332805b00b4255424984760f7a121c55d060508c6ab8844c845f078c30942278a4a10e2104c635219d07f62de83e4823b047423a41f180460e9a0ebd3b7148e033451d41cf9a5255520dfc3cf075106e617482c90dfe0b9a0dbc2530a5a189433387330f95069e35d88f4833f20e41e94193a47e05fe3d6881907d901a63bb800d00d103460688777001a001c034c987013601a412195f481a305fc068800d029635140c981cb0022316c3758f0503f9064e6a284b51a1a07f20bfc007051619d4068800d029615dc5518987044a1bac4b58581044e01a410c8c631292114a0afcaa3130e08944b5858116720862068c00d01a1052e14586ec82530ea41d2826908e1044e11886e681a323ac00340c5822635fa058c02701621f8205bd24f0ea62ab41c58afc815f29dc1c48b20815703145e88452807306e40df858a806b00e47c080351fa9024605b815e80c306dc0a5403b80761bb4553806128c6472a01dc193239602440bf80d1154e0184a3184bb0926207c2a095d90f3e02ac094803b186213140574193824a472a0bfcaa700c2472c06884b104e9034655380612396518c9cd80d080773f8c01d904a81a3472c5538061001a1974a3180330d964c9491188eb033a070c55183010b3e0864112855d015630c406885c1016504a6822803b1fb50346824803b1fc102ae7eb803b208502468e58aa7138a01867ea803b2081013e329864f0ca20e64a6a403d80de02448658061007a05fc86084652136028c8688dcb1042482402786810c7a1c94307863b218a17fc221846f0b350286048803d0d0201bc03080630142271449195030c7a25642b090cb130a3dfc862845f164a0f3c68b83cd0a8a4ad40558a7f0dba0c84119812703ad02ae61d8c4f15560694a9340a181224304030806f2196119484d80a3130a092401e90d1041220ac3d280d10216251a048c7ef007901be92a803c80c300f43409237007a3fb40488ff5200a16ac1388fff009e183c7fc84970156182426080611042209c44d9209088a110c03784f109de11bc7fd869929a20cfc11781930bb63c12037cff5200a16ac1fb8fef0d1a1f442dd806f06524d747e9406f9fea40142d5945f0d964b6c4ff406188123fd201ec03d00c20d047fa4061807a400c7f6860504e231c405080611ec61d5c4858ced02523fdc7f7880300c501866388061025200f405090030f1620848f4800100de3fba000c32f0001028601e8c71039e400201ec129007a0d044b1403d98e200f419e80a10cf60284638803d067a484415991871f561e2c41091e900df31c419e806e814331c401e833d24220acc23382cd1f2a44946b9882123d201be14091ed0afe160c00c8f4106460d346dd9303132a01bc1b282ed06c60a14093868705f900f6638803d00c20b3488e85ab065e028201ec2b322763ab47d58c71007a018667688b8807b1a3401e83f7065e220409782dd0f161e141238061104207c43ac819f0fee069c1b442b398e2364491e875712164a0c1da8ced0652258c03180a1224e44ec8b982710d1a461c3e383f510420acc44640a1859a3974050911c86834a0c638433197d60034521432797fe2fe42fe8be28617054458543098ebe57b435342fb8386008c18042f38d020bda10cc06d04310bbe98d8023039607641c642d192fa05cc3fa42b78b2a161c31d409da1921aac7d3809d0ae50ad63558fa7013a2a8ca2a42a78852483c152d325000d083e102820f0b150a7e12d80ed0e5e1a5a020c53500810a6e130816d2889063e0c793b085271db448e42918cbe412a145c4270d0a16bc3d88841002e2a8caba85550179021e2408086850f103452240f581ae03d42df41418c320502142c2e7076e0f8a13bc35d024109be197886484cf2a8c2bf8e32845f0cfc76341979bee0ea20bfc9c5000d0596073869a823f065c14f40b38bd25754276404984760592008c011009202469418fd28093518c4e280470aee433c04884b121961bb486481250092351c8fc8eef2ba2038405683fb218a) (ReplayFast.packedGroup 6 0x32dc5fc8cdf078e0832054c5291649027e0928007002605e404f8075014f130428d8d78813f05e41a180a300ea027c09183c902320bd4469807504c6003495385df23a2162c153841d1c25027e0918343014601d4469809f04c6087c051812506860f2495380a7073a1e0400680a923b24e6c09040a98026089428d92a7014601d4009812503cd027e03a820b098101d606c809f01f6008c0ae812500ea0e8c35e828b1b8e4e6c0cb83712506004c07e80a91a96066490c935f0ee23e241ab95e31afd02a60098023137602a44c440fd8246036404f815d00460a2c07d8dc72736049403a81970746028c1b88013250600340a189bb01a626244a980fd06ba0d64a9288e308d2188c7c48c55096e198207ec0130046089407e815d00ea0a2c07d8dc72736065c0918127070a04dc10282150975050e90c8137896a12c44d640d982e2027e0ae8023051603ec6e3939b00ea065c05183710026003409b8b9f2506027c01480d921e504de0ae8023051603ec6e3939b024a01d40cb83a30026089407e928302de02361ae87a280eb057407d80a325060a2c006808d00ea1d54879409f97523a445c54075873a371c9cd80a306e2004c1128aef112a1ae41e583cf06e601ce092800d02de04dc14c89cf024e01d42848072811b048c07d815d073a0a2c09280a32506004c011812702e202345778901013e1ae41e583cf059e238c149811e811b05c407d815d073a0a2c09280a306e24a0c0098023001a02344dd80d31312254c69389332a4a205c14487268153008c00980d312a600344d386ef028614bc0e78cda811b05c407d815d073a0494941828b00261aec0bb80a9011a126c9af91d90ee23e22054c17702e203ec0ae828b1b8e049400982252506003411c80a909621dc47c48791188d02a643887df08f24e1c054417782e2049c091815d024a028c941828b001a05dc11c877909621f7c303417782ba0a2c07d8171073a04940519283001a02348ec860682e305741b8801301f60a2c0118b35120234d20a1c013001a188c2fe8cda81f70574051828b024a0a1425740d9973e188c48888cd172500960b8928880270bd409282b3004a049406c826b01f6001c00693350ba2050c1bb864900261c341dd8121241e0ef42c541438eea227c42881432bb20d9a06cc12504d6048c00380a32b021dd406c84870aba00341459283096e371caec83b1266a227c25881770f220f041df417793060a4485184fb0d7e05da06cc125000e09ac06c958103e10366006848717f60dc499a80230a8603620f8c125056506b60d681f081b32c2c489875501b107de051800683e724dc84a41f1824a008c05181f0804b04940128023000e34749cd80a3064107c604783a883d300f40dcc3b9254d06b61a284ae8353095c0e741a7963a054461e419b9fd2443c233910a832b025c1c6896b03d5064630d884c815f1d3c0f98391015d060e3548fd282d3048c8bc416780523daa0b0c7772581056e49c88fa82770d0c1d4411da3b20a742ad41158a52478a07ac75d0a52357206ccbf311962f8a051c0a3128d03565a88b95171228fc5d188ed172d028e08c80a3001a04ec09081a9068a157c91b80230c7a1c9438f80d5120213040b0859a8147003491b860b1382036417a82ed05ae31b407a8aa50c86520c1b8861f01462e7c0ad8b8881470eac3368023264a04ec00689311f12238c0519537095a372c41092030572182461b95710c7a08942e887b481eb003431e8c6d0a8a089206cc00d023a036431e82b7022a03d41e78768823b1d2c3368aa5023a0bd417685d5273607c208ec7450276373a08bc30d01e31a1434085471b8e489a054c5490b25026605280992ac602a44668b1a81b70bac4ad812c81af138c04e40cf99be0de464740bf808631ba03ac127023e048202ac023001a2b1458f8151187d012629789388083148c35340378c9e1d143b7821c806311ec18980748053146c0c38037008201240ae83cf079a0bd407d82630046003416b80290a360e8c1d486bd0eda01540dc803101e2033c9fb4055879e008c1d483a30d7a0bd407d826305ae00a428d8017003e035c495858500aa04ec2b09315017d01563b6851b15e60bc402a86e68063008c1d4876d0d7a0bd407d8263001a0b5c014851b0c0206e407888f10062036c57987d5035a104c4d540db801a036c6f540f185ea065414a812106de42445794049830e146c01b8049022e251c17a82fd01e200ac329876f0a8a05ac0af8006822f061c01b83cf00920bd417e82d700520e8c08b83a881e30bf41e780f100060ea2078c211023a001a024c187006e0f3c0c3826102da00dc17e876f05ea146c02080f1009253041e18107083a059c33591d1091e1bfc44a822f010a0a549618637001605aa0b3d23b0b7e16241884049830e01244b982fd02da000c4934049830e00dc28d816d1aea146c17a82d70052012417e816902ce0af20b4c51b0cd6343c416858115461f52078c51b04c205b417a82fd0ca61dbc16b8029288a1fd4146866b0092077c0788167109e0af41d2882d0e35059e55786eb0fa903c68e894c10e0e37ea020d037079e0104011816d10ee09f42ba8293124d010681b83cd254e0f3c0f1804101e2059c57940f184c6078c17a80fb0b1600340158701051e4d3c2a28197024201cc0cd8a270b8a)) (q (ReplayFast.packedGroup 6 0x340478063024605a40b585470a761964a60806f06162a6a047c12300e61da409b84af0d7a014c149876d010a015403a8013001a023c23d80fd097a1d6c32c827301ee4c5405c8a17024e0d8c17a408580a601cc03a808f015e130425e80b70ed212bc3b686bd0232049c17a83d10e42050c30c8085291502de02a813700ea004c092802300c6048c8bc82c304e606940378a9a815f023c0398053024a0f443818007013f008c039808f1446014c09b8075095e065c8f98293262a234a047c053026e01cc03a800d0a8e048c08c8af309820f340b588c7041e4a9c13b876880ab00ac029813700e601d401188cd0a3612e409f84c10c6205ac08c81270ed212bc3b682930152192a015c013004600ac561807300aa069c0068ca717d204dc64a87990c4e027c009802b17d200346538c950c4e01543cc802300e604dc5118119024e04e494c8fe280ab0034009802b194e2fa4029813700ea1e042a38123192a189c02a816b118e023c8f994c113020ce42328fe2813f048c7e4402b804600ac565809f004600ac549800d158a189c3b38053026e01cc03a80af0f02151c091816b118e023c8f98ac1298214744c040af829a2a4c5368a230a56033481881332a15027e011802b15260034562862700aa29b429580cd127622143f482d480ab014c09b8075024a00343c08547024605ac46383cd15d627f495389e323a2240c98a85810dfe11bca30837703c900ae0158054811f04dc0398293095d01560398c388057014c057802b00a61db4039813700aa146c325405584b2015493b8889115e1d9c04f802b00a61db45f180130582177406c86690c86289c380815680ab027c12c8013001a023c65180b7163e01541ff852103aa1cb43df87c110de221427e8565092a486433b40b780a602be2a3813700a600ac08c8263011e027c03a80a900ea12e2054caf30eda0d1c0cc820f0981023e09b802b0526014a015c09f17c6014c0398023001a00ac05b8cad09c63c6c44388850f76218c3e0808f194602a458f81af019a325a054c00d04c6360c0f18119092a162ca1781991939023e006802b195a004c9e8802300e602dc04f8be300a601d402a808f193a259c42f814d092a0f52047c013001a32b49e880550232098c0118073016e04dc0cc84f5192e0ea4047405580e6003458f8055026500ae97d825926c622143e08be300a601cc011802b00e6008c64083a9015100ae0158977279a02ba054d363111222bc09b8075024a042c31386471f5645bc3328e55024605a40cd82f90079027e03981250d25014e029809f00e6008c1c3409f80a6004c011800d0ac6027c054851b0176233413d8c9b192e1a949b440bb992a02ec68140a980e6014c0098023017a02a41e9943f094e274205ec053197902a604f80230026014c2b1800d015202ec13d8c932842325205dc8cd19fe349c0e740a9813e008c00980530ac6003468380bb0c4a03ec2ee80ab01522742055c07309ed02a603980bd0dd9027e02980130046302c6038a71083e300c28d851f013e3012046c3271615014e0ae805306e2004c091813700ea02343ea9562811b014c01180730746048c09b80750026023423d822508f21e82046c37100262f32029c0730ed206b4029808d001a004c0548d27026e01cc09286bd05ea02ac0a0835d2a4a1b941e9814311fe04820a1c2bb0bcd050608c80730f45023608c807300460e8c1ac87a280a7049c08c807300460e8c1408583028201cc8f6803300460e8c1a68075026e003400980a91a4e053c8f98123024a02347b680531f7a22ac066826e811b01cc03a800d002602a469381372b420ed40d6802307460d340a791f302461b2c0468143238a06ec88d408d80e6008c1d181190119050e09b81431f92091c7f8414388ca004c011800d15a6322466f81a919b502ae0098023001a2e345448bc1005206a45cf40a9824602ac054813700ea11ea055c00d028602a409b80730a7a048c07e94c1262a428c14091ed07a6082c0908761002e02aa0a1c07307b502a605480130046034c03980bd804604643d18199074502a61b888cd0a3a146c74d89530152027c66c40a98026008c4c4409f80e6129ca1f83d2811f01d40918169254e00f2039c137011e02a41e5873d013e01d40928177000e0dc41a2814300e605c40118013134e1aec16286ef01a64c141f68c7710361f14512407382ee04940548007073a04dc1a18371011e004c11283cb0e7a027c0bc87210ab202f435c807302cd05e603a812308f505de0928007026e04941904137824a07da047c0a90e7a01d4092815d068a023c09b86e302e31564260413782e205740928345011e0e74054958f026e240444a86b906860dc405483cb0e7a027c0098023044a555c4dd807282e3049400381438a3601d4a9d413795de02a207ec075024611da07dd5230cc9036631387f28153003406c80a90026336a06cc0a9013e004c01189a7001a349c64495550e660362054c0fd013e03ec05481b70a5a4c140068c8a81532c6c054930481fb027c03a8013004603f409b8a7916460e4c4668e9b0a36137c0a18b42826f027c009813682871dc425c4137991e21cc6c640fd96122e4c4398bae81f7027c58580fb16ba2fbc0118aa1072623342958c0a81f7027c58593fb111e20746cf8be5161600349178bfa81b3) (q (ReplayFast.packedGroup 6 0x2cca045c00b0126022c66c88f9013f32f4a488cde8117024c672800b013e337c0458e9b119a25ec28d818e813f2e8c47b848515b2225c0768cc6812732f412d800b07e2206c3d78b3300e6331c0498485078d024e12d8cbd00160fc440d89391665022e67280cf15b1015612e825500aa322447b8abc8103323c646800d149e002c644825d0eb2272c04c8c8501161b7c0408d9b15fe1bd40608877190d022e28d81b51bfd02166ff8081a54a4e9a03cca55148a18a4530406d819603d2034c01305f9015e1288f1f05d211844bf4051973a2e245829304800b00140118061001a25ac028805702da004434280690de22244179816680d3015c0b6800d11ce005408d40519c2e015c130816d00a24f4c1ba406180122fc2028c0091c2e008c03080510046385c004805704c20b4404e40618012385c0068061148e01a415f80d7145501a600680091c2e0184523865d0662067403483950df101a613080091c2e008c1688e9a80c3002470b8061136a015c130816d120901860118e1700ae098400482d104ba001403d81751d36022c3b184250e0a0f24263888917ce1eb40bd811101d62f22028cb5718320e545f4400580ae098417a800d11ce01ac04981c9000a1a1418885d90ff6014400489b480a3015c130800d11ce01ac04981c90d0a0c442ec87fb05ea0dac175800525c6092c45a809d00461a04638897c807f323403c8cdc807b05ec112403185920af2004c6850dda002c4b98e17013a01a402b8051037a08cc01182250ca211bc70b8031001a120c008803d084e018c1bf8ff71fea400417c803f048a00247f4405180c2008c70b80570d02003404e81d9140e0e341aa80a112b6004401e80452a5a014434282f680c301b401182250ca2015c00688e700c20414042406d801a201402b86810102005c0228c7127fe1fd403686870865020600694148063015c0b68261010200c43fa82668063020402b8681013e31c41b58023044a385c1308481015202841aa803105ee54b415a40a982da0762050c35518c6027204fc081001a1d32040c057004608943288080810b162c0f48482810305b40808483014221dca60406980ae01a450381d900461a0400681f50e9a31c41b5808100620feca9682f718c50206006874d06fe3f4a034c00d047a015c0de804302da1a041c681731aca27b46384057801a026a011ce17084e003424280570136385c47b819d12d601a4340808108a2008c04f4081801a026c0b0848500ae385c04088f704d20674034868105ea1f0c042808f013f45e411689ff1975023e70b8022810b162407c80db03210206006809b11ee31d41ed407585ca3802039c0c9278d017e5308a4d0b3a28e2011cb790046002c17e405396622ca459684dd1235002e0058b7902e631640c6837100ea01ec02f8065001a014c04281c904c201cc111808e80eb15ec0298b7918b206341b8843500e6017c032800d010a01d40c3852b010101d604a808e80bf31645bc818d00160dc402f407396020e54598405398b22de40c6800b06e2014c02fc1732be9014e5bc8c5906e2014c02f8709000d017e0068a4f191209740328c8d00a653a42b588890f5a221442287c1110e218c6428c5916f2002c5c4805f0af6194403a8b1b11be01ec03981a080eb1ac412e80c90a5612a408782a901ce08a4115832b090607e4265843702620564235405398b22de40058c8d00ca322402f857b06e201d44b293b318e601940e38c890cba1f3c0298b1b0fca2f8a03ac68106e21b6c6a5817308f2072c0fa81ef0d0a009202fc37100be320c03a8d4b29d101d60068a4f01da09740c683710ad6131c444807b0f5a10d403a810e811f56245a84085947e0e5452f4079a7162cc203ac36d17c501ce0658be280df0c6c6434055849e096c58d40538202092a01dc03b04fa3f4201dc0130d020f9a013c6cd00a600840c4898724c2014c00c87730042261c0c480270046239c331828b1b8e00ec0a583a1273609e44c384b726de0e7c3ca849d01460894219884109061604229829307662d92029c7730076052c1cf83a1120d00ee25b814b0146014c01186cd0ee60a2c039808f0006270c1cf819d0d9600ec0428807081601d40378079090a015203ac72126de1dcc1cf81c505ca06ac10a807480ab0dc402a81171a7d023e0118c7502bd02160a583a100e60dc428d8c750d4101d61d0928f099901ce0a583a1027901be40390e31e9e19849584055938607d48ec866080a70a2c9cd403184c20fec100402b995230e2009c0ab0f0200ac029813700e601d43b68013119a146c967864b287a0a4c25c82630ed20464054401380a61db4011878100622b2c015813700e601d4009800d189e33fc60384011026202402a851b15e6225432583cd0de61c041318c7b044233dc0918119185e4fd49b98c6b055a02a401e82f1097e0d7410740558f0200ac0118031159600340098cff0802204c404881b1022301c029813700ea01541e6812318f6151c44a870119ee4dcc9fc82ad092a00f44c091f3097d01563c0802b004600c4565800d002633fc200881b0f8a01cc6278053026e2c940a881fb052633da018c053026e01cc011808500aa027401885470efa03f420b809e806301cc03a813700a6021404e8769095e1af4149876d0061015602a8053026e01cc03a80130046) (ReplayFast.packedGroup 6 0x4ac1cd8065191a0124639802d29d232142b589cb11062cec404876f0a8e247433a82f5244e4b3c64380b5114e0bfc170927f0ba60bac07280db0c9a0d1c20983d4805b00dc5f1803f01560e6c61c818d025601246398c8d00ca004c5278055191200b41fd81e3190e1bec0198085191d00ce01b81e3190e1bec0ef81dd03a21b1c055839b18722e240098a4f00aa26cc4d7876f0e0e19d42f6896505120b8c03b859f00663204065851d23c6366c2b48ed300fa03a4443888308761f7440482ab075e178c1838305250d00b63638c8900a61dbc33a82f505ce0bac37e802d1085014e073805517c6323c0368c80809330e41e686911676039c040404189ae3c6a01fc03719122c6c01f80410f5a222402980650091014e01b93fb12ae323a024cc8d0d1e11fca7493e1190d010601b8b1b002600fc6448a4f190203246ea822902560194620403f802600dc58d8a4f17122af4041803f0952320201fc037157a2c6c6448013149e2e243d587a90f5a1eec3e0888927f63c6c6478c8d0d7a1a1428c8c3903620ffc06988f5190d00de0098037007e0dc402080490346014c5ce8a5d15a6020c0bf80b680a7014c2428013008201240d1803f06e2015c1f6881b0f5e017c039959c80bf12a404f40578026068c3ce8193164d014e00980410092068c01f868114722954029805714be1d94472828714b5015e51783710d7a0e7452483ed10361f1433a81970a961c045268a5b0a4a2aa2029ca55145e28e43bb834d14c2367c297881b00ae1f1452d80530d7a0e745248aa9149a19d441c405394b628e45308d9f102e218c51783a914be0ca4163853514b250bc24a87f9287e017a024c041007e0dc4009839f00a612140248a3914aa295c52f88491036204463a8a61066a0c6c52d404980a631d40208053007e0e6c1b8825b07da206c0098485073e1ebc04987650116026434e825b0eee4b0418d851b06122cac0248cb481332c540248c4280a700fc1cf804106e200dc0098a5d165a3374424881b00a6337c0248cb680a700dc0208b2d007e0e7c66e83711092206c0298cd30026297465b8bb91271014e3b786811239010602988f7006e00fc65b839f19ba0dc40098a5d04b61d2440d87af0082159c5fc404180a623dc01b803f013232dc0208cdf079a31dc3b78651073e33741b8801314ba096c3a488131012206c3d7826101ce03ac4ad8c2903c6334c5fc86fb019609fc086835f00f60cec124829b1125010647b839f19ba0dc40098a5d04b61d2440a88ad0736312c03282610d3a0104669887703c603040b2895a8133004c01b805311ee297401f839f00ca06341b88cc311de01ec9304053806e23e465b803711f22e740098a5d15a6020c48a803f06e202641d480f119be014c4594099806e23e45ce801314ba2b4c0418915007e0dc41ce8cdd0e92014e40d87af021a032c5fc403f807e02ac152403f807e1b2c005876500a600dc00982a5270602bc17f825b0e92204c4048099165a02e466180ed014102e612d8651196e032434d8229059a337c3b7854b05ce31dc37981d28133121404c40b7965a12a465b409fa47e32c2039c073159a020c5cb403f80a6004c01f830f14bd00fe0298037007e0c3c66e403f813e02ac24285452872002c01f409f84b600dc04f800b19ba12140bf8092813f0c3c029c03700261af4152818d015e027c0298cdc815f06340298a5c813f1d9415280ab0d7a002c01b825b013e1d24242881b196e2cb43d780c909521a6c03d822903960534a7140ab831a02aa04fc2a501330634112805384d2008c0e64051959a100c54a403f80262e8452f8ce525963654662403780a200fc0c680ab006d0146152803f807e014434288fc80a30144466851b007e1a04009805301322bcc3b7855d05ce1c042fb815681331dbc1e68675037e0b9c37e818d02da498404b88430dd61302029c25f0ed601441f8881b11163a6c01f870f0aba004c363835f06c2507c46e809f18c61cc402983cd05ea498441a817a806f097c3b5805107e2206c4458e9b119a00fc2ae80b7006e1b1c029887318c500de05b851b0ede1a049c180af01320c5c01b82e70e0217dc0688d04815f0c7401b854a8133130c48e824280a30dc405b800a807f00fc028818d01320dc4055c0050869026602880130ed6022c2ae89531d360264631803f00a2063493080130ed6022c466851f0a36254c0b68d4b03de227465a405180261dac045855d00a2002c4a983eb1d3501463b986bd00a20dc434286e880a3004c3b5808b119a254c28f8cb500261dac04589530aba4f844e8403f80261dac045938b0aba014401f80ab14de0e4c4a98d8c807f004c3b5808b27161574005803f119a3a6c26e897527c22ca2055c0130ed6022c0558975260902ae04c83710006004c3b5808b2716157405780ab016f1af418740af8ffe4652055c05106f62c6204cc00300261dac045855d119a146c0559195013102ae46680a98a3e254c65a408b81162982050c92d17f1027e101808a81272cc465d80731989022e0458ba304b632f40498ad90d66020c44b83f111de08ac40b881b198e1eec3d78485036612a404f89891666336435d84a7283214f423c85068127022c04983711c2d024e65e808b0006096c1f8881b0f5e024c66f809f119a336443b83c68127121447b8cc700e6)))) (q (q (ReplayFast.packedGroup 6 0x34039401382760ea41d383c929fa05bc03e400f801e004600288be801f482c242800f190200444668cb68023003c9058005254e53043858485172a146c00186810d0a0be407188e3068600c444a802b014a00fc1d1400f801e0014a6080030d0a0be407188e3250647cc708400f8052482c2428f6a8013001c002c0030d0200dc0028009008e002c00781830016023a007c06100174c9404983dd000a002402180470016003c008801319022c941b8807b0ffa00b2009cb8311d20e0a008c0050012005400880130ee61a140894013801e32040028b2500160dc403d802d00262332016cc811a0201243b2822317e1004e28d80050012011c02184c08023002c11286510b1a120a007c003000a00240238681001e00dc469400fa64a002c112847d0c42001400480150d0e06e40fe89cf0131002e992800507ba1ddc24292c10016482c227853716c9002e342800b264a001400480470d0200dc3a0855d033a000c32e8477004a003c2e080b300061a043698404801f002c2428777000a0024023801500061a0400784730022155c0429018801f4c9434280050012003c310800b00061a040238073002600442ab90188027000c340802508ee4c943bb92c1090a00147219251009a16242818c750102054c202400f85ea4c9433a87772582070c002800907ba024c015800f0a16106a007c23b001e0bc2008c0030d021a8a005c005164a4c9413a8c810eee4b0428d83710015003e1dc83d7105207aa005c04b16490026342922300ce4c94009802d044a025403581b9069e010470b80090d0200dc3a0819d0006002c00880631fa6003cab1406ba446019c0358098808300b4112922300ce025403593250c4206e404c402d85ea4c94911806b012602b4134831b2446019c99289f90179004e911806700d60f7404993251546160417a80ad002600b4112826913f100b617a922300d61f6c01b932500063094020802d00e618aa04ac65104310106992802d1c2e000c5d080a1008100b60e082fa800b4c9400680048007000c016408b991e337c3b5808a81231dcc1ce81c4810f13ec0018006804717d436990a2802300448608037000d00469418087000e518c37686b5013a004425b831f03ea4c9425a80231a1a318ca96862b08d2076a043c007138a518c35a86ed02fa08245d0408581de46ba025c04b07da206c039924080ff012c65d8765012a2fc202cc02311ee31d4428402384d2008c02c81cc80470704011806880eb14fc8ca40579b8e4e6c37681970dda000c57780a3259e146c35c876d079e0f2c1a18345026a015c37683452702089202bc6ed014602d41b882c100ea01a424280731af2059c02b85ef11c6112408f40759596027c537815b157901c616e854107964e0425d828b250605245778071259d0136120804c80e3028c1a5406d8146239201dc03b2179019618c807e809b01c4043403f80d2003647b8261001a082c1128651007e0e6c1e783c905ea041c10a83fb03161a1c026848302f604b42e68430809b14f4301403f91ee08942c6803f001a082c130891e807f04241d0809107a500f63438236801b00f40b688f7009a00343b782250ca20c9404280b9098100f647b83cf000605b41b88261010a087c0f083d306860e6c01f95631ed626043428075007a3e240238d04807f05b41b88261043e07841e983a100ca46546ff83ef102620240458343010a01b466e8bf918ee334c9b98685055a00fc851406da32a02a201ec16d009a09841e483250fb6087c036806b007a0bd2026c16d04c20f4c0f08003043d01064ff83f30da900ce05b8b251812031c0204003846a01a417a8653051a36b4103821704221a1c0018033017e16fc1fd895b124e0f2411280b10356476414c861705b6013437040b1813202c431f40bf80660a346d6824124c100ce03480030d0e08d417a8dad074e00cc03482f50ca616fc1ae8361013202c42f3403180560e92009c0130061022e009808a80f3004c03c40bd8026065205dc01301a9024600981168037006c04840b98026057a05bc01303ad02d600d85a0815f004c16540ab80260d4a050c0130991027e00981a28137006c0b1409980260af204bc0130919024e0098096811b004c28640858026251a040c01b0c7101f6009831480ef004c16c407380260dfa037c0132b3901b600d837c80bf006c0824057802609b202ac013147d014e0098a448097004c52a40498026298a020c01314c900fe5b486d30be900de9928037239e36443764037808a0f8405f80450302004c50382ef121625ac141826104d24b548f682fd0b020af400482c9136a0f2c046400d801a038401680030a8a0bd41088207079e0e941d4895b0067041c112402d801a001c00280e08057004c01b802d0066026c2428c831712293c55e808301da015408887a7008221bc64086750056323c5f18681019618a47b6804b1f1900ae2a28b1b007e00ac0cb82270e02321a020c013006e00b401984d8807f1ddc340891d0796321c3608dbd18e500ce2428a4f1902320c02a88f7163603249e387a710de31d447b8b1b191e0cd4037402d805a00cc095800a8067004c016837109b100b601f803700262e245278c8917c601540168abd0106010464680f1191e1d7408a8c80805b00dc0098a4f00aa322401f868111ce0634055816d04c2) (ReplayFast.packedGroup 5 0x4c8f991cf23da005400c800f00161a1400087732bb64e6c1b3811313760e3c11240138012270c00586850002000c34080250d0e19d48f9828123da473c4eb8583002a006428784052936016c00782c11b8e163c1918db2801f00c4004400b80161a040008009000611dc4e180030d02084a005c00b1902549c65b88f7090a01cc63a80aa8017003c00588f91649003e565800906e232040098c81011a2b2c0048371001d002e004932500160d0c0378f868017002c00483a30d7a07b401e82a307b5004e74d80ae801701bc002800902763e1a003c16717290006004800b00260e840038685090a0dc40008bf917e2558c0aa8529058a2bbc04540138002001c242802b06e20e8c0068b0b1a7e2f4c5fc8bf10c5a2f8a007c3ed10361ebc74d87bd27da0122005c007090a00041b88bf917e21874005800d0f11002e1b89562800f00045f8800100a600045f982250eee0024000843716a200ac5ec81851796001c00593ad089e007c218400b97c62d44076806d053e2ffc03b875f11ee225c0284007844a482c342865300022d44002800b000e000c04c88db003a238c293810300ee026c017400b80120bd4329920b0016236c30b803d0e76004c17880ff089e08ec342800f002e0e941ad84cc802f482c17a86530016236c30b82f101fe113c01e873b00261a04149813c802737c41d4400f800601d46bf83d300ca0312005c04f24160bd400583a907461dcc007400b809e1a0400589030a12497406f400b80260e9417a920b002e1ae44e786b70016008471284cc802f004c1d28773009e1644341819e80270bd4905835f06ae0a5c005803d08aa1332005d25d04c2036a003c00706861e5a003c0070f2e1c64941804505061604228801f1e6a006c70840018012002c00040118d02000c2fa90a30046526c0198fd0801f08c42ad87f10e020f4a000c681001e000c008868516d21a1c01580010186260c2e08013002e0e8c006813d004e192a00bc6cb0d02000c27d8b690cba0ca419b83a1091217d403785e91142226ca2f83810c5200ea009c68100062da42e084fb00ba0fe41d383a5001a0d1419b807323960a4424485f51f9e3f8c7e882710c0a04bc34682b10f050006340800f0006004401584fb0672004c1d383a5001a0d1419b8073052217d47f180011fa1004e00780110d02000c3428b6900560bd416b865d09f61d042f581f323b2260c2e08339006a0992008c00f06860a048f68581002e114423e802b13a60262007c011001e482c00292a729821c2c2428e510d021a1c34282f9007a002400986bb058200a41d1834307962744045823f1a69004e00280130053)) (q (ReplayFast.packedGroup 4 0x13fc5cd401b801e002400c8681003a1a142428135002a0d0c0018dc7012e006c04882e5003e3f8c010807916ca2f746968083010d00862a08894803f0074242809700e50076007800900320e7409a80150002089414c801b0d0a006400595db1669006600c800880370024007801786861a1400080030d0254944718461186d00565f8806f159600249928015002e006601583a6802f12143bb8c8100120dc412b800f07da206c3d7834500e2227c59280bb001e1a040048343010e0dac34295251bc201e200ac00f0d0200241a19325010e0dac0058685002a576c4dd40158436051a007c00f0d0a00241d482df0745003e004800f0061004e2309100801f003c0028013002a000c01383250d021a149cd80de802b0004001868111a5004e0028009033a003c0058003002615743bb8059258209a433a91cb26de04a401381450d96310c079879a8027089433a80050012003c0058001001a00549b7928f0906005c0098c630a2612c433a868101bd004e004800d0d0e1a141b880010d02009c6e3811d0e56145c0094017814e00560048687002a00c400786810d0a16e4004800d00021634373803913da022200ac009001a19d4002800f00161a141b880010d0212dc25a805f0a26120c63188931b8e2254288801385420372007c0091386) (q (ReplayFast.packedGroup 3 0x54004800d000a001c1cd83430d0a000400182250532004603988e28017002400a800b001a3634004800f002a00340058b2519020e84960851b00fd002e0058009001e001400b800680170014004800f002a0d1419b83a106d6004c005801117f9004e00180010d021a14004800f0686234c00a800d00e6195a008c00f0012005401f83a10686000c34082910022021a005c009001e0d0c005800100061a0436990eb00263f92003c0150012003400783a117420dc45ca800700aa2e2458084850eca03240ff8b96802b006c02a86810d0a003c00c801b003a121400a80bb16a22e5c02b83cf11ca032c07684071602) (ReplayFast.packedGroup 1 0x34800300121a140078343002a0e6c0038005001a0d1494786870016000496082690e4219cc0084001801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33686 : (runProg 6 (evenMask 217) (s33686,get4 s33686 0) p33686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h84 h86 h88 h94 h96 h100 h102 h104 h106 h108 h122
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33686 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,Z6979,(R u1 Z3 1)⟩,⟨(R Z697 u30 30),Z4676,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5382 u86 86) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2701 49),(R Z6198 u18 18),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z155,Z3756,(R Z7171 u122 122),Z155⟩,⟨(R (R Z912 u84 84) u86 86),(R (R Z4926 u84 84) u96 96),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u104 Z2010 104),(R (R (R (R Z5708 u36 36) u96 96) u100 100) u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6415,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 Z341 79),Z4052,(R (R Z7292 u18 18) u122 122),(R u79 Z341 79)⟩,⟨Z1236,(R (R (R Z5063 u36 36) u84 84) u100 100),Z1236,Z1236⟩,⟨Z2326,(R Z5812 u102 102),Z2326,Z2326⟩,⟨(R u127 Z3153 127),(R Z6610 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4390,(R (R Z7681 u108 108) u122 122),(R u15 Z518 15)⟩,⟨Z1402,(R Z5245 u84 84),Z1402,Z1402⟩,⟨(R u113 Z2526 113),Z6043,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3320,(R Z6754 u18 18),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3632,Z7013,(R u65 Z25 65)⟩,⟨(R u15 Z726 15),Z4724,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1786 u36 36),(R (R Z5421 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2755,(R Z6223 u18 18),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z195 1),Z3797,(R Z7196 u18 18),(R u1 Z195 1)⟩,⟨Z969,(R Z4951 u86 86),Z969,Z969⟩,⟨(R Z2105 u42 42),(R Z5743 u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2983,Z6472,Z2983,Z2983⟩⟩,⟨⟨(R u88 Z393 88),Z4114,Z7424,(R u88 Z393 88)⟩,⟨Z1283,(R Z5146 u96 96),Z1283,Z1283⟩,⟨Z2352,Z5864,Z2352,Z2352⟩,⟨(R u94 Z3213 94),Z6663,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z574,Z4490,(R Z7760 u108 108),Z574⟩,⟨Z1436,(R (R (R Z5275 u36 36) u84 84) u100 100),Z1436,Z1436⟩,⟨(R u49 Z2542 49),Z6087,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3375,Z6816,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3668,(R Z7043 u18 18),(R u65 Z62 65)⟩,⟨(R u79 Z751 79),(R (R Z4775 u84 84) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1893,(R Z5540 u96 96),Z1893,Z1893⟩,⟨(R (R Z2805 u86 86) u102 102),Z6259,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z247,Z3848,(R Z7228 u18 18),Z247⟩,⟨Z1069,(R Z5007 u96 96),Z1069,Z1069⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R Z5763 u36 36) u100 100),(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,⟨(R u127 Z3057 127),Z6547,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4199 u84 84),Z7589,(R u65 Z446 65)⟩,⟨Z1322,Z5179,Z1322,Z1322⟩,⟨(R u106 Z2386 106),(R Z5962 u18 18),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3252 127),(R (R Z6688 u108 108) u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z605,(R Z4550 u96 96),(R Z7846 u108 108),Z605⟩,⟨Z1491,(R Z5309 u84 84),Z1491,Z1491⟩,⟨(R u49 Z2597 49),Z6123,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3452,Z6889,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3718,Z7101,(R u1 Z103 1)⟩,⟨(R u79 Z785 79),(R (R Z4867 u36 36) u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1934,(R Z5607 u96 96),Z1934,Z1934⟩,⟨Z2870,Z6311,Z2870,Z2870⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3886,(R Z7263 u18 18),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1153 u24 24),(R Z5026 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2252,(R (R Z5786 u36 36) u100 100),Z2252,Z2252⟩,⟨Z3096,Z6572,Z3096,Z3096⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4278 u86 86) u102 102),(R (R Z7626 u108 108) u122 122),(R u106 Z489 106)⟩,⟨Z1377,(R Z5209 u84 84),Z1377,Z1377⟩,⟨Z2467,(R Z6012 u108 108),Z2467,Z2467⟩,⟨(R u63 Z3269 63),Z6718,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4600 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5359 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2654,Z6160,Z2654,Z2654⟩,⟨Z3519,(R Z6914 u18 18),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3589,Z6993,(R u1 Z7 1)⟩,⟨Z706,Z4686,Z706,Z706⟩,⟨(R (R Z1733 u36 36) u42 42),(R (R Z5388 u86 86) u102 102),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u49 Z2719 49),(R Z6203 u18 18),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z165 u36 36),Z3761,(R Z7176 u18 18),(R Z165 u36 36)⟩,⟨Z917,(R Z4933 u84 84),Z917,Z917⟩,⟨(R u104 Z2066 104),(R (R (R Z5713 u36 36) u96 96) u100 100),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2912,Z6435,Z2912,Z2912⟩⟩,⟨⟨Z349,Z4074,Z7330,Z349⟩,⟨Z1247,(R Z5072 u84 84),Z1247,Z1247⟩,⟨Z2330,(R Z5816 u102 102),Z2330,Z2330⟩,⟨(R u127 Z3165 127),Z6616,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4422,(R Z7686 u122 122),(R u79 Z539 79)⟩,⟨Z1406,(R (R (R (R Z5258 u36 36) u84 84) u96 96) u100 100),Z1406,Z1406⟩,⟨(R u113 Z2530 113),Z6062,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3325,(R Z6760 u18 18),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,(R Z7027 u108 108),(R u65 Z29 65)⟩,⟨(R u15 Z732 15),Z4733,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1791,(R (R Z5469 u36 36) u100 100),Z1791,Z1791⟩,⟨Z2773,(R Z6228 u18 18),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z211 1),Z3814,(R Z7200 u18 18),(R u1 Z211 1)⟩,⟨Z990,(R (R Z4969 u36 36) u100 100),Z990,Z990⟩,⟨(R u106 Z2112 106),(R Z5748 u96 96),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2990 u42 42),Z6480,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z406,Z4140,(R Z7433 u122 122),Z406⟩,⟨Z1288,(R (R Z5151 u36 36) u100 100),Z1288,Z1288⟩,⟨Z2362,Z5872,Z2362,Z2362⟩,⟨(R u94 Z3223 94),(R Z6672 u122 122),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z583,Z4502,Z7766,Z583⟩,⟨(R (R Z1446 u84 84) u96 96),(R (R Z5281 u84 84) u102 102),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u49 Z2547 49),Z6095,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3393,Z6826,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3680,(R Z7050 u18 18),(R u65 Z66 65)⟩,⟨(R u79 Z755 79),(R (R Z4816 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1911,(R (R Z5546 u36 36) u100 100),Z1911,Z1911⟩,⟨(R u63 Z2826 63),Z6272,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z262,Z3864,(R (R Z7233 u18 18) u108 108),Z262⟩,⟨(R Z1074 u86 86),(R Z5011 u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2198,(R (R Z5774 u36 36) u100 100),Z2198,Z2198⟩,⟨Z3068,Z6555,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4218 u84 84) u102 102),Z7594,(R u65 Z452 65)⟩,⟨(R u94 Z1331 94),Z5189,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R Z2398 u102 102),Z5967,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3256 127),Z6696,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4560 u36 36) u100 100),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u94 Z1532 94),(R (R Z5316 u86 86) u96 96),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u49 Z2610 49),Z6135,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3460,Z6899,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3726,Z7108,(R u65 Z116 65)⟩,⟨(R u79 Z791 79),Z4895,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1944,(R (R Z5615 u36 36) u100 100),Z1944,Z1944⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6330 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z302 15),(R Z3982 u84 84),(R Z7270 u18 18),(R u15 Z302 15)⟩,⟨(R u88 Z1159 88),Z5031,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2265 u42 42),(R Z5791 u102 102),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R Z3119 u122 122),(R Z6583 u108 108),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z496,(R Z4298 u86 86),(R Z7647 u108 108),Z496⟩,⟨Z1389,(R Z5222 u84 84),Z1389,Z1389⟩,⟨(R Z2478 u40 40),Z6020,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3273 63),(R Z6726 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4610 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5369 u86 86) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2668 u36 36),(R Z6170 u18 18),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3528,Z6920,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,Z6998,(R u1 Z15 1)⟩,⟨(R u94 Z711 94),Z4696,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1737 u42 42),(R Z5404 u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2733 113),(R Z6212 u18 18),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z178,Z3765,(R Z7184 u18 18),Z178⟩,⟨Z940,(R Z4939 u86 86),Z940,Z940⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R (R Z5719 u96 96) u102 102),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u113 Z2952 113),(R Z6448 u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4084 u36 36) u100 100),(R Z7357 u108 108),(R (R Z378 u24 24) u40 40)⟩,⟨Z1260,(R Z5086 u86 86),Z1260,Z1260⟩,⟨Z2342,Z5833,Z2342,Z2342⟩,⟨Z3182,Z6624,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z550 79),Z4438,Z7742,(R u79 Z550 79)⟩,⟨Z1410,(R (R Z5266 u84 84) u96 96),Z1410,Z1410⟩,⟨(R u113 Z2534 113),Z6068,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3342,Z6767,Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,Z7032,(R u65 Z34 65)⟩,⟨(R u79 Z743 79),Z4746,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1814 u100 100),(R Z5510 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2778,Z6234,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z226 65),Z3827,(R Z7218 u18 18),(R u65 Z226 65)⟩,⟨Z1031,(R Z4980 u96 96),Z1031,Z1031⟩,⟨(R u106 Z2167 106),(R (R (R Z5753 u36 36) u100 100) u102 102),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3024 63),(R Z6491 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4168,Z7569,(R u1 Z415 1)⟩,⟨Z1304,(R (R Z5155 u36 36) u100 100),Z1304,Z1304⟩,⟨(R Z2369 u42 42),Z5906,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3237 63),(R Z6678 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z589,(R (R (R Z4514 u36 36) u96 96) u100 100),Z7806,Z589⟩,⟨(R Z1471 u30 30),(R Z5288 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2571 113),(R Z6100 u122 122),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3399,(R Z6843 u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3688,(R Z7067 u122 122),(R u65 Z70 65)⟩,⟨(R u15 Z761 15),(R (R Z4850 u96 96) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1920 u102 102),Z5573,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2840 127),Z6282,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z269,Z3874,(R (R Z7237 u18 18) u122 122),Z269⟩,⟨(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R Z5016 u36 36) u100 100),(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R (R Z1098 u18 18) u24 24) u30 30)⟩,⟨Z2235,(R (R Z5778 u36 36) u100 100),Z2235,Z2235⟩,⟨Z3083,Z6560,Z3083,Z3083⟩⟩,⟨⟨Z471,(R Z4242 u84 84),(R Z7604 u122 122),Z471⟩,⟨Z1344,(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),Z1344,Z1344⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5992,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),(R Z6706 u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z618,(R (R Z4574 u36 36) u100 100),Z618,Z618⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R Z5329 u86 86) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,⟨(R u113 Z2624 113),Z6147,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3467,(R Z6904 u18 18),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3735,(R Z7117 u122 122),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4912 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1989,Z5648,Z1989,Z1989⟩,⟨(R u104 Z2891 104),Z6344,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4010 u36 36) u100 100),(R (R Z7284 u18 18) u108 108),(R u15 Z317 15)⟩,⟨Z1181,Z5043,Z1181,Z1181⟩,⟨Z2300,(R Z5803 u102 102),Z2300,Z2300⟩,⟨(R (R Z3123 u108 108) u122 122),Z6591,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4308 u86 86),(R Z7655 u108 108),(R u106 Z500 106)⟩,⟨Z1394,(R Z5231 u84 84),Z1394,Z1394⟩,⟨(R Z2503 u108 108),Z6031,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3293 127),Z6736,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z682,Z4628,Z682,Z682⟩,⟨(R Z1629 u30 30),(R (R (R (R Z5373 u36 36) u86 86) u100 100) u102 102),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2684,(R Z6176 u18 18),Z2684,Z2684⟩,⟨Z3538,Z6969,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,Z7007,(R u65 Z21 65)⟩,⟨Z715,Z4710,Z715,Z715⟩,⟨Z1782,(R Z5413 u86 86),Z1782,Z1782⟩,⟨(R u113 Z2744 113),(R Z6218 u18 18),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3773,(R Z7189 u18 18),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z964 u84 84),(R Z4946 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2096,(R (R Z5723 u96 96) u102 102),Z2096,Z2096⟩,⟨(R u113 Z2958 113),Z6459,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4104,(R (R Z7391 u108 108) u122 122),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1267,(R (R Z5117 u36 36) u100 100),Z1267,Z1267⟩,⟨Z2347,Z5856,Z2347,Z2347⟩,⟨(R Z3200 u30 30),(R Z6655 u108 108),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z557 79),Z4456,Z7746,(R u79 Z557 79)⟩,⟨Z1414,(R (R (R Z5271 u36 36) u84 84) u100 100),Z1414,Z1414⟩,⟨(R u113 Z2538 113),Z6080,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3355,Z6808,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,(R Z7037 u18 18),(R u1 Z39 1)⟩,⟨(R u79 Z747 79),(R (R Z4758 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1873,(R (R (R Z5532 u36 36) u96 96) u100 100),Z1873,Z1873⟩,⟨(R Z2801 u86 86),Z6248,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z237 65),Z3832,(R Z7223 u18 18),(R u65 Z237 65)⟩,⟨Z1049,Z4989,Z1049,Z1049⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R Z5758 u36 36) u100 100) u102 102),(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,⟨(R u127 Z3049 127),Z6536,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4184,Z7575,(R u65 Z434 65)⟩,⟨Z1316,(R Z5163 u102 102),Z1316,Z1316⟩,⟨Z2378,Z5955,Z2378,Z2378⟩,⟨(R u127 Z3248 127),(R Z6683 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z594,(R Z4534 u96 96),Z7813,Z594⟩,⟨(R u94 Z1481 94),(R Z5303 u84 84),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2593 u122 122),Z6106,(R Z2593 u122 122),(R Z2593 u122 122)⟩,⟨Z3420,(R Z6876 u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3703,Z7095,(R u1 Z89 1)⟩,⟨(R u15 Z765 15),(R (R Z4862 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1930,(R (R (R Z5598 u36 36) u96 96) u100 100),Z1930,Z1930⟩,⟨(R u127 Z2852 127),(R Z6291 u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z284,Z3880,(R (R Z7252 u18 18) u108 108),Z284⟩,⟨Z1141,(R (R Z5020 u36 36) u100 100),Z1141,Z1141⟩,⟨(R Z2240 u108 108),(R (R Z5782 u36 36) u100 100),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3088,(R Z6566 u122 122),Z3088,Z3088⟩⟩,⟨⟨(R Z484 u42 42),(R Z4266 u86 86),Z7620,(R Z484 u42 42)⟩,⟨Z1370,(R (R Z5205 u84 84) u86 86),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6000,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3265 63),(R Z6712 u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4584 u36 36) u100 100),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u113 Z2635 113),(R Z6152 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3505,(R Z6909 u18 18),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z139,Z3742,(R Z7136 u122 122),Z139⟩,⟨(R u113 (R u65 Z856 65) 113),Z4920,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2004 104),(R (R Z5670 u36 36) u100 100),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2897 104),Z6409,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u79 Z331 79),Z4036,(R Z7288 u18 18),(R u79 Z331 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5051,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2314,(R Z5808 u102 102),Z2314,Z2314⟩,⟨(R u63 Z3136 63),(R Z6599 u122 122),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u106 Z504 106),Z4356,Z7665,(R u106 Z504 106)⟩,⟨Z1398,(R (R (R Z5237 u36 36) u84 84) u100 100),Z1398,Z1398⟩,⟨(R u49 Z2518 49),(R Z6036 u18 18),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3316 u96 96),(R Z6748 u18 18),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z693,Z4638,Z693,Z693⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5378 u36 36) u86 86) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6188 u18 18),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3560,Z6974,Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3577,Z6980,(R u1 Z4 1)⟩,⟨Z702,Z4678,Z702,Z702⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5384 u86 86) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6199 u18 18),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z158,Z3758,(R Z7172 u122 122),Z158⟩,⟨(R (R Z913 u84 84) u86 86),(R (R (R Z4927 u36 36) u84 84) u100 100),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2029,(R (R (R Z5709 u36 36) u96 96) u100 100),Z2029,Z2029⟩,⟨(R u88 Z2903 88),Z6416,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4058 u86 86),Z7295,(R u79 Z343 79)⟩,⟨Z1238,(R (R Z5064 u84 84) u102 102),Z1238,Z1238⟩,⟨Z2327,(R Z5813 u102 102),Z2327,Z2327⟩,⟨(R u127 Z3154 127),(R Z6611 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4400,Z7682,(R u15 Z519 15)⟩,⟨Z1403,(R (R (R Z5248 u36 36) u84 84) u100 100),Z1403,Z1403⟩,⟨(R u113 Z2527 113),Z6044,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3322,(R Z6755 u18 18),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3633,Z7014,(R u65 Z26 65)⟩,⟨(R u15 Z727 15),Z4726,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1787 u36 36),Z5441,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2767,(R Z6224 u18 18),Z2767,Z2767⟩⟩,⟨⟨(R u1 Z200 1),Z3799,(R (R Z7197 u18 18) u108 108),(R u1 Z200 1)⟩,⟨Z978,(R Z4955 u96 96),Z978,Z978⟩,⟨(R Z2107 u42 42),(R Z5744 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2986 u42 42),(R Z6474 u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4116,(R Z7429 u108 108),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1285,(R Z5147 u96 96),Z1285,Z1285⟩,⟨Z2356,Z5865,Z2356,Z2356⟩,⟨Z3217,Z6664,Z3217,Z3217⟩⟩,⟨⟨Z579,Z4492,(R Z7761 u108 108),Z579⟩,⟨(R (R Z1441 u84 84) u96 96),(R (R (R Z5276 u36 36) u84 84) u100 100),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u49 Z2543 49),Z6088,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3376,(R Z6817 u122 122),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3671,(R Z7044 u18 18),(R u65 Z63 65)⟩,⟨(R u79 Z752 79),(R (R Z4788 u86 86) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1894,(R (R (R Z5542 u36 36) u100 100) u102 102),Z1894,Z1894⟩,⟨Z2806,Z6260,Z2806,Z2806⟩⟩,⟨⟨Z249,Z3854,(R Z7229 u18 18),Z249⟩,⟨(R Z1070 u86 86),(R Z5008 u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2189,(R (R Z5764 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u127 Z3061 127),Z6548,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4210 u84 84) u96 96),Z7591,(R u65 Z447 65)⟩,⟨(R u94 Z1325 94),Z5182,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u106 Z2387 106),(R Z5963 u18 18),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3253 127),Z6691,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z608,(R (R (R Z4553 u36 36) u100 100) u102 102),(R (R Z7848 u108 108) u122 122),Z608⟩,⟨Z1492,(R Z5310 u84 84),Z1492,Z1492⟩,⟨(R u49 Z2598 49),Z6124,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3455,Z6891,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R Z7102 u108 108),(R u1 Z104 1)⟩,⟨(R u79 Z786 79),(R Z4872 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1941,(R (R (R Z5608 u36 36) u100 100) u102 102),Z1941,Z1941⟩,⟨(R Z2881 u24 24),Z6312,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3974,(R (R Z7264 u18 18) u122 122),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1154 u24 24),(R Z5027 u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2261,(R (R Z5787 u36 36) u100 100),Z2261,Z2261⟩,⟨Z3106,Z6579,Z3106,Z3106⟩⟩,⟨⟨Z491,(R Z4282 u86 86),Z7627,Z491⟩,⟨Z1381,(R Z5210 u84 84),Z1381,Z1381⟩,⟨(R Z2475 u40 40),Z6015,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3270 63),Z6719,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4605 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R (R Z5363 u36 36) u86 86) u96 96) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2656,Z6163,Z2656,Z2656⟩,⟨Z3521,(R Z6915 u18 18),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3591,Z6995,(R u1 Z8 1)⟩,⟨(R u94 Z707 94),Z4688,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R (R Z1734 u36 36) u42 42),(R (R Z5389 u86 86) u102 102),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u113 Z2727 113),(R Z6204 u18 18),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3762,(R Z7178 u18 18),(R Z166 u36 36)⟩,⟨Z922,(R Z4934 u84 84),Z922,Z922⟩,⟨(R u104 Z2076 104),(R (R (R Z5714 u36 36) u96 96) u100 100),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u49 Z2920 49),Z6436,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z353,(R Z4078 u96 96),Z7333,Z353⟩,⟨Z1251,(R (R (R Z5078 u36 36) u86 86) u100 100),Z1251,Z1251⟩,⟨Z2331,Z5823,Z2331,Z2331⟩,⟨(R u127 Z3166 127),Z6619,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4424,(R Z7687 u122 122),(R u79 Z543 79)⟩,⟨Z1407,(R (R (R Z5259 u84 84) u96 96) u102 102),Z1407,Z1407⟩,⟨(R u113 Z2531 113),Z6063,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3326,(R Z6761 u18 18),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R Z7028 u108 108),(R u65 Z30 65)⟩,⟨(R u15 Z735 15),(R Z4735 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1809,(R (R Z5471 u36 36) u100 100),Z1809,Z1809⟩,⟨Z2774,(R (R Z6230 u18 18) u122 122),Z2774,Z2774⟩⟩,⟨⟨(R u1 Z213 1),Z3816,(R (R Z7201 u18 18) u122 122),(R u1 Z213 1)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z4970 u102 102),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u106 Z2113 106),(R Z5749 u96 96),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z2991 u42 42),Z6484,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4146 u96 96),Z7451,(R u1 Z408 1)⟩,⟨Z1291,(R (R Z5152 u36 36) u100 100),Z1291,Z1291⟩,⟨Z2363,Z5882,Z2363,Z2363⟩,⟨(R Z3224 u122 122),(R Z6674 u108 108),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z584,Z4506,(R Z7767 u122 122),Z584⟩,⟨Z1447,(R (R Z5282 u84 84) u102 102),Z1447,Z1447⟩,⟨(R u49 Z2549 49),Z6096,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3394,Z6827,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3682,(R Z7051 u18 18),(R u65 Z67 65)⟩,⟨(R u79 Z757 79),Z4836,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1912,(R (R Z5547 u36 36) u100 100),Z1912,Z1912⟩,⟨Z2829,(R Z6276 u108 108),Z2829,Z2829⟩⟩,⟨⟨Z263,Z3866,(R Z7234 u18 18),Z263⟩,⟨Z1075,(R (R (R Z5012 u36 36) u100 100) u102 102),Z1075,Z1075⟩,⟨Z2212,(R (R Z5775 u36 36) u100 100),Z2212,Z2212⟩,⟨Z3071,Z6556,Z3071,Z3071⟩⟩,⟨⟨Z455,(R Z4232 u84 84),Z7595,Z455⟩,⟨(R Z1338 u122 122),(R (R Z5194 u84 84) u86 86),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2401,Z5968,Z2401,Z2401⟩,⟨(R u127 Z3257 127),(R Z6700 u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4565 u36 36) u100 100),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u94 Z1533 94),(R (R (R Z5317 u36 36) u86 86) u100 100),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u113 Z2621 113),Z6136,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3462,(R Z6900 u122 122),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3727,(R Z7113 u108 108),(R u65 Z117 65)⟩,⟨(R u79 Z793 79),Z4907,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1946 u40 40),(R Z5621 u102 102),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6332 u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3986 u86 86),(R (R Z7271 u18 18) u122 122),(R u15 Z308 15)⟩,⟨(R u88 Z1161 88),Z5032,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5792 u102 102),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6584 u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z497,(R Z4300 u86 86),Z7648,Z497⟩,⟨Z1390,(R (R Z5224 u84 84) u96 96),Z1390,Z1390⟩,⟨(R Z2479 u40 40),Z6023,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3274 63),Z6728,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z669,(R Z4613 u102 102),Z669,Z669⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5370 u86 86) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2670 u36 36),(R Z6172 u18 18),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3531,Z6929,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,Z6999,(R u1 Z18 1)⟩,⟨Z712,Z4698,Z712,Z712⟩,⟨(R u106 Z1758 106),(R Z5406 u86 86),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2738 113),(R (R Z6214 u18 18) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3767,(R Z7185 u18 18),(R Z188 u84 84)⟩,⟨Z941,(R (R Z4941 u86 86) u96 96),Z941,Z941⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R (R Z5720 u96 96) u102 102),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u113 Z2953 113),Z6454,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4092,Z7360,(R (R Z379 u24 24) u40 40)⟩,⟨Z1262,(R Z5104 u96 96),Z1262,Z1262⟩,⟨Z2343,Z5853,Z2343,Z2343⟩,⟨Z3188,(R Z6627 u122 122),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z551 79),Z4448,(R Z7743 u108 108),(R u79 Z551 79)⟩,⟨Z1411,(R (R Z5267 u84 84) u96 96),Z1411,Z1411⟩,⟨(R u113 Z2535 113),Z6071,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3351,(R Z6774 u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3647,Z7034,Z35⟩,⟨(R u79 Z744 79),Z4747,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1815 u100 100),(R (R Z5511 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2781,Z6242,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z227 65),Z3829,(R Z7219 u18 18),(R u65 Z227 65)⟩,⟨Z1032,(R (R Z4981 u36 36) u100 100),Z1032,Z1032⟩,⟨(R u106 Z2169 106),(R (R (R Z5755 u36 36) u100 100) u102 102),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3025 63),(R Z6492 u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4172,Z7570,(R u1 Z421 1)⟩,⟨(R (R Z1309 u18 18) u30 30),(R (R Z5156 u36 36) u100 100),(R (R Z1309 u18 18) u30 30),(R (R Z1309 u18 18) u30 30)⟩,⟨(R Z2370 u42 42),Z5914,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3238 63),(R Z6679 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z590,(R (R (R Z4515 u36 36) u96 96) u100 100),(R Z7808 u108 108),Z590⟩,⟨(R u94 Z1478 94),(R Z5299 u84 84),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2573 113),(R Z6102 u18 18),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3412,Z6846,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3697,Z7070,(R u65 Z71 65)⟩,⟨(R u15 Z762 15),(R Z4855 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1922 u102 102),Z5577,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2841 127),Z6284,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z270,Z3875,(R Z7248 u18 18),Z270⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z5017 u36 36) u100 100),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R Z2236 u108 108),(R (R Z5779 u36 36) u100 100),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3085,Z6562,Z3085,Z3085⟩⟩,⟨⟨(R Z481 u42 42),(R Z4250 u84 84),Z7608,(R Z481 u42 42)⟩,⟨Z1364,(R (R (R Z5199 u84 84) u86 86) u102 102),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5995,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),(R Z6707 u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4576 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R (R Z5330 u36 36) u86 86) u100 100),(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96)⟩,⟨(R u113 Z2632 113),Z6148,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3498,(R Z6905 u18 18),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3738,Z7129,(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4916,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1990,(R (R (R Z5653 u36 36) u96 96) u100 100),Z1990,Z1990⟩,⟨(R u88 Z2892 88),(R Z6347 u122 122),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z318 15),Z4018,(R (R Z7285 u18 18) u108 108),(R u15 Z318 15)⟩,⟨(R u88 Z1218 88),Z5045,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2303,(R Z5805 u102 102),Z2303,Z2303⟩,⟨Z3124,Z6592,Z3124,Z3124⟩⟩,⟨⟨(R u106 Z501 106),(R Z4310 u86 86),Z7658,(R u106 Z501 106)⟩,⟨Z1395,(R Z5234 u84 84),Z1395,Z1395⟩,⟨(R u49 Z2509 49),Z6032,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3295 127),(R Z6743 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z686,Z4630,Z686,Z686⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R (R Z5374 u36 36) u86 86) u100 100),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2694 u100 100),(R Z6182 u18 18),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3540,(R Z6970 u122 122),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,Z7010,(R u65 Z22 65)⟩,⟨(R u94 Z716 94),Z4712,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1783,(R Z5414 u86 86),Z1783,Z1783⟩,⟨(R u113 Z2745 113),(R Z6219 u18 18),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3774,(R Z7190 u18 18),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z965 u84 84),(R Z4948 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2099,(R (R Z5724 u96 96) u102 102),Z2099,Z2099⟩,⟨Z2966,Z6460,Z2966,Z2966⟩⟩,⟨⟨Z390,Z4106,(R Z7397 u122 122),Z390⟩,⟨Z1273,(R (R (R Z5138 u36 36) u96 96) u100 100),Z1273,Z1273⟩,⟨Z2348,Z5857,Z2348,Z2348⟩,⟨(R Z3201 u30 30),(R Z6656 u108 108),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z562,Z4464,(R Z7747 u122 122),Z562⟩,⟨Z1423,(R (R (R Z5272 u36 36) u84 84) u100 100),Z1423,Z1423⟩,⟨(R u113 Z2539 113),(R Z6082 u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3357,Z6812,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,(R Z7038 u18 18),(R u1 Z40 1)⟩,⟨(R u79 Z748 79),Z4766,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1879,(R (R Z5533 u96 96) u102 102),Z1879,Z1879⟩,⟨(R (R Z2802 u86 86) u102 102),Z6254,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3842,(R Z7224 u18 18),(R u65 Z238 65)⟩,⟨Z1063,(R Z4991 u96 96),Z1063,Z1063⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R Z5759 u36 36) u100 100) u102 102),(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨(R u127 Z3050 127),Z6538,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4188,Z7576,(R u65 Z437 65)⟩,⟨Z1317,(R Z5164 u102 102),Z1317,Z1317⟩,⟨(R u106 Z2380 106),Z5956,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3249 127),(R Z6684 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z599,(R Z4538 u96 96),Z7815,Z599⟩,⟨(R u94 Z1482 94),(R Z5304 u84 84),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2594,Z6108,Z2594,Z2594⟩,⟨Z3434,(R (R Z6877 u108 108) u122 122),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3704,Z7097,(R u1 Z91 1)⟩,⟨(R u15 Z766 15),(R (R Z4863 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1931,(R (R Z5599 u96 96) u102 102),Z1931,Z1931⟩,⟨Z2855,(R Z6292 u122 122),Z2855,Z2855⟩⟩,⟨⟨(R Z294 u86 86),Z3881,(R Z7254 u18 18),(R Z294 u86 86)⟩,⟨Z1142,(R Z5023 u102 102),Z1142,Z1142⟩,⟨Z2241,(R (R Z5783 u36 36) u100 100),Z2241,Z2241⟩,⟨Z3091,(R Z6567 u122 122),Z3091,Z3091⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4270 u86 86) u96 96),(R Z7622 u122 122),(R Z485 u42 42)⟩,⟨Z1371,(R (R Z5206 u84 84) u86 86),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6007,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),Z6713,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4589 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u96 96),(R Z5346 u86 86),(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96)⟩,⟨(R u113 Z2636 113),Z6155,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3506,(R Z6911 u18 18),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z141,Z3745,Z7150,Z141⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4921 u84 84) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2006 104),(R Z5676 u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u88 Z2898 88),Z6410,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z334 79),Z4038,(R (R Z7289 u18 18) u122 122),(R u79 Z334 79)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z5052,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2317,(R Z5809 u102 102),Z2317,Z2317⟩,⟨(R u63 Z3140 63),(R Z6600 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4378 u96 96),(R Z7678 u108 108),(R u106 Z505 106)⟩,⟨Z1399,(R (R Z5238 u84 84) u102 102),Z1399,Z1399⟩,⟨(R u49 Z2522 49),Z6038,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3317,(R Z6749 u18 18),Z3317,Z3317⟩⟩,⟨⟨(R Z694 u30 30),Z4642,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5379 u36 36) u86 86) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6194 u18 18),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3561,Z6976,Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3578,(R Z6981 u122 122),(R u1 Z5 1)⟩,⟨(R u94 Z703 94),Z4680,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5385 u86 86) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6200 u18 18),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z163 u36 36),Z3759,(R Z7173 u18 18),(R Z163 u36 36)⟩,⟨(R Z914 u84 84),(R (R Z4928 u84 84) u102 102),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 Z2064 104),(R (R (R Z5711 u36 36) u96 96) u100 100),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6430 u108 108),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4060 u86 86),Z7322,(R u79 Z344 79)⟩,⟨Z1241,(R Z5068 u84 84),Z1241,Z1241⟩,⟨Z2328,(R Z5814 u102 102),Z2328,Z2328⟩,⟨(R u127 Z3163 127),(R Z6612 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4406,Z7683,(R u15 Z530 15)⟩,⟨Z1404,(R Z5254 u84 84),Z1404,Z1404⟩,⟨(R u113 Z2528 113),Z6055,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3323,(R Z6756 u18 18),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3635,(R Z7015 u122 122),(R u65 Z27 65)⟩,⟨(R u15 Z728 15),Z4731,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1788 u36 36),(R Z5462 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2768,(R Z6226 u18 18),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z201 1),Z3810,(R Z7198 u18 18),(R u1 Z201 1)⟩,⟨Z979,Z4966,Z979,Z979⟩,⟨(R Z2108 u42 42),(R Z5746 u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2988 u42 42),(R Z6476 u108 108),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4120,Z7431,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1286,(R (R (R Z5148 u36 36) u100 100) u102 102),Z1286,Z1286⟩,⟨Z2357,Z5868,Z2357,Z2357⟩,⟨(R u94 Z3218 94),Z6667,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z580,Z4498,Z7763,Z580⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5279 u84 84) u102 102),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u49 Z2544 49),Z6091,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3380,Z6819,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3672,(R Z7047 u18 18),(R u65 Z64 65)⟩,⟨(R u79 Z753 79),(R (R (R Z4789 u36 36) u86 86) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1896,(R (R Z5543 u36 36) u100 100),Z1896,Z1896⟩,⟨(R u63 Z2814 63),Z6264,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z260,Z3860,(R Z7230 u18 18),Z260⟩,⟨(R Z1071 u86 86),(R Z5009 u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2191,(R (R Z5766 u36 36) u100 100),Z2191,Z2191⟩,⟨(R u127 Z3062 127),(R Z6551 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4214 u36 36) u84 84) u100 100),(R Z7592 u108 108),(R u65 Z449 65)⟩,⟨(R u94 Z1326 94),Z5183,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2390,(R Z5964 u18 18),Z2390,Z2390⟩,⟨(R u127 Z3254 127),Z6692,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z612,(R (R (R Z4554 u36 36) u100 100) u102 102),(R Z7852 u122 122),Z612⟩,⟨Z1493,(R Z5311 u84 84),Z1493,Z1493⟩,⟨(R u49 Z2607 49),Z6131,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3456,Z6893,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z113,Z3722,Z7103,Z113⟩,⟨(R u79 Z788 79),(R Z4874 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1942,(R (R Z5612 u36 36) u100 100),Z1942,Z1942⟩,⟨(R (R Z2882 u24 24) u40 40),Z6327,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3976,(R (R Z7267 u18 18) u108 108),(R (R Z299 u86 86) u102 102)⟩,⟨(R u88 Z1156 88),(R Z5028 u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2263 u36 36) u42 42),(R (R Z5788 u36 36) u100 100),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3115,Z6580,Z3115,Z3115⟩⟩,⟨⟨(R u106 Z492 106),(R Z4290 u86 86),(R Z7629 u122 122),(R u106 Z492 106)⟩,⟨Z1382,(R (R (R Z5212 u36 36) u84 84) u100 100),Z1382,Z1382⟩,⟨(R Z2476 u40 40),Z6016,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3271 63),Z6721,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4606 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5364 u86 86) u96 96) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2662,Z6164,Z2662,Z2662⟩,⟨Z3524,(R (R Z6916 u18 18) u122 122),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3593,(R Z6996 u108 108),(R u1 Z9 1)⟩,⟨Z708,Z4692,Z708,Z708⟩,⟨(R Z1735 u36 36),(R Z5393 u86 86),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2731 113),(R Z6210 u18 18),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3763,(R Z7180 u18 18),(R Z167 u36 36)⟩,⟨Z936,(R Z4935 u84 84),Z936,Z936⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R (R (R Z5715 u36 36) u96 96) u100 100),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u49 Z2921 49),Z6440,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4080 u96 96),(R Z7338 u108 108),(R (R Z376 u24 24) u40 40)⟩,⟨Z1254,(R (R Z5079 u86 86) u102 102),Z1254,Z1254⟩,⟨Z2339,Z5824,Z2339,Z2339⟩,⟨Z3175,Z6620,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z544 79),(R Z4428 u96 96),Z7733,(R u79 Z544 79)⟩,⟨Z1408,(R (R Z5264 u84 84) u96 96),Z1408,Z1408⟩,⟨(R u113 Z2532 113),Z6064,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3327,(R Z6762 u18 18),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R Z7029 u108 108),(R u65 Z31 65)⟩,⟨(R u15 Z741 15),(R Z4740 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1812 u100 100),(R Z5475 u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2775,(R (R Z6231 u18 18) u122 122),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z221 65),Z3820,(R Z7215 u18 18),(R u65 Z221 65)⟩,⟨Z1023,Z4976,Z1023,Z1023⟩,⟨(R u106 Z2116 106),(R Z5750 u96 96),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3018,Z6485,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4152 u36 36) u100 100),(R Z7480 u108 108),(R u1 Z411 1)⟩,⟨Z1292,(R (R Z5153 u36 36) u100 100),Z1292,Z1292⟩,⟨Z2364,(R Z5886 u18 18),Z2364,Z2364⟩,⟨(R u63 Z3232 63),(R Z6675 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z585,Z4508,(R Z7768 u122 122),Z585⟩,⟨Z1465,(R (R Z5283 u84 84) u102 102),Z1465,Z1465⟩,⟨(R u113 Z2568 113),(R Z6098 u122 122),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3395,(R Z6828 u122 122),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3684,(R (R Z7052 u18 18) u122 122),(R u65 Z68 65)⟩,⟨(R u15 Z759 15),(R (R Z4839 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1918 u102 102),(R (R Z5549 u36 36) u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2834 127),Z6279,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z267,Z3868,(R Z7235 u18 18),Z267⟩,⟨Z1086,(R (R Z5013 u36 36) u100 100),Z1086,Z1086⟩,⟨Z2214,(R (R Z5776 u36 36) u100 100),Z2214,Z2214⟩,⟨Z3073,Z6558,Z3073,Z3073⟩⟩,⟨⟨Z459,(R Z4234 u84 84),(R Z7596 u122 122),Z459⟩,⟨Z1341,(R (R Z5195 u84 84) u86 86),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5990,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3258 127),Z6703,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4568 u36 36) u100 100),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u94 Z1536 94),(R Z5323 u86 86),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2622 113),Z6139,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3464,(R Z6901 u18 18),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3729,Z7115,(R u65 Z118 65)⟩,⟨(R Z810 u96 96),(R Z4910 u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1947 u40 40),(R Z5623 u102 102),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2886,Z6336,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z309 15),Z4000,(R Z7281 u18 18),(R u15 Z309 15)⟩,⟨(R u88 Z1162 88),Z5034,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z5795 u102 102),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R (R Z3121 u108 108) u122 122),Z6587,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4302 u86 86),Z7649,(R u106 Z498 106)⟩,⟨Z1392,(R (R (R Z5225 u36 36) u84 84) u100 100),Z1392,Z1392⟩,⟨(R u104 Z2494 104),(R Z6027 u122 122),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3291 127),Z6729,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z671,(R Z4617 u102 102),Z671,Z671⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5371 u86 86) u96 96),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R Z2671 u36 36),(R Z6174 u18 18),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3534,Z6934,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R Z7000 u122 122),(R u65 Z19 65)⟩,⟨(R u94 Z713 94),Z4704,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5408 u86 86),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2739 113),(R (R Z6215 u18 18) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3769,(R Z7186 u18 18),(R Z189 u100 100)⟩,⟨Z960,(R (R (R Z4942 u36 36) u86 86) u100 100),Z960,Z960⟩,⟨Z2083,(R (R Z5721 u96 96) u102 102),Z2083,Z2083⟩,⟨(R u113 Z2955 113),Z6455,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u88 Z382 88),Z4098,(R Z7389 u108 108),(R u88 Z382 88)⟩,⟨Z1264,(R (R Z5105 u36 36) u100 100),Z1264,Z1264⟩,⟨Z2344,Z5854,Z2344,Z2344⟩,⟨Z3194,(R Z6628 u122 122),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z555 79),Z4452,Z7744,(R u79 Z555 79)⟩,⟨Z1412,(R (R (R (R Z5268 u36 36) u84 84) u100 100) u102 102),Z1412,Z1412⟩,⟨(R u113 Z2536 113),Z6072,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3352,Z6781,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,(R Z7035 u122 122),(R u1 Z36 1)⟩,⟨(R u79 Z745 79),(R Z4751 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1817,Z5519,Z1817,Z1817⟩,⟨Z2790,Z6244,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R Z7221 u18 18),(R u65 Z232 65)⟩,⟨Z1046,(R Z4982 u102 102),Z1046,Z1046⟩,⟨(R u106 Z2171 106),(R (R (R Z5756 u36 36) u100 100) u102 102),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3037 63),Z6534,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4176,Z7572,(R u1 Z424 1)⟩,⟨(R Z1311 u30 30),(R Z5160 u102 102),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u106 Z2375 106),(R Z5935 u108 108),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3241 63),(R Z6680 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z591,(R (R (R Z4516 u36 36) u96 96) u100 100),(R Z7810 u108 108),Z591⟩,⟨(R u94 Z1479 94),(R Z5300 u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2574 113),(R Z6103 u18 18),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3417,Z6861,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z87,Z3699,(R Z7077 u108 108),Z87⟩,⟨(R u15 Z763 15),(R (R (R Z4859 u36 36) u100 100) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1923,Z5581,Z1923,Z1923⟩,⟨(R u127 Z2846 127),Z6288,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z272,Z3878,(R Z7249 u18 18),Z272⟩,⟨(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R Z5018 u36 36) u100 100),(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R (R Z1102 u18 18) u24 24) u30 30)⟩,⟨(R Z2237 u108 108),(R (R Z5780 u36 36) u100 100),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3086,Z6563,Z3086,Z3086⟩⟩,⟨⟨(R Z482 u42 42),(R Z4258 u86 86),(R Z7611 u122 122),(R Z482 u42 42)⟩,⟨Z1366,(R (R Z5202 u84 84) u86 86),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5996,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3263 127),(R Z6708 u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4578 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R u94 Z1549 94) u96 96),(R Z5336 u86 86),(R (R u94 Z1549 94) u96 96),(R (R u94 Z1549 94) u96 96)⟩,⟨(R u113 Z2633 113),(R Z6150 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3500,(R Z6907 u18 18),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3739,(R Z7132 u108 108),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4917,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2001 u40 40),(R Z5661 u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6348 u122 122),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z320 15),Z4028,(R (R (R Z7286 u18 18) u108 108) u122 122),(R u15 Z320 15)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z5047,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2304,(R Z5806 u102 102),Z2304,Z2304⟩,⟨(R u63 Z3127 63),Z6595,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z502,(R (R Z4330 u36 36) u100 100),(R Z7662 u108 108),Z502⟩,⟨Z1396,(R Z5235 u84 84),Z1396,Z1396⟩,⟨(R u49 Z2511 49),(R Z6034 u18 18),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3296 127),Z6746,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z689,Z4634,Z689,Z689⟩,⟨Z1659,(R (R (R Z5376 u36 36) u86 86) u100 100),Z1659,Z1659⟩,⟨(R Z2695 u84 84),(R Z6184 u18 18),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3542,Z6972,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R Z7011 u108 108),(R u65 Z23 65)⟩,⟨(R u94 Z717 94),Z4714,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1784,(R Z5415 u86 86),Z1784,Z1784⟩,⟨Z2750,(R Z6220 u18 18),Z2750,Z2750⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3793,(R Z7192 u18 18),(R (R Z193 u84 84) u100 100)⟩,⟨(R Z966 u84 84),(R Z4949 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2102,(R Z5740 u96 96),Z2102,Z2102⟩,⟨Z2978,Z6463,Z2978,Z2978⟩⟩,⟨⟨(R u88 Z391 88),Z4108,Z7411,(R u88 Z391 88)⟩,⟨Z1274,(R Z5144 u96 96),Z1274,Z1274⟩,⟨Z2350,Z5858,Z2350,Z2350⟩,⟨Z3211,Z6659,Z3211,Z3211⟩⟩,⟨⟨Z565,(R Z4470 u96 96),Z7757,Z565⟩,⟨Z1424,(R (R (R Z5273 u36 36) u84 84) u100 100),Z1424,Z1424⟩,⟨(R u113 Z2540 113),(R Z6083 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3359,(R Z6813 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,(R Z7040 u18 18),(R u1 Z42 1)⟩,⟨(R u79 Z749 79),(R (R Z4768 u84 84) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1885,(R Z5538 u96 96),Z1885,Z1885⟩,⟨(R (R Z2803 u86 86) u102 102),Z6255,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3843,(R Z7225 u18 18),(R u65 Z239 65)⟩,⟨Z1064,(R (R (R Z5002 u36 36) u96 96) u100 100),Z1064,Z1064⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R Z5760 u36 36) u100 100) u102 102),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨(R u127 Z3051 127),Z6539,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4190 u84 84) u86 86),(R Z7577 u122 122),(R u65 Z440 65)⟩,⟨(R u94 Z1319 94),Z5170,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u106 Z2381 106),Z5959,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3250 127),(R (R Z6686 u108 108) u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z602,(R Z4542 u96 96),(R Z7817 u122 122),Z602⟩,⟨(R u94 Z1483 94),(R Z5307 u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2595 49),Z6112,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3437,(R Z6883 u122 122),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3706,Z7098,(R u1 Z92 1)⟩,⟨(R u15 Z767 15),(R (R Z4864 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1932,(R Z5604 u96 96),Z1932,Z1932⟩,⟨Z2859,Z6301,Z2859,Z2859⟩⟩,⟨⟨(R Z295 u102 102),Z3882,(R Z7255 u18 18),(R Z295 u102 102)⟩,⟨Z1148,(R Z5024 u102 102),Z1148,Z1148⟩,⟨Z2248,(R (R Z5784 u36 36) u100 100),Z2248,Z2248⟩,⟨Z3092,(R Z6568 u122 122),Z3092,Z3092⟩⟩,⟨⟨Z486,(R (R (R Z4274 u36 36) u86 86) u100 100),(R Z7623 u108 108),Z486⟩,⟨Z1375,(R (R Z5207 u84 84) u86 86),Z1375,Z1375⟩,⟨Z2454,(R Z6010 u108 108),Z2454,Z2454⟩,⟨(R u63 Z3267 63),(R Z6714 u18 18),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4590 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1553,(R Z5348 u86 86),Z1553,Z1553⟩,⟨Z2647,Z6156,Z2647,Z2647⟩,⟨Z3510,(R (R Z6912 u18 18) u108 108),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z147,Z3746,(R Z7165 u108 108),Z147⟩,⟨Z910,(R Z4923 u84 84),Z910,Z910⟩,⟨(R u104 Z2007 104),Z5699,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 Z2899 104),Z6411,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 Z335 79),Z4044,(R Z7290 u18 18),(R u79 Z335 79)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z5054,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2318,(R Z5810 u102 102),Z2318,Z2318⟩,⟨(R u127 Z3151 127),Z6607,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z506,(R (R Z4384 u36 36) u100 100),(R Z7679 u108 108),Z506⟩,⟨Z1400,(R Z5243 u84 84),Z1400,Z1400⟩,⟨(R u49 Z2524 49),Z6039,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,(R Z6751 u18 18),Z3318,Z3318⟩⟩,⟨⟨(R Z695 u30 30),Z4644,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5380 u36 36) u86 86) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6195 u18 18),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3566,(R Z6977 u108 108),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3579,Z6992,(R u1 Z6 1)⟩,⟨(R u94 Z705 94),Z4684,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1712,(R (R Z5386 u86 86) u102 102),Z1712,Z1712⟩,⟨(R u49 Z2717 49),(R Z6202 u18 18),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z164 u36 36),Z3760,(R Z7175 u18 18),(R Z164 u36 36)⟩,⟨(R Z915 u86 86),(R Z4931 u84 84),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u104 Z2065 104),(R (R (R Z5712 u36 36) u96 96) u100 100),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6432 u108 108),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z346 79),Z4072,(R Z7327 u108 108),(R u79 Z346 79)⟩,⟨Z1242,(R Z5069 u84 84),Z1242,Z1242⟩,⟨Z2329,(R Z5815 u102 102),Z2329,Z2329⟩,⟨(R u127 Z3164 127),Z6615,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4408,Z7685,(R u15 Z531 15)⟩,⟨Z1405,(R Z5255 u84 84),Z1405,Z1405⟩,⟨(R u113 Z2529 113),Z6056,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3324,(R (R Z6759 u18 18) u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3637,Z7025,(R u65 Z28 65)⟩,⟨(R u15 Z731 15),Z4732,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1789 u36 36),(R (R Z5468 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2769,(R Z6227 u18 18),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z206 1),Z3813,(R Z7199 u18 18),(R u1 Z206 1)⟩,⟨Z980,(R Z4968 u96 96),Z980,Z980⟩,⟨(R u106 Z2110 106),(R Z5747 u96 96),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2989 u42 42),Z6479,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4126 u86 86),Z7432,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1287,(R (R Z5149 u36 36) u100 100),Z1287,Z1287⟩,⟨Z2358,Z5870,Z2358,Z2358⟩,⟨(R u94 Z3219 94),Z6668,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z581,Z4500,Z7764,Z581⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5280 u84 84) u102 102),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u49 Z2546 49),Z6092,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3392,(R Z6824 u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3677,(R (R Z7048 u18 18) u108 108),(R u65 Z65 65)⟩,⟨(R u79 Z754 79),(R Z4797 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1897,(R (R Z5545 u36 36) u100 100),Z1897,Z1897⟩,⟨(R u63 Z2815 63),Z6271,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z261,Z3861,(R Z7232 u18 18),Z261⟩,⟨(R Z1072 u86 86),(R Z5010 u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2197,(R (R Z5767 u36 36) u100 100),Z2197,Z2197⟩,⟨(R u127 Z3063 127),(R Z6552 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4216 u36 36) u84 84) u100 100),Z7593,(R u65 Z450 65)⟩,⟨Z1328,Z5186,Z1328,Z1328⟩,⟨(R u106 Z2393 106),Z5966,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3255 127),Z6695,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z613 u108 108),(R (R (R Z4556 u36 36) u100 100) u102 102),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1499,(R Z5312 u84 84),Z1499,Z1499⟩,⟨(R u49 Z2609 49),Z6132,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3458,(R Z6896 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3725,(R Z7106 u122 122),(R u65 Z115 65)⟩,⟨(R u79 Z789 79),Z4890,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1943,(R (R Z5613 u36 36) u100 100),Z1943,Z1943⟩,⟨(R (R Z2883 u24 24) u40 40),Z6328,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z300,Z3978,(R Z7269 u18 18),Z300⟩,⟨(R u88 Z1158 88),Z5030,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z5790 u102 102),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6582 u108 108),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4294 u86 86),Z7644,(R u106 Z495 106)⟩,⟨Z1388,(R Z5218 u84 84),Z1388,Z1388⟩,⟨Z2477,Z6019,Z2477,Z2477⟩,⟨(R u63 Z3272 63),Z6723,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4608 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5365 u86 86) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2665,(R Z6168 u122 122),Z2665,Z2665⟩,⟨Z3525,Z6919,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3595,Z6997,(R u1 Z12 1)⟩,⟨(R u94 Z709 94),Z4693,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5403 u86 86),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2732 113),(R Z6211 u18 18),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z172,Z3764,(R (R Z7183 u18 18) u108 108),Z172⟩,⟨Z937,(R Z4936 u84 84),Z937,Z937⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R (R (R Z5716 u36 36) u96 96) u100 100),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u49 Z2932 49),Z6444,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4082 u36 36) u100 100),Z7341,(R (R Z377 u24 24) u40 40)⟩,⟨Z1259,(R Z5083 u86 86),Z1259,Z1259⟩,⟨Z2341,Z5826,Z2341,Z2341⟩,⟨Z3177,Z6623,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4432 u36 36) u100 100),Z7739,(R u79 Z545 79)⟩,⟨Z1409,(R (R Z5265 u84 84) u96 96),Z1409,Z1409⟩,⟨(R u113 Z2533 113),Z6067,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3328,(R (R Z6763 u18 18) u122 122),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R (R Z7030 u108 108) u122 122),(R u65 Z32 65)⟩,⟨(R u79 Z742 79),(R (R Z4741 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1813 u100 100),(R Z5477 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2776,(R (R Z6232 u18 18) u122 122),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z225 65),Z3823,(R Z7217 u18 18),(R u65 Z225 65)⟩,⟨Z1025,Z4977,Z1025,Z1025⟩,⟨Z2135,(R Z5751 u96 96),Z2135,Z2135⟩,⟨(R u63 Z3019 63),Z6488,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4153 u102 102),Z7568,(R u1 Z414 1)⟩,⟨Z1298,(R (R Z5154 u36 36) u100 100),Z1298,Z1298⟩,⟨Z2368,Z5890,Z2368,Z2368⟩,⟨(R u63 Z3234 63),(R Z6676 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z588,(R (R (R Z4513 u36 36) u96 96) u100 100),Z7774,Z588⟩,⟨(R Z1470 u30 30),(R (R Z5284 u84 84) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2570 113),(R Z6099 u122 122),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3397,Z6840,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3686,(R Z7063 u108 108),(R u65 Z69 65)⟩,⟨(R u15 Z760 15),(R (R (R Z4849 u36 36) u96 96) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1919 u102 102),(R Z5555 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2837 127),Z6280,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z268,Z3873,(R Z7236 u18 18),Z268⟩,⟨(R (R (R Z1097 u18 18) u24 24) u30 30),(R (R Z5015 u36 36) u100 100),(R (R (R Z1097 u18 18) u24 24) u30 30),(R (R (R Z1097 u18 18) u24 24) u30 30)⟩,⟨Z2231,(R (R Z5777 u36 36) u100 100),Z2231,Z2231⟩,⟨Z3082,Z6559,Z3082,Z3082⟩⟩,⟨⟨Z465,(R Z4238 u84 84),Z7601,Z465⟩,⟨Z1343,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5991,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),Z6704,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4572 u36 36) u100 100),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u94 Z1545 94),(R Z5327 u86 86),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2623 113),Z6140,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3465,(R Z6902 u18 18),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,Z7116,(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4911 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,Z5645,Z1977,Z1977⟩,⟨(R u104 Z2888 104),Z6340,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4006 u96 96),(R (R Z7283 u18 18) u108 108),(R u15 Z315 15)⟩,⟨Z1171,Z5042,Z1171,Z1171⟩,⟨Z2295,(R Z5802 u102 102),Z2295,Z2295⟩,⟨(R Z3122 u108 108),Z6588,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z499,(R Z4306 u86 86),Z7650,Z499⟩,⟨Z1393,(R (R Z5226 u84 84) u102 102),Z1393,Z1393⟩,⟨(R u104 Z2495 104),(R Z6028 u122 122),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3292 127),(R Z6731 u18 18),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z676,(R Z4620 u102 102),Z676,Z676⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5372 u86 86) u96 96),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2678,(R Z6175 u18 18),Z2678,Z2678⟩,⟨Z3536,Z6959,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,Z7001,(R u65 Z20 65)⟩,⟨(R u94 Z714 94),Z4708,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1765,(R Z5412 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2743 113),(R (R Z6216 u18 18) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3771,(R (R Z7187 u18 18) u122 122),(R (R Z190 u84 84) u100 100)⟩,⟨Z961,(R (R Z4943 u86 86) u102 102),Z961,Z961⟩,⟨Z2095,(R (R Z5722 u96 96) u102 102),Z2095,Z2095⟩,⟨(R u113 Z2956 113),Z6456,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u88 Z385 88),Z4100,(R Z7390 u108 108),(R u88 Z385 88)⟩,⟨Z1265,Z5111,Z1265,Z1265⟩,⟨Z2345,Z5855,Z2345,Z2345⟩,⟨(R Z3199 u30 30),(R Z6654 u108 108),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z556 79),Z4454,Z7745,(R u79 Z556 79)⟩,⟨Z1413,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1413,Z1413⟩,⟨(R u113 Z2537 113),Z6079,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3353,(R Z6788 u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R Z7036 u122 122),(R u1 Z37 1)⟩,⟨(R u79 Z746 79),(R Z4757 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,(R (R Z5522 u36 36) u100 100),Z1871,Z1871⟩,⟨(R Z2800 u102 102),Z6246,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3831,(R (R Z7222 u18 18) u108 108),(R u65 Z233 65)⟩,⟨Z1048,Z4987,Z1048,Z1048⟩,⟨(R u106 Z2180 106),(R (R (R Z5757 u36 36) u100 100) u102 102),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3045 127),Z6535,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4178,(R Z7573 u108 108),(R u1 Z426 1)⟩,⟨(R u94 Z1315 94),(R Z5161 u102 102),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2377,Z5954,Z2377,Z2377⟩,⟨(R u63 Z3247 63),(R Z6682 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z593,(R Z4522 u96 96),Z7812,Z593⟩,⟨(R u94 Z1480 94),(R Z5301 u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2577 113),(R Z6104 u18 18),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3418,(R Z6875 u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z88,Z3701,(R Z7081 u122 122),Z88⟩,⟨(R u15 Z764 15),(R (R Z4860 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1929,(R Z5589 u102 102),Z1929,Z1929⟩,⟨(R u127 Z2847 127),(R Z6290 u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z275,Z3879,(R Z7251 u18 18),Z275⟩,⟨Z1129,(R (R Z5019 u36 36) u100 100),Z1129,Z1129⟩,⟨(R Z2238 u108 108),(R (R Z5781 u36 36) u100 100),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3087,Z6564,Z3087,Z3087⟩⟩,⟨⟨(R Z483 u42 42),(R Z4262 u86 86),Z7619,(R Z483 u42 42)⟩,⟨Z1369,(R (R Z5204 u84 84) u86 86),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5999,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,(R Z6711 u122 122),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4582 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R Z5341 u86 86) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨(R u113 Z2634 113),(R Z6151 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3501,(R Z6908 u18 18),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3741,Z7135,(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4919,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2002 u40 40),(R (R Z5668 u36 36) u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2896,Z6404,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z328 79),Z4030,(R Z7287 u18 18),(R u79 Z328 79)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z5049,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2312,(R Z5807 u102 102),Z2312,Z2312⟩,⟨(R u63 Z3128 63),Z6596,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4348,Z7663,(R u106 Z503 106)⟩,⟨Z1397,(R (R Z5236 u84 84) u96 96),Z1397,Z1397⟩,⟨(R u49 Z2515 49),(R Z6035 u18 18),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3298 127),(R Z6747 u122 122),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4636,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5377 u36 36) u86 86) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6186 u18 18),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3553,Z6973,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,Z7012,(R u65 Z24 65)⟩,⟨Z719,Z4716,Z719,Z719⟩,⟨Z1785,(R Z5417 u86 86),Z1785,Z1785⟩,⟨Z2753,(R Z6222 u18 18),Z2753,Z2753⟩⟩,⟨⟨Z194,Z3794,(R Z7193 u18 18),Z194⟩,⟨(R Z967 u84 84),(R Z4950 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2104 u42 42),(R Z5742 u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2980,Z6464,Z2980,Z2980⟩⟩,⟨⟨(R u104 Z392 104),Z4112,Z7413,(R u104 Z392 104)⟩,⟨Z1282,(R Z5145 u96 96),Z1282,Z1282⟩,⟨Z2351,Z5859,Z2351,Z2351⟩,⟨(R u94 Z3212 94),Z6660,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z567,Z4482,(R Z7759 u108 108),Z567⟩,⟨Z1430,(R (R (R Z5274 u36 36) u84 84) u100 100),Z1430,Z1430⟩,⟨Z2541,(R Z6084 u108 108),Z2541,Z2541⟩,⟨Z3372,Z6814,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3666,(R Z7041 u18 18),(R u1 Z44 1)⟩,⟨(R u79 Z750 79),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1892,(R Z5539 u96 96),Z1892,Z1892⟩,⟨(R (R Z2804 u86 86) u102 102),Z6256,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z244,Z3847,(R (R Z7226 u18 18) u122 122),Z244⟩,⟨Z1065,(R (R Z5003 u96 96) u102 102),Z1065,Z1065⟩,⟨(R (R u106 Z2187 106) u122 122),(R (R Z5762 u36 36) u100 100),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u127 Z3056 127),Z6540,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4191 u84 84) u86 86),Z7588,(R u65 Z441 65)⟩,⟨(R u94 Z1320 94),Z5178,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2384,Z5960,Z2384,Z2384⟩,⟨(R u127 Z3251 127),(R (R Z6687 u108 108) u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z603,(R Z4548 u96 96),(R Z7844 u108 108),Z603⟩,⟨Z1490,(R Z5308 u84 84),Z1490,Z1490⟩,⟨(R u49 Z2596 49),Z6120,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3451,(R Z6884 u18 18),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,Z7099,(R u1 Z100 1)⟩,⟨(R u15 Z768 15),(R (R Z4866 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1933,(R Z5606 u96 96),Z1933,Z1933⟩,⟨Z2860,Z6310,Z2860,Z2860⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3885,(R (R Z7256 u18 18) u122 122),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1151 u24 24),(R Z5025 u102 102),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2249,(R (R Z5785 u36 36) u100 100),Z2249,Z2249⟩,⟨Z3094,Z6571,Z3094,Z3094⟩⟩,⟨⟨Z488,(R (R (R Z4276 u36 36) u86 86) u100 100),(R Z7625 u108 108),Z488⟩,⟨Z1376,(R Z5208 u84 84),Z1376,Z1376⟩,⟨Z2466,(R Z6011 u108 108),Z2466,Z2466⟩,⟨(R u63 Z3268 63),Z6715,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4597 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5350 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2652,Z6159,Z2652,Z2652⟩,⟨Z3517,(R Z6913 u18 18),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z149,Z3747,(R (R Z7166 u108 108) u122 122),Z149⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4924 u84 84),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u104 Z2009 104),Z5700,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u88 Z2900 88),Z6412,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z340 79),Z4046,(R (R Z7291 u18 18) u122 122),(R u79 Z340 79)⟩,⟨Z1235,(R (R Z5057 u84 84) u86 86),Z1235,Z1235⟩,⟨Z2319,(R Z5811 u102 102),Z2319,Z2319⟩,⟨(R u127 Z3152 127),Z6608,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z512,(R Z4385 u102 102),(R Z7680 u108 108),Z512⟩,⟨Z1401,(R Z5244 u84 84),Z1401,Z1401⟩,⟨(R u113 Z2525 113),Z6040,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3319,(R Z6752 u18 18),Z3319,Z3319⟩⟩,⟨⟨(R Z696 u30 30),Z4646,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5381 u36 36) u86 86) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,(R Z6196 u18 18),Z2700,Z2700⟩,⟨Z3572,Z6978,Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33686 ok33686)
