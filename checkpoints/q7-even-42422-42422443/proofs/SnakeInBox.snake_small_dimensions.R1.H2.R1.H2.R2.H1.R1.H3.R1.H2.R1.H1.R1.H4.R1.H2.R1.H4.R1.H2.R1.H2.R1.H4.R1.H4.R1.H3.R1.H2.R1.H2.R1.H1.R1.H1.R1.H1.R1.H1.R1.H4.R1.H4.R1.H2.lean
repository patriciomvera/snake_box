import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s18400 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080981565829988368) (lf 57349) (lf 57349)) (node (lf 106115288719529) (lf 1135026961187274842) (lf 106115288719529) (lf 106115288719529)) (node (lf 66528037642343) (lf 1044953867785797706) (lf 66528037642343) (lf 66528037642343)) (lf 3359067)) (node (node (lf 12013723795) (lf 138546787581976) (lf 12013723795) (lf 12013723795)) (node (lf 1630403) (lf 127556167467076) (lf 1630403) (lf 1630403)) (lf 68727329415253) (lf 117658683621392)) (node (node (lf 1319063) (lf 954876381975183438) (lf 1319063) (lf 1319063)) (node (lf 64327672045637) (lf 7969795161945964691476) (lf 64327672045637) (lf 64327672045637)) (lf 1056891) (lf 954870335600754742)) (node (node (lf 91277957943849737030778894) (lf 113262180548666) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 794719) (lf 6174572592) (lf 794719) (lf 794719)) (lf 3522847) (lf 1135030264486920288))) (node (node (node (lf 1105927) (lf 123151744991256) (lf 1105927) (lf 1105927)) (node (lf 138001260109995) (lf 1044909887320743944) (lf 138001260109995) (lf 138001260109995)) (lf 16846250155) (lf 3309923)) (node (node (lf 1220754) (lf 954863182198259740) (lf 1220754) (lf 1220754)) (node (lf 1035941177349128326) (lf 972892974609006674) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7986896951) (lf 1597464)) (node (node (lf 6509830169) (lf 9297996778346138517550) (lf 6509830169) (lf 6509830169)) (node (lf 103367511432038939215052822) (lf 9002857866071852417044) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1958111) (lf 1080971125435793466)) (node (node (lf 133602945163411) (lf 131954281152576) (lf 133602945163411) (lf 133602945163411)) (node (lf 1153045214564909216) (lf 9002839868166017318962) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3375413) (lf 100059182235664))) (node (node (node (lf 13745036271623) (lf 1135002771930857496) (lf 13745036271623) (lf 13745036271623)) (node (lf 68723839311901) (lf 81371108990996) (lf 68723839311901) (lf 68723839311901)) (lf 16175194319) (lf 3449251)) (node (node (lf 48929945329673) (lf 16912449564) (lf 48929945329673) (lf 48929945329673)) (node (lf 16107962574) (lf 666607516205088776) (lf 16107962574) (lf 16107962574)) (lf 8389615723) (lf 107214866432028)) (node (node (lf 127005338443943) (lf 8855392014166615818286) (lf 127005338443943) (lf 127005338443943)) (node (lf 53332287332377) (lf 1098959680724238356) (lf 53332287332377) (lf 53332287332377)) (lf 17248952545) (lf 13826023502)) (node (node (lf 7852204053) (lf 117661971955796) (lf 7852204053) (lf 7852204053)) (node (lf 1990851) (lf 891813885987291192) (lf 1990851) (lf 1990851)) (lf 3473729) (lf 11677319184))) (node (node (node (lf 13892968591) (lf 14630469656) (lf 13892968591) (lf 13892968591)) (node (lf 96716463925156082222497824) (lf 1044940128856637490) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 140753663541480) (lf 10939293724)) (node (node (lf 10478020867438799962132) (lf 12483625018) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 51133264076883) (lf 7969939270536971042824) (lf 51133264076883) (lf 51133264076883)) (lf 68727732019293) (lf 138551552344092)) (node (node (lf 127555698237576) (lf 113261912113206) (lf 127555698237576) (lf 127555698237576)) (node (lf 104576584825608357357961242) (lf 1098976173398310960) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3522833) (lf 1008919577168183374)) (node (node (lf 135801968418983) (lf 138553498501216) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892455) (lf 9002956967253887303740) (lf 1892455) (lf 1892455)) (lf 3244363) (lf 963875879145439248)))) (node (node (node (node (lf 1204359) (lf 1135026961187029008) (lf 1204359) (lf 1204359)) (node (lf 12886417576) (lf 1135039055815180400) (lf 12886417576) (lf 12886417576)) (node (lf 132506789404841) (lf 1044953867785830488) (lf 132506789404841) (lf 132506789404841)) (lf 3244381)) (node (node (lf 14161436819) (lf 123156577386524) (lf 14161436819) (lf 14161436819)) (node (lf 1459221259480481796) (lf 7248535620) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 8389566549) (lf 131952334995472)) (node (node (lf 1269903) (lf 7084369475098456277038) (lf 1269903) (lf 1269903)) (node (lf 134704738771155) (lf 828743699860488212) (lf 134704738771155) (lf 134704738771155)) (lf 974959) (lf 1080963977066709046)) (node (node (lf 1071961176664260774) (lf 131953878499386) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1843423) (lf 972886377069330480) (lf 1843423) (lf 1843423)) (lf 3309861) (lf 1879244816))) (node (node (node (lf 4764917767) (lf 105564391079960) (lf 4764917767) (lf 4764917767)) (node (lf 9224227824150620029098) (lf 801722103908155412) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 13429788193594314408036) (lf 3342697)) (node (node (lf 1736853) (lf 1008908577555300380) (lf 1736853) (lf 1736853)) (node (lf 12175328519691862294538) (lf 1098993770618060882) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16577781975) (lf 119859854393368)) (node (node (lf 15101075617) (lf 7896071250339426730030) (lf 15101075617) (lf 15101075617)) (node (lf 9076798002144061571270) (lf 81370035027988) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8658067569) (lf 1135014320964337722)) (node (node (lf 1089973376418857106) (lf 954868682172563520) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 13060808272824844976194) (lf 9002857882564526833714) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3424567) (lf 123151744991248))) (node (node (node (lf 11275411590) (lf 1080963973643681816) (lf 11275411590) (lf 11275411590)) (node (lf 16980091067) (lf 891803992060379174) (lf 16980091067) (lf 16980091067)) (lf 16040911055) (lf 3219847)) (node (node (lf 84628054252200188107210772) (lf 123153356161052) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 102158438002440724053245970) (lf 74772965097480) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16980599027) (lf 113260637044764)) (node (node (lf 8486322024707362447522) (lf 981880384332185646) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 123709622509781) (lf 9002857875967457067046) (lf 123709622509781) (lf 123709622509781)) (lf 3219847) (lf 14631329882)) (node (node (lf 11363716799950966112276) (lf 138552693194836) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 7315726437) (lf 101162318069816) (lf 7315726437) (lf 7315726437)) (lf 3178821) (lf 1080959575597105168))) (node (node (node (lf 1225005488064806920) (lf 16912449560) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 96718788228421268019740704) (lf 101161445654584) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16577896691) (lf 10938941456)) (node (node (lf 10478164998020038606868) (lf 954868685393788992) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 51132995625029) (lf 801722100888240148) (lf 51132995625029) (lf 51132995625029)) (lf 114852675792889672658419772) (lf 131952670957680)) (node (node (lf 1342130966160039946) (lf 131953610063926) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 122060489244826) (lf 101161244229680) (lf 122060489244826) (lf 122060489244826)) (lf 3424537) (lf 1008922877850550356)) (node (node (lf 9076653869361651826838) (lf 8043744299713359953998) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7986798663) (lf 134148203823172) (lf 7986798663) (lf 7986798663)) (lf 3408207) (lf 1135012667535654928)))) (node (node (node (node (lf 1597587) (lf 131949449314320) (lf 1597587) (lf 1597587)) (node (lf 94905178124558541550665770) (lf 828737104602660872) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 131957033582760) (lf 3408225)) (node (node (lf 1946329107) (lf 11677319196) (lf 1946329107) (lf 1946329107)) (node (lf 12027736550504854511682) (lf 972886377539240006) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 138554908754148) (lf 13086457880)) (node (node (lf 8191210140627507527822) (lf 8043600166933097791534) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 134154915848402) (lf 828743702544842772) (lf 134154915848402) (lf 134154915848402)) (lf 2105583) (lf 1135014320695902262)) (node (node (lf 62126769446959) (lf 8855446063959214129210) (lf 62126769446959) (lf 62126769446959)) (node (lf 1843297) (lf 1044953867785797680) (lf 1843297) (lf 1843297)) (lf 3309863) (lf 196624))) (node (node (node (lf 11208302727) (lf 819750793317302296) (lf 11208302727) (lf 11208302727)) (node (lf 1548349) (lf 891794096455729172) (lf 1548349) (lf 1548349)) (lf 1639378441600868452) (lf 3285391)) (node (node (lf 5838921751) (lf 105561169854492) (lf 5838921751) (lf 5838921751)) (node (lf 16040714439) (lf 118754504335448) (lf 16040714439) (lf 16040714439)) (lf 66528440393833) (lf 10939727896)) (node (node (lf 1466531) (lf 113261375242286) (lf 1466531) (lf 1466531)) (node (lf 9076798001593970114710) (lf 7969939277134040809492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658034785) (lf 927847087293972544)) (node (node (lf 499763) (lf 1008911877701107776) (lf 499763) (lf 499763)) (node (lf 1876163) (lf 1098976173398458418) (lf 1876163) (lf 1876163)) (lf 3391803) (lf 95668786282512))) (node (node (node (lf 5033385995) (lf 1080966172666970136) (lf 5033385995) (lf 5033385995)) (node (lf 516155) (lf 93465736896554) (lf 516155) (lf 516155)) (lf 1974385) (lf 3441021)) (node (node (lf 6107144219) (lf 819750800967778350) (lf 6107144219) (lf 6107144219)) (node (lf 118211795902611) (lf 7969822176946659196936) (lf 118211795902611) (lf 118211795902611)) (lf 16846315739) (lf 119857706909724)) (node (node (lf 101716168335497) (lf 1080959576134516782) (lf 101716168335497) (lf 101716168335497)) (node (lf 14564376788) (lf 7969822195638356869162) (lf 14564376788) (lf 14564376788)) (lf 3326211) (lf 16107044931)) (node (node (lf 93696104730989123407855654) (lf 14362280022) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7852630117) (lf 9002983986652628320312) (lf 7852630117) (lf 7852630117)) (lf 3293509) (lf 12214255632))) (node (node (node (lf 1204243) (lf 1008926169741606936) (lf 1204243) (lf 1204243)) (node (lf 1153027620231151800) (lf 103361341546556) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16577880275) (lf 100066497314832)) (node (node (lf 270351) (lf 13825802318) (lf 270351) (lf 270351)) (node (lf 46734814781461) (lf 945837291111579668) (lf 46734814781461) (lf 46734814781461)) (lf 139105067245757) (lf 954870335063883822)) (node (node (lf 15772115115) (lf 8265105215404137693238) (lf 15772115115) (lf 15772115115)) (node (lf 53332555816989) (lf 945859281344233520) (lf 53332555816989) (lf 53332555816989)) (lf 3391773) (lf 1008926174237950042)) (node (node (lf 3825655833) (lf 8855446078252865290324) (lf 3825655833) (lf 3825655833)) (node (lf 15638257863) (lf 1098993765584617540) (lf 15638257863) (lf 15638257863)) (lf 3227987) (lf 14630469648)))) (node (node (node (node (lf 4630585349) (lf 95660598853656) (lf 4630585349) (lf 4630585349)) (node (lf 103916399648923) (lf 945830694914506760) (lf 103916399648923) (lf 103916399648923)) (lf 7315742795) (lf 3514795)) (node (node (lf 5704458261) (lf 1080959575597105180) (lf 5704458261) (lf 5704458261)) (node (lf 98531217821735768159698950) (lf 118753631862858) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2023543) (lf 107214866432024)) (node (node (lf 4362346525) (lf 9297978763947629002798) (lf 4362346525) (lf 4362346525)) (node (lf 134154915848340) (lf 7748479269057321205780) (lf 134154915848340) (lf 134154915848340)) (lf 2056431) (lf 927848738104918074)) (node (node (lf 1466419) (lf 116561118134336) (lf 1466419) (lf 1466419)) (node (lf 12987084341976450695200) (lf 134148203970608) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3440943) (lf 8053260304))) (node (node (node (lf 11208417415) (lf 981880382318559256) (lf 11208417415) (lf 11208417415)) (node (lf 8389107771) (lf 972858889748545556) (lf 8389107771) (lf 8389107771)) (lf 7449960527) (lf 3539313)) (node (node (lf 14429642887) (lf 14630469660) (lf 14429642887) (lf 14429642887)) (node (lf 1843407) (lf 127550597431391) (lf 1843407) (lf 1843407)) (lf 113643749955258445145505848) (lf 107214061027356)) (node (node (lf 1324114368627269638) (lf 11677925422) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 66526963769431) (lf 8560262109091584475156) (lf 66526963769431) (lf 66526963769431)) (lf 8657838145) (lf 105564055994432)) (node (node (lf 7852154901) (lf 117661569302606) (lf 7852154901) (lf 7852154901)) (node (lf 1892547) (lf 846777889579302968) (lf 1892547) (lf 1892547)) (lf 3350935) (lf 131952670539792))) (node (node (node (lf 5301739535) (lf 105561169854488) (lf 5301739535) (lf 5301739535)) (node (lf 1564859) (lf 105015306387506) (lf 1564859) (lf 1564859)) (lf 13577380161132323242032) (lf 3383707)) (node (node (lf 14698111123) (lf 1080959579355742254) (lf 14698111123) (lf 14698111123)) (node (lf 8043744303020015894674) (lf 972852292208853000) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16846119099) (lf 131952334995484)) (node (node (lf 101166412513416) (lf 8264979114614571089974) (lf 101166412513416) (lf 101166412513416)) (node (lf 51133398278219) (lf 846774590507466800) (lf 51133398278219) (lf 51133398278219)) (lf 3408145) (lf 16912769148)) (node (node (lf 101717107957911) (lf 14630715482) (lf 101717107957911) (lf 101717107957911)) (node (lf 958565) (lf 945859281344299068) (lf 958565) (lf 958565)) (lf 3227975) (lf 12482723856))) (node (node (node (lf 10134659219) (lf 123153356161048) (lf 10134659219) (lf 10134659219)) (node (lf 565315) (lf 115455096930372) (lf 565315) (lf 565315)) (lf 16309182643) (lf 1597456)) (node (node (lf 188431) (lf 15033761888) (lf 188431) (lf 188431)) (node (lf 51133264076821) (lf 1098959680723877908) (lf 51133264076821) (lf 51133264076821)) (lf 1153060609606975676) (lf 107214061633582)) (node (node (lf 1433647) (lf 1080963974181027894) (lf 1433647) (lf 1433647)) (node (lf 53332555767837) (lf 1098981670956531760) (lf 53332555767837) (lf 53332555767837)) (lf 3359007) (lf 1080987068958376032)) (node (node (lf 4362543129) (lf 981902374564741206) (lf 4362543129) (lf 4362543129)) (node (lf 16577781959) (lf 134148203970628) (lf 16577781959) (lf 16577781959)) (lf 3359063) (lf 16912449552))))) (node (node (node (node (node (lf 90117) (lf 117655797940240) (lf 90117) (lf 90117)) (node (lf 105565532897448) (lf 1080987063925211232) (lf 105565532897448) (lf 105565532897448)) (node (lf 66528037642341) (lf 8560262143176444936274) (lf 66528037642341) (lf 66528037642341)) (lf 3391835)) (node (node (lf 14161207443) (lf 102265856147484) (lf 14161207443) (lf 14161207443)) (node (lf 1728707) (lf 127550328922180) (lf 1728707) (lf 1728707)) (lf 68727597867093) (lf 119857706909712)) (node (node (lf 1319055) (lf 1080980470076670036) (lf 1319055) (lf 1319055)) (node (lf 51132995510293) (lf 8560090972305744085012) (lf 51132995510293) (lf 51132995510293)) (lf 1056887) (lf 981891933365026870)) (node (node (lf 96218744414351) (lf 116560715481146) (lf 96218744414351) (lf 96218744414351)) (node (lf 778331) (lf 127550328700976) (lf 778331) (lf 778331)) (lf 3178789) (lf 131952335061104))) (node (node (node (lf 2617319431) (lf 131948911755288) (lf 2617319431) (lf 2617319431)) (node (lf 138001260109979) (lf 74774039224328) (lf 138001260109979) (lf 138001260109979)) (lf 137454927306922) (lf 3342691)) (node (node (lf 14228299922) (lf 1008906378532012060) (lf 14228299922) (lf 14228299922)) (node (lf 1035945575395639430) (lf 115455097012306) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7986667575) (lf 116561319460888)) (node (node (lf 4362346513) (lf 105564793733166) (lf 4362346513) (lf 4362346513)) (node (lf 119311441748167) (lf 891794094777991188) (lf 119311441748167) (lf 119311441748167)) (lf 1958079) (lf 102265521111098)) (node (node (lf 837769598262853778) (lf 12885884992) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 843877) (lf 846774591044419634) (lf 843877) (lf 843877)) (lf 3424565) (lf 105557411463184))) (node (node (node (lf 13745036271621) (lf 864791188308672536) (lf 13745036271621) (lf 13745036271621)) (node (lf 8389107741) (lf 1098983322371915796) (lf 8389107741) (lf 8389107741)) (lf 16175194287) (lf 3506553)) (node (node (lf 48932092846101) (lf 1080980466318344220) (lf 48932092846101) (lf 48932092846101)) (node (lf 1728595) (lf 828737101985349640) (lf 1728595) (lf 1728595)) (lf 8389615707) (lf 105564055535644)) (node (node (lf 100616656707719) (lf 8265105211006091182126) (lf 100616656707719) (lf 100616656707719)) (node (lf 66526426865689) (lf 891803990382477350) (lf 66526426865689) (lf 66526426865689)) (lf 17248952513) (lf 14228676692)) (node (node (lf 499733) (lf 123159530176596) (lf 499733) (lf 499733)) (node (lf 1990819) (lf 101160036368440) (lf 1990819) (lf 1990819)) (lf 3506497) (lf 954858784151683088))) (node (node (node (lf 113261375774854) (lf 15033171992) (lf 113261375774854) (lf 113261375774854)) (node (lf 96718788228421268288241712) (lf 1044932977064927282) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 7852679251) (lf 105564055560256)) (node (node (lf 10478164982626875818004) (lf 954865386858905658) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 48933972369477) (lf 9002956938666584981512) (lf 48933972369477) (lf 48933972369477)) (lf 68727329366109) (lf 105564391891008)) (node (node (lf 1400875) (lf 116560447045686) (lf 1400875) (lf 1400875)) (node (lf 104576584825608357357895706) (lf 101159633616944) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326229) (lf 1008919579315667022)) (node (node (lf 7010591510958326464662) (lf 16107110512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7449944167) (lf 9002983988851651575868) (lf 7449944167) (lf 7449944167)) (lf 3293515) (lf 1008911876090232848)))) (node (node (node (node (lf 1335431) (lf 1080987063388209168) (lf 1335431) (lf 1335431)) (node (lf 1531963) (lf 666607518017028104) (lf 1531963) (lf 1531963)) (node (lf 132506789388457) (lf 1098997064119582808) (lf 132506789388457) (lf 132506789388457)) (lf 3277149)) (node (node (lf 7748434236364146507923) (lf 819750793317302300) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11953940565910645915652) (lf 134153237332036) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 139104664576213) (lf 10939727888)) (node (node (lf 1564827) (lf 100067235512366) (lf 1564827) (lf 1564827)) (node (lf 119311307530389) (lf 828743700263141396) (lf 119311307530389) (lf 119311307530389)) (lf 115457138689183988937637950) (lf 1080971125167358006)) (node (node (lf 1071961176664260750) (lf 12483231802) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1827035) (lf 108857825738800) (lf 1827035) (lf 1827035)) (lf 3326245) (lf 100059182202896))) (node (node (node (lf 4765048839) (lf 1376280) (lf 4765048839) (lf 4765048839)) (node (lf 9224227824150620029082) (lf 860288693830090772) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1639371844329750628) (lf 3178861)) (node (node (lf 3691192343) (lf 102262634922012) (lf 3691192343) (lf 3691192343)) (node (lf 99740291233317385788735498) (lf 118753631895640) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16577781943) (lf 123156241842200)) (node (node (lf 15033958561) (lf 8265006131814288850990) (lf 15033958561) (lf 15033958561)) (node (lf 8191327264458147414166) (lf 1044916484390289428) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8658067553) (lf 12886237248)) (node (node (lf 8929061901273685835922) (lf 8855401031261475225664) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1892581) (lf 97862709444658) (lf 1892581) (lf 1892581)) (lf 3506487) (lf 131948911755280))) (node (node (node (lf 1122438) (lf 100063611633688) (lf 1122438) (lf 1122438)) (node (lf 16980123837) (lf 972868785353195558) (lf 16980123837) (lf 16980123837)) (lf 16040911023) (lf 3375485)) (node (node (lf 84628054252200188107210760) (lf 1135030259721961500) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 102158438020456222074355730) (lf 801715505026449416) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16980599019) (lf 116561319460892)) (node (node (lf 8486285992611741450374) (lf 8855446057362144362542) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 123159866687700) (lf 1098969576328691750) (lf 123159866687700) (lf 123159866687700)) (lf 3227907) (lf 15033720928)) (node (node (lf 1499191) (lf 119861129461846) (lf 1499191) (lf 1499191)) (node (lf 7852597349) (lf 1098979471933341752) (lf 7852597349) (lf 7852597349)) (lf 3195205) (lf 95665565057040))) (node (node (node (lf 1225005489071464462) (lf 1080980466318344216) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 106115557171361) (lf 891813887665029176) (lf 106115557171361) (lf 106115557171361)) (lf 16846332147) (lf 10938974224)) (node (node (lf 10478164998020239958036) (lf 1008911880922333248) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 64327672045651) (lf 828743699055116308) (lf 64327672045651) (lf 64327672045651)) (lf 114852675792889672658288700) (lf 11275624568)) (node (node (lf 1342130966965346314) (lf 12214796342) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1126021967331868826) (lf 1044936275599491120) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3490073) (lf 116561319755860)) (node (node (lf 9076653868811560468630) (lf 8265123242996786741326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6912794663) (lf 972892974139195460) (lf 6912794663) (lf 6912794663)) (lf 3490127) (lf 13825064976)))) (node (node (node (node (lf 106663500726406) (lf 1135039055815114768) (lf 106663500726406) (lf 106663500726406)) (node (lf 94905178124558541550665754) (lf 105012487815176) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 131957033566376) (lf 3440993)) (node (node (lf 1946361877) (lf 954858784151683100) (lf 1946361877) (lf 1946361877)) (node (lf 12027664488512300269574) (lf 108858027245638) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 138554908754132) (lf 100066497314840)) (node (node (lf 1318945) (lf 8264961095818015064110) (lf 1318945) (lf 1318945)) (node (lf 118761551708308) (lf 9002839851673342902292) (lf 118761551708308) (lf 118761551708308)) (lf 2105567) (lf 864793393975787578)) (node (node (lf 62125695688721) (lf 1008908579166224442) (lf 62125695688721) (lf 62125695688721)) (node (lf 12987084341976450695256) (lf 118754504278064) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3162411) (lf 117653515730960))) (node (node (node (lf 13355786375) (lf 837765192095219736) (lf 13355786375) (lf 13355786375)) (node (lf 4362575931) (lf 81370236403732) (lf 4362575931) (lf 4362575931)) (lf 1957999) (lf 3457393)) (node (node (lf 12282159251) (lf 13825064988) (lf 12282159251) (lf 12282159251)) (node (lf 16040714383) (lf 127550328922204) (lf 16040714383) (lf 16040714383)) (lf 113643749955258445950943288) (lf 13087211544)) (node (node (lf 19596607492) (lf 116559910174766) (lf 19596607492) (lf 19596607492)) (node (lf 1777753) (lf 945837291782946836) (lf 1777753) (lf 1777753)) (lf 8658034753) (lf 981890282822516800)) (node (node (lf 4094058517) (lf 1080969471739166784) (lf 4094058517) (lf 4094058517)) (node (lf 1876131) (lf 8560262125584258891826) (lf 1876131) (lf 1876131)) (lf 3440955) (lf 105564391079952))) (node (node (node (lf 5033517067) (lf 102262634922008) (lf 5033517067) (lf 5033517067)) (node (lf 516151) (lf 12818350128) (lf 516151) (lf 516151)) (lf 62129856946281) (lf 3506557)) (node (node (lf 6107389979) (lf 837765199477293102) (lf 6107389979) (lf 6107389979)) (node (lf 120410819158163) (lf 828737104401334280) (lf 120410819158163) (lf 120410819158163)) (lf 16846315707) (lf 119859854393372)) (node (node (lf 128105521160359) (lf 9298239972726016966702) (lf 128105521160359) (lf 128105521160359)) (node (lf 15034163414) (lf 93463454973994) (lf 15034163414) (lf 15034163414)) (lf 3211529) (lf 16107724912)) (node (node (lf 93696104730989123407855638) (lf 138552827412566) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7315693637) (lf 101162318266424) (lf 7315693637) (lf 7315693637)) (lf 3342661) (lf 1080963973643681808))) (node (node (node (lf 1812111379) (lf 119854821228568) (lf 1812111379) (lf 1812111379)) (node (lf 1153027620231151776) (lf 108858027065412) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 16577880243) (lf 102265520603152)) (node (node (lf 221207) (lf 14228455508) (lf 221207) (lf 221207)) (node (lf 64327135158293) (lf 972858889278455828) (lf 64327135158293) (lf 64327135158293)) (lf 141304224719037) (lf 1008901984982138926)) (node (node (lf 1053944579064422562) (lf 8265123229802647207990) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 68725718605909) (lf 972880879511109680) (lf 68725718605909) (lf 68725718605909)) (lf 3440925) (lf 1008926176385433690)) (node (node (lf 8120639543) (lf 1008922872817385556) (lf 8120639543) (lf 8120639543)) (node (lf 15638257831) (lf 118753430536260) (lf 15638257831) (lf 15638257831)) (lf 3277139) (lf 15033171984)))) (node (node (node (node (lf 172037) (lf 105557411463192) (lf 172037) (lf 172037)) (node (lf 138001394393267) (lf 972852292678778888) (lf 138001394393267) (lf 138001394393267)) (lf 7315742763) (lf 3539297)) (node (node (lf 1946329093) (lf 95665565057052) (lf 1946329093) (lf 1946329093)) (node (lf 118211393151111) (lf 6376095818) (lf 118211393151111) (lf 118211393151111)) (lf 8121147479) (lf 105564055535640)) (node (node (lf 6509830173) (lf 102266258800686) (lf 6509830173) (lf 6509830173)) (node (lf 1761367) (lf 7969840197942238478356) (lf 1761367) (lf 1761367)) (lf 2056383) (lf 981891933633462330)) (node (node (lf 3959873587) (lf 117660629778496) (lf 3959873587) (lf 3959873587)) (node (lf 12987084341976450662432) (lf 6936804531906789441586) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3457327) (lf 138546786795536))) (node (node (node (lf 13355901063) (lf 1008901980485435416) (lf 13355901063) (lf 13355901063)) (node (lf 68723570860061) (lf 81370236551188) (lf 68723570860061) (lf 68723570860061)) (lf 7449731119) (lf 3252619)) (node (node (lf 14429905047) (lf 15033171996) (lf 14429905047) (lf 14429905047)) (node (lf 1974479) (lf 127558314983528) (lf 1974479) (lf 1974479)) (lf 113643749955257345633878072) (lf 100066497314844)) (node (node (lf 1324114369164140550) (lf 138550143057966) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 53332287348761) (lf 972858890620960788) (lf 53332287348761) (lf 53332287348761)) (lf 17249050865) (lf 107215269593152)) (node (node (lf 499769) (lf 131955220676686) (lf 499769) (lf 499769)) (node (lf 1892515) (lf 7969840217733447778360) (lf 1892515) (lf 1892515)) (lf 3375425) (lf 11275272208))) (node (node (node (lf 5301985295) (lf 13825064984) (lf 5301985295) (lf 5301985295)) (node (lf 1564855) (lf 97862910771250) (lf 1564855) (lf 1564855)) (lf 13577380161132323209264) (lf 3441023)) (node (node (lf 14698373275) (lf 864791195288076342) (lf 14698373275) (lf 14698373275)) (node (lf 8929206032956583854226) (lf 74772965261320) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 9298289549712696230074) (lf 10939727900)) (node (node (lf 127555698237606) (lf 105565330604086) (lf 127555698237606) (lf 127555698237606)) (node (lf 51133398278171) (lf 97861098684464) (lf 51133398278171) (lf 51133398278171)) (lf 3440913) (lf 16912449603)) (node (node (lf 135802102669491) (lf 138553095848026) (lf 135802102669491) (lf 135802102669491)) (node (lf 827461) (lf 103360267583548) (lf 827461) (lf 827461)) (lf 3293511) (lf 102262634922000))) (node (node (node (lf 10403094675) (lf 1135030259721961496) (lf 10403094675) (lf 10403094675)) (node (lf 581699) (lf 118753631862852) (lf 581699) (lf 581699)) (lf 2007157) (lf 113260637044752)) (node (node (lf 778263) (lf 16107503728) (lf 778263) (lf 778263)) (node (lf 64327403610181) (lf 6789203541226405904404) (lf 64327403610181) (lf 64327403610181)) (lf 140754468946108) (lf 878304194132918326)) (node (node (lf 26941189349415) (lf 9298239977124063477814) (lf 26941189349415) (lf 26941189349415)) (node (lf 68725987057693) (lf 108856349327408) (lf 68725987057693) (lf 68725987057693)) (lf 3440927) (lf 123156242038880)) (node (node (lf 8120705081) (lf 8855446079352376918102) (lf 8120705081) (lf 8120705081)) (node (lf 16577781927) (lf 127550597431364) (lf 16577781927) (lf 16577781927)) (lf 3424599) (lf 1008922871206674448))))) (node (node (node (node (node (lf 90119) (lf 1008926169741606928) (lf 90119) (lf 90119)) (node (lf 12886417590) (lf 9298240000213807661152) (lf 12886417590) (lf 12886417590)) (node (lf 1621357445551800420) (lf 9002984000946279481426) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3490139)) (node (node (lf 12013756563) (lf 1376284) (lf 12013756563) (lf 12013756563)) (node (lf 1459221260487139394) (lf 127558314950724) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 8389599349) (lf 123156241842192)) (node (node (lf 1564833) (lf 116559507816532) (lf 1564833) (lf 1564833)) (node (lf 64327672045589) (lf 9002812830075578630164) (lf 64327672045589) (lf 64327672045589)) (lf 1007735) (lf 1008906383028650038)) (node (node (lf 131403384938639) (lf 117660227125306) (lf 131403384938639) (lf 131403384938639)) (node (lf 778327) (lf 7248314416) (lf 778327) (lf 778327)) (lf 3195173) (lf 1135039058432458864))) (node (node (node (lf 4764803079) (lf 8053293080) (lf 4764803079) (lf 4764803079)) (node (lf 138001260044443) (lf 747678908379611156) (lf 138001260044443) (lf 138001260044443)) (lf 68727060930667) (lf 3178857)) (node (node (lf 14228299922) (lf 1080963973643681820) (lf 14228299922) (lf 14228299922)) (node (lf 12175328519692063694914) (lf 1044950569250971730) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16577880279) (lf 117658683621400)) (node (node (lf 6509830161) (lf 7600923345159537033262) (lf 6509830161) (lf 6509830161)) (node (lf 135804250415315) (lf 945837291111743508) (lf 135804250415315) (lf 135804250415315)) (lf 9445859000902036996286) (lf 107214866939962)) (node (node (lf 1089973376620322978) (lf 138551351017536) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 876645) (lf 7969840214434912895026) (lf 876645) (lf 876645)) (lf 3359031) (lf 229392))) (node (node (node (lf 1188959098322862084) (lf 12214255640) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12953559227) (lf 860288695038050342) (lf 12953559227) (lf 12953559227)) (lf 16040943823) (lf 3539321)) (node (node (lf 48932092846089) (lf 119854821228572) (lf 48932092846089) (lf 48932092846089)) (node (lf 102158438020456222141603906) (lf 846751500763267080) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 8389615675) (lf 1335324)) (node (node (lf 100617059360903) (lf 8855401021365870575662) (lf 100617059360903) (lf 100617059360903)) (node (lf 66526963769369) (lf 7969822193439333613606) (lf 66526963769369) (lf 66526963769369)) (lf 17248821441) (lf 14362894422)) (node (node (lf 958525) (lf 131955623329876) (lf 958525) (lf 958525)) (node (lf 8929278100447367282850) (lf 972878680487919672) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522881) (lf 963865983540641808))) (node (node (node (lf 26939175854089) (lf 16107044888) (lf 26939175854089) (lf 26939175854089)) (node (lf 96718788228421268288241696) (lf 1044957721042681906) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 7986896979) (lf 123156241842243)) (node (node (lf 85837127663781805736280084) (lf 1008908582387449914) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 64327403610195) (lf 972852293551194120) (lf 64327403610195) (lf 64327403610195)) (lf 68727329235005) (lf 1376419)) (node (node (lf 32438747488267) (lf 117659958689846) (lf 32438747488267) (lf 32438747488267)) (node (lf 138003407855771) (lf 891813885987192880) (lf 138003407855771) (lf 138003407855771)) (lf 3375385) (lf 1135020366734786638)) (node (node (lf 9076653869361651925158) (lf 138554572243056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7047274567) (lf 118753161986116) (lf 7047274567) (lf 7047274567)) (lf 3342667) (lf 1080969471201902608)))) (node (node (node (node (lf 1597575) (lf 123153356161040) (lf 1597575) (lf 1597575)) (node (lf 67623924883483) (lf 801715506838388744) (lf 67623924883483) (lf 67623924883483)) (lf 131957033582820) (lf 3318163)) (node (node (lf 1220629) (lf 837765192095219740) (lf 1220629) (lf 1220629)) (node (lf 11953940565910645915652) (lf 134148203995204) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 139104664461525) (lf 138549404860432)) (node (node (lf 1826971) (lf 7822239238048180518958) (lf 1826971) (lf 1826971)) (node (lf 134704470319253) (lf 828743701471100948) (lf 134704470319253) (lf 134704470319253)) (lf 2105595) (lf 107214598504502)) (node (node (lf 1071961176664227982) (lf 138550948364346) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1827031) (lf 115454895603760) (lf 1827031) (lf 1827031)) (lf 3162407) (lf 102258473893904))) (node (node (node (lf 9597689991) (lf 116559507521560) (lf 9597689991) (lf 9597689991)) (node (lf 9224227824150619963546) (lf 105013293121556) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1639378441600868458) (lf 3244397)) (node (node (lf 5838675991) (lf 12885426204) (lf 5838675991) (lf 5838675991)) (node (lf 12322920488879339945998) (lf 1044953867785855064) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16577650871) (lf 123158389325848)) (node (node (lf 1368227) (lf 864786794020339758) (lf 1368227) (lf 1368227)) (node (lf 9076798002144061571222) (lf 81371108769812) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8658067521) (lf 12885450816)) (node (node (lf 466995) (lf 963875881427320896) (lf 466995) (lf 466995)) (node (lf 1925349) (lf 1044932977064706098) (lf 1925349) (lf 1925349)) (lf 3522871) (lf 8053293072))) (node (node (node (lf 11275411590) (lf 12482723864) (lf 11275411590) (lf 11275411590)) (node (lf 138551351550138) (lf 91266713640998) (lf 138551351550138) (lf 138551351550138)) (lf 16040714415) (lf 3391869)) (node (node (lf 1269787) (lf 1135039055815114780) (lf 1269787) (lf 1269787)) (node (lf 120410953392339) (lf 6936804508817045258248) (lf 120410953392339) (lf 120410953392339)) (lf 16980599003) (lf 117658683621404)) (node (node (lf 8486322021408760414342) (lf 1008901982096457774) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 123159866687700) (lf 828755793683021866) (lf 123159866687700) (lf 123159866687700)) (lf 3285391) (lf 15033983072)) (node (node (lf 65424633159703) (lf 123159664394326) (lf 65424633159703) (lf 65424633159703)) (node (lf 7047258181) (lf 7969885253729721565240) (lf 7047258181) (lf 7047258181)) (lf 3227973) (lf 1135002771930857488))) (node (node (node (lf 10035244966473436872712) (lf 116556286296088) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 141300197728441) (lf 1044940129259290680) (lf 141300197728441) (lf 141300197728441)) (lf 16443662547) (lf 13086457872)) (node (node (lf 270363) (lf 1080969474960392256) (lf 270363) (lf 270363)) (node (lf 51132995624981) (lf 846758097833033748) (lf 51132995624981) (lf 51132995624981)) (lf 114852675792889672121417788) (lf 11678277678)) (node (node (lf 12550791339) (lf 138550679928886) (lf 12550791339) (lf 12550791339)) (node (lf 137453853434010) (lf 1098979471933243440) (lf 137453853434010) (lf 137453853434010)) (lf 3244315) (lf 1008923975214694486)) (node (node (lf 1515577) (lf 8265123246295321624660) (lf 1515577) (lf 1515577)) (node (lf 16040927463) (lf 115454895603780) (lf 16040927463) (lf 16040927463)) (lf 3539279) (lf 14227767312)))) (node (node (node (node (lf 1409359877) (lf 138546787581968) (lf 1409359877) (lf 1409359877)) (node (lf 94905178124558541550600218) (lf 74773166587912) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1925227) (lf 3473761)) (node (node (lf 46731190542357) (lf 963865983540641820) (lf 46731190542357) (lf 46731190542357)) (node (lf 12027736546106338197510) (lf 1044943972181205062) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 134706416615636) (lf 107214597963800)) (node (node (lf 2214830105) (lf 8855256906177794457646) (lf 2214830105) (lf 2214830105)) (node (lf 1098997070630109332) (lf 846758098370002964) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 2105535) (lf 12482797626)) (node (node (lf 62126769446929) (lf 9298167921729048674362) (lf 62126769446929) (lf 62126769446929)) (node (lf 12986944728738600517664) (lf 1098997064119550000) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3326251) (lf 123151744958480))) (node (node (node (lf 11208351879) (lf 11677319192) (lf 11208351879) (lf 11208351879)) (node (lf 68723839311931) (lf 945860935041040404) (lf 68723839311931) (lf 68723839311931)) (lf 7584211023) (lf 3482023)) (node (node (lf 14429642899) (lf 14227767324) (lf 14429642899) (lf 14429642899)) (node (lf 131405532684431) (lf 127558314950748) (lf 131405532684431) (lf 131405532684431)) (lf 113643749955258445950812216) (lf 138549404860440)) (node (node (lf 1368103) (lf 123156980039726) (lf 1368103) (lf 1368103)) (node (lf 66526426882133) (lf 9002956945263654748180) (lf 66526426882133) (lf 66526426882133)) (lf 8657969249) (lf 1008911880586788928)) (node (node (lf 417813) (lf 9298239982621621616704) (lf 417813) (lf 417813)) (node (lf 1925351) (lf 972875383295377458) (lf 1925351) (lf 1925351)) (lf 3506491) (lf 1376272))) (node (node (node (lf 1171471) (lf 12885426200) (lf 1171471) (lf 1171471)) (node (lf 516143) (lf 108858027065392) (lf 516143) (lf 516143)) (lf 62129856913457) (lf 3539325)) (node (node (lf 85232590957988797898440714) (lf 864786797241565230) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 133605092909203) (lf 7969840191345168711688) (lf 133605092909203) (lf 133605092909203)) (lf 16846250203) (lf 123156241842204)) (node (node (lf 128104447402121) (lf 1135002771931463726) (lf 128104447402121) (lf 128104447402121)) (node (lf 15034163412) (lf 1098971775351947306) (lf 15034163412) (lf 15034163412)) (lf 3293449) (lf 1335416)) (node (node (lf 93696104730989123407757334) (lf 123159932829786) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 893029) (lf 1098979471933538360) (lf 893029) (lf 893029)) (lf 3162439) (lf 100063611633680))) (node (node (node (lf 5570207763) (lf 1135026961187029016) (lf 5570207763) (lf 5570207763)) (node (lf 1153027620231119008) (lf 12818399300) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16846315731) (lf 105564055535632)) (node (node (lf 221199) (lf 14362673238) (lf 221199) (lf 221199)) (node (lf 51133264076869) (lf 81370034864148) (lf 51133264076869) (lf 51133264076869)) (lf 140754468946164) (lf 1008913530592428078)) (node (node (lf 1548459) (lf 8855446061760190873654) (lf 1548459) (lf 1548459)) (node (lf 68725718605853) (lf 103360267518000) (lf 68725718605853) (lf 68725718605853)) (lf 3490077) (lf 119859854639194)) (node (node (lf 35737953558553) (lf 9298239993616737894484) (lf 35737953558553) (lf 35737953558553)) (node (lf 16040911047) (lf 118754504278084) (lf 16040911047) (lf 16040911047)) (lf 3293523) (lf 16107044880)))) (node (node (node (node (lf 4630683653) (lf 229400) (lf 4630683653) (lf 4630683653)) (node (lf 138001394393243) (lf 74773166784520) (lf 138001394393243) (lf 138001394393243)) (lf 7181262891) (lf 3162467)) (node (node (lf 5704491029) (lf 1135002771930857500) (lf 5704491029) (lf 5704491029)) (node (lf 1035945575865442498) (lf 127558314950730) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 8121147447) (lf 107215269134360)) (node (node (lf 2214797329) (lf 8855274920576303972398) (lf 2214797329) (lf 2214797329)) (node (lf 48934106488855) (lf 846758099980615700) (lf 48934106488855) (lf 48934106488855)) (lf 2023663) (lf 1008913531397734458)) (node (node (lf 3959840787) (lf 119859653066816) (lf 3959840787) (lf 3959840787)) (node (lf 17248821465) (lf 828760192534904882) (lf 17248821465) (lf 17248821465)) (lf 3506479) (lf 11274518544))) (node (node (node (lf 13356032135) (lf 1080959575597105176) (lf 13356032135) (lf 13356032135)) (node (lf 4362575901) (lf 1044916484390510612) (lf 4362575901) (lf 4362575901)) (lf 16175194347) (lf 3375481)) (node (node (lf 48929945346057) (lf 16107044892) (lf 48929945346057) (lf 48929945346057)) (node (lf 16175079631) (lf 1099005867393450088) (lf 16175079631) (lf 16175079631)) (lf 2056315) (lf 107214597963804)) (node (node (lf 100617059377319) (lf 927837188803641390) (lf 100617059377319) (lf 100617059377319)) (node (lf 66526426882073) (lf 9002983966861419020308) (lf 66526426882073) (lf 66526426882073)) (lf 17249050849) (lf 1135012670153392192)) (node (node (lf 466965) (lf 13825409102) (lf 466965) (lf 466965)) (node (lf 1990891) (lf 846777892263657528) (lf 1990891) (lf 1990891)) (lf 3408193) (lf 819750793317302288))) (node (node (node (lf 11745222791) (lf 14227767320) (lf 11745222791) (lf 11745222791)) (node (lf 1564847) (lf 891810589130145842) (lf 1564847) (lf 1564847)) (lf 16175194345) (lf 3506559)) (node (node (lf 119859250946194) (lf 12215189558) (lf 119859250946194) (lf 119859250946194)) (node (lf 8929206034056095482002) (lf 74774039003144) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2072701) (lf 13087211548)) (node (node (lf 127554691580040) (lf 8855301946572114755638) (lf 127554691580040) (lf 127554691580040)) (node (lf 67626206978123) (lf 972875381952888880) (lf 67626206978123) (lf 67626206978123)) (lf 3457297) (lf 16913031292)) (node (node (lf 101717107859607) (lf 131956428636256) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443580645) (lf 103361341325372) (lf 16443580645) (lf 16443580645)) (lf 3162443) (lf 12885426192))) (node (node (node (lf 12013707411) (lf 131949449314328) (lf 12013707411) (lf 12013707411)) (node (lf 614467) (lf 122610042732612) (lf 614467) (lf 614467)) (lf 68727597867123) (lf 116559171977232)) (node (node (lf 86441664369572614215221262) (lf 1376376) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 48933972254741) (lf 6936777493816350752788) (lf 48933972254741) (lf 48933972254741)) (lf 139105000128700) (lf 13087719478)) (node (node (lf 91277957943850287122169870) (lf 105565599039546) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 68725718556701) (lf 115454224400432) (lf 68725718556701) (lf 68725718556701)) (lf 3473695) (lf 123158389522528)) (node (node (lf 8120639513) (lf 8855446081551400173658) (lf 8120639513) (lf 8120639513)) (node (lf 15503777959) (lf 1099005860212703300) (lf 15503777959) (lf 15503777959)) (lf 3490135) (lf 1080980466318344208))))) (node (node (node (node (node (lf 9518817189505810874372) (lf 119854821228560) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 12416630952) (lf 1135030259722158176) (lf 12416630952) (lf 12416630952)) (node (lf 1621361843598311524) (lf 1098993765584699474) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3178845)) (node (node (lf 14161240211) (lf 116559507521564) (lf 14161240211) (lf 14161240211)) (node (lf 1459212463387459588) (lf 12818677828) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 8121131093) (lf 123158389325840)) (node (node (lf 1269911) (lf 1080987067146436704) (lf 1269911) (lf 1269911)) (node (lf 64327135043605) (lf 6936804515414115024916) (lf 64327135043605) (lf 64327135043605)) (lf 1007711) (lf 1008913531129298998)) (node (node (lf 855780147877691534) (lf 123157785346106) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 778319) (lf 134148203774000) (lf 778319) (lf 778319)) (lf 3227941) (lf 138549404860536))) (node (node (node (lf 2617434119) (lf 138546786828312) (lf 2617434119) (lf 2617434119)) (node (lf 7010609527555859234970) (lf 860285395295158292) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 68727060930661) (lf 3211625)) (node (node (lf 14228299922) (lf 12482723868) (lf 14228299922) (lf 14228299922)) (node (lf 12175256455500754599946) (lf 1044957723190165586) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16577880247) (lf 117660831105048)) (node (node (lf 6510092321) (lf 7822284274044454305838) (lf 6510092321) (lf 6510092321)) (node (lf 119311441748119) (lf 972858889278619668) (lf 119311441748119) (lf 119311441748119)) (lf 8658067577) (lf 1135009371618508858)) (node (node (lf 1089971177395601554) (lf 8855392024062220468288) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 876647) (lf 8560136024794692288562) (lf 876647) (lf 876647)) (lf 3408183) (lf 119852807454736))) (node (node (node (lf 1188963496369373188) (lf 1008906378532012056) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 139101174472891) (lf 91265841004582) (lf 139101174472891) (lf 139101174472891)) (lf 16040943791) (lf 3187075)) (node (node (lf 84626873552489231146975240) (lf 1080987063388209180) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 102157552558725185994768402) (lf 74771354484744) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 8255135803) (lf 1597468)) (node (node (lf 6715398561535624495238) (lf 8265123225404600696878) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12691792317210438565912) (lf 7969840207837843128358) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3187075) (lf 14631067738)) (node (node (lf 958485) (lf 14228062292) (lf 958485) (lf 958485)) (node (lf 1876069) (lf 101161244327992) (lf 1876069) (lf 1876069)) (lf 3547567) (lf 1008901980485435408))) (node (node (node (lf 1224996691971784712) (lf 983064) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 96718788228421268288176160) (lf 105015709040696) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 7718199347) (lf 138549404860483)) (node (node (lf 10478164998020239958042) (lf 12886278208) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 48933972369429) (lf 9002983960264349253640) (lf 48933972369429) (lf 48933972369429)) (lf 68726792364093) (lf 1597608)) (node (node (lf 1342130966965370923) (lf 123157516910646) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 137453853434066) (lf 972878680487821360) (lf 137453853434066) (lf 137453853434066)) (lf 3408153) (lf 963886881576763476)) (node (node (lf 9076653869361651925142) (lf 16912449656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047274535) (lf 6174621764) (lf 7047274535) (lf 7047274535)) (lf 3359055) (lf 105561169854480)))) (node (node (node (node (lf 1335443) (lf 1135030259721961488) (lf 1335443) (lf 1335443)) (node (lf 94902964506261946789871642) (lf 860288693024784392) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 128108541542568) (lf 3375457)) (node (node (lf 1677893651) (lf 864786790262095900) (lf 1677893651) (lf 1677893651)) (node (lf 1630279) (lf 945864779774967878) (lf 1630279) (lf 1630279)) (lf 1135041812513980628) (lf 10938974232)) (node (node (lf 1237135) (lf 7896026214343152943150) (lf 1237135) (lf 1237135)) (node (lf 134704738771093) (lf 8560117993903508357140) (lf 134704738771093) (lf 134704738771093)) (lf 2105591) (lf 1135007172595253302)) (node (node (lf 35737416622097) (lf 954865383637680186) (lf 35737416622097) (lf 35737416622097)) (node (lf 1827023) (lf 118753430536240) (lf 1827023) (lf 1827023)) (lf 3211559) (lf 105557411430416))) (node (node (node (lf 10134560903) (lf 11275272216) (lf 10134560903) (lf 10134560903)) (node (lf 9224227823600260169882) (lf 81370236354580) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1639378441399517284) (lf 3342701)) (node (node (lf 3691175955) (lf 1080969471201902620) (lf 3691175955) (lf 3691175955)) (node (lf 12322920488879339913230) (lf 1044957723592818776) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 1112522164304265398) (lf 131952334995480)) (node (node (lf 1400995) (lf 9298023799943902789678) (lf 1400995) (lf 1400995)) (node (lf 9076798002144061472918) (lf 1098959680724041748) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8658034801) (lf 13087801408)) (node (node (lf 3825623061) (lf 8855446067257749012544) (lf 3825623061) (lf 3825623061)) (node (lf 1990885) (lf 97863783186482) (lf 1990885) (lf 1990885)) (lf 3359035) (lf 138546786828304))) (node (node (node (lf 1376393) (lf 1008908577555300376) (lf 1376393) (lf 1376393)) (node (lf 532543) (lf 105014769516586) (lf 532543) (lf 532543)) (lf 8855513644349823500462) (lf 3416479)) (node (node (lf 3959660571) (lf 138546787581980) (lf 3959660571) (lf 3959660571)) (node (lf 133605092925651) (lf 828737102790721544) (lf 133605092925651) (lf 133605092925651)) (lf 16980598971) (lf 117660831105052)) (node (node (lf 8486322024707295297670) (lf 9298167915131978907694) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123159866687700) (lf 828755794891046954) (lf 123159866687700) (lf 123159866687700)) (lf 3318163) (lf 16107462768)) (node (node (lf 93694038668630720082395158) (lf 131955757547606) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 860261) (lf 972878681830260792) (lf 860261) (lf 860261)) (lf 3260741) (lf 864791188308672528))) (node (node (node (lf 1225005489071464456) (lf 117655797940248) (lf 1225005489071464456) (lf 1225005489071464456)) (node (lf 869299194305118368) (lf 105015977476156) (lf 869299194305118368) (lf 869299194305118368)) (lf 16443662515) (lf 11275624464)) (node (node (lf 270359) (lf 105564391538752) (lf 270359) (lf 270359)) (node (lf 64327135158341) (lf 81368424251412) (lf 64327135158341) (lf 64327135158341)) (lf 114852675792886373586534460) (lf 13087653934)) (node (node (lf 15772016811) (lf 954863184614424630) (lf 15772016811) (lf 15772016811)) (node (lf 68725987057755) (lf 103358656905264) (lf 68725987057755) (lf 68725987057755)) (lf 3375389) (lf 1135024764781297750)) (node (node (lf 4362543159) (lf 981901275053113428) (lf 4362543159) (lf 4362543159)) (node (lf 16577798375) (lf 115455969345604) (lf 16577798375) (lf 16577798375)) (lf 3162451) (lf 14362001424)))) (node (node (node (node (lf 73733) (lf 11274518552) (lf 73733) (lf 73733)) (node (lf 103916399648939) (lf 74773166637064) (lf 103916399648939) (lf 103916399648939)) (lf 8255283307) (lf 3490145)) (node (node (lf 1677893637) (lf 1008901980485435420) (lf 1677893637) (lf 1677893637)) (node (lf 12027736550504384708614) (lf 108858899685446) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 138554908639444) (lf 102265520603160)) (node (node (lf 2214830097) (lf 819750797746552878) (lf 2214830097) (lf 2214830097)) (node (lf 134154714497172) (lf 846758098772656148) (lf 134154714497172) (lf 134154714497172)) (lf 2056439) (lf 13087752250)) (node (node (lf 1369155863667154960) (lf 113262583201856) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 106390194929471084095537184) (lf 127550328897584) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3359023) (lf 131948911722512))) (node (node (node (lf 13355835527) (lf 927837185984806936) (lf 13355835527) (lf 13355835527)) (node (lf 4094124061) (lf 945837291984273428) (lf 4094124061) (lf 4094124061)) (lf 7584210991) (lf 3506545)) (node (node (lf 12282159239) (lf 14362001436) (lf 12282159239) (lf 12282159239)) (node (lf 1071978770998018190) (lf 7248535644) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 113643491687329514818043960) (lf 138551552344088)) (node (node (lf 1324087980348203014) (lf 131953073193006) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 48934106603545) (lf 972858889547218964) (lf 48934106603545) (lf 48934106603545)) (lf 8657969217) (lf 1080969474624847936)) (node (node (lf 958515) (lf 1135012667536113728) (lf 958515) (lf 958515)) (node (lf 1990887) (lf 9002983983354093436978) (lf 1990887) (lf 1990887)) (lf 3522875) (lf 116559507521552))) (node (node (node (lf 3154255887) (lf 1008911876090232856) (lf 3154255887) (lf 3154255887)) (node (lf 1581247) (lf 860288695843356722) (lf 1581247) (lf 1581247)) (lf 62129722695729) (lf 3359103)) (node (node (lf 12550627475) (lf 11678318638) (lf 12550627475) (lf 12550627475)) (node (lf 8929206034056162730178) (lf 945830694041976840) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16846250171) (lf 123158389325852)) (node (node (lf 128105521160329) (lf 102266795671606) (lf 128105521160329) (lf 128105521160329)) (node (lf 1794139) (lf 828760191729549360) (lf 1794139) (lf 1794139)) (lf 3375377) (lf 1597560)) (node (node (lf 101717107957927) (lf 131956025983066) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852564549) (lf 891816085010546748) (lf 7852564549) (lf 7852564549)) (lf 3211591) (lf 1135007169977434128))) (node (node (node (lf 5570453523) (lf 1080987063388209176) (lf 5570453523) (lf 5570453523)) (node (lf 1597507) (lf 6375948356) (lf 1597507) (lf 1597507)) (lf 16846315699) (lf 1335312)) (node (node (lf 778267) (lf 14631108698) (lf 778267) (lf 778267)) (node (lf 64327672078421) (lf 81371108605972) (lf 64327672078421) (lf 64327672078421)) (lf 1153060609606975676) (lf 95668451344430)) (node (node (lf 1540266) (lf 9298167919530025418806) (lf 1540266) (lf 1540266)) (node (lf 68725987057749) (lf 1044938474622779440) (lf 68725987057749) (lf 68725987057749)) (lf 3522845) (lf 1080987066810892384)) (node (node (lf 66524279136281) (lf 8265123247394833252438) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040911015) (lf 1098997064119550020) (lf 16040911015) (lf 16040911015)) (lf 3342675) (lf 983056)))) (node (node (node (node (lf 565253) (lf 119852807454744) (lf 565253) (lf 565253)) (node (lf 102816351084699) (lf 1044940126038065160) (lf 102816351084699) (lf 102816351084699)) (lf 16040943787) (lf 3195235)) (node (node (lf 83418980732527781374738436) (lf 12214255644) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 963883583311200390) (lf 7248535626) (lf 963883583311200390) (lf 963883583311200390)) (lf 7986896983) (lf 1335320)) (node (node (lf 4362346521) (lf 837765196256067630) (lf 4362346521) (lf 4362346521)) (node (lf 103367511432038939215151126) (lf 8560136008302017871892) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2023615) (lf 1080966176089964602)) (node (node (lf 102816619585683) (lf 123158187999296) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101272225) (lf 7305739413381651562546) (lf 15101272225) (lf 15101272225)) (lf 3326257) (lf 95660598853648))) (node (node (node (lf 1122313) (lf 95665565057048) (lf 1122313) (lf 1122313)) (node (lf 8389140541) (lf 1044957719029415956) (lf 8389140541) (lf 8389140541)) (lf 16175194343) (lf 3424633)) (node (node (lf 31337759285257) (lf 983068) (lf 31337759285257) (lf 31337759285257)) (node (lf 1974497) (lf 6789068426640514777096) (lf 1974497) (lf 1974497)) (lf 8389615731) (lf 102265520603164)) (node (node (lf 96218610196615) (lf 8265096203806836424750) (lf 96218610196615) (lf 96218610196615)) (node (lf 66526963769429) (lf 81371108966420) (lf 66526963769429) (lf 66526963769429)) (lf 17249050817) (lf 13825761358)) (node (node (lf 958521) (lf 138552290541646) (lf 958521) (lf 958521)) (node (lf 1925315) (lf 9002857885863061717048) (lf 1925315) (lf 1925315)) (lf 3440961) (lf 864786790262095888))) (node (node (node (lf 13892706439) (lf 14362001432) (lf 13892706439) (lf 13892706439)) (node (lf 1581121) (lf 972875382422962226) (lf 1581121) (lf 1581121)) (lf 17248952553) (lf 3539327)) (node (node (lf 51131384569877) (lf 100066833399862) (lf 51131384569877) (lf 51131384569877)) (node (lf 1744981) (lf 1098953083654275080) (lf 1744981) (lf 1744981)) (lf 68727732084845) (lf 138549404860444)) (node (node (lf 1044936279962468488) (lf 864791192066850870) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 51133398212635) (lf 97863783039024) (lf 51133398212635) (lf 51133398212635)) (lf 3490065) (lf 954876383787122766)) (node (node (lf 100617327796375) (lf 15033368672) (lf 100617327796375) (lf 100617327796375)) (node (lf 16376463589) (lf 1098981670956597308) (lf 16376463589) (lf 16376463589)) (lf 3195211) (lf 954868679756480528))) (node (node (node (lf 14161191059) (lf 1135039055815114776) (lf 14161191059) (lf 14161191059)) (node (lf 680003) (lf 6376095812) (lf 680003) (lf 680003)) (lf 8121131123) (lf 116561319460880)) (node (node (lf 1319067) (lf 16912810108) (lf 1319067) (lf 1319067)) (node (lf 64327403610133) (lf 801722102096216084) (lf 64327403610133) (lf 64327403610133)) (lf 140754468896956) (lf 927848737836482614)) (node (node (lf 91277957943850287122137102) (lf 864793391090106426) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12839492374438441861204) (lf 118753161936944) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3490079) (lf 1135030262339436640)) (node (node (lf 66524816023577) (lf 1008926171352268890) (lf 66524816023577) (lf 66524816023577)) (node (lf 1908841) (lf 134148204101700) (lf 1908841) (lf 1908841)) (lf 3293529) (lf 1008923970718318608))))))
set_option maxRecDepth 524288 in
private def p18400 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15862e3856081fb186407e45758c3215d22f5c6190bd516e630c86048abf18642af456b8c3215aa003c5b9000d167e2dc859e8b1716e42c545ff8c1a17fa2fac60d0be918c631a86328b3718d42cd45a38c82168a2fdc6410bf5188e327864c8c07193c30145b18c9e16c230ec6590c39154632c85508c03196430045f98cb217e22f3c6590bcd16be32c85ae8b4b19642d2460b8c62182a06ac63b01a9182631d86088bc318ec2f045818c8e16022f7c6470bdd142e32f850a8c431974285461f8cb6142a30ec6570a150ea630f83a88b0318741d4457f8c460ea22bec621075103f62bf80fc8af715f407e45798b0203f22b6c57b01f915462bc80fc81ab15b406a40078aa2001a2a5c54b000d15c608d8381073218443278571019e039432684c509d6183c32c85af0372084a107c251041d084e1288212842b094410a436187060d8218fc385063d0c861c28320855f0e1c15742a784fa0a9a154c27d05510a9613e82a4872f0e041cb439387020e4a1cac3810729303e17e8c0e9953049c654422984b208a213ac12904e9324e12c8c9299330a0c64c4c73824a31ca62cc53918b105ae20e816a98db11e46364c3784f230da62bc25118ad313e13d8c4e88630974218418984ba062215bc38f056d0d9e1c58366892f04c424b41e584b607920f4c25b03d107ae12d81ea85af0a0c16b422f84b208ba113c259044d0536096814c829f04b40a741a38262068a0d3c131034d0b7614182dc85b30a0c16c4147825a051a151c28105450cc61c68330865f0e34197432d871a0cb20f1c25b03c5079e12d81e6835704c40d541a5826206920d4c131035105ce097817285430a04150429d85020a7214fc281053d0b6e14182da86530e34194432b871a0caa138c25704e109be12b826e86d70e2c1b5436987160da21b6c38b06d9325e1418c96986b0e3461a4c518262314261cc25b187110b6096842c996f0f746564cb587ba1242659c0c90ad3184c1fbc6410ad1062e0a3814d07ee062a658c07f014d32be1db84908bfb18642fe45a98c8216a2656c44308c106162928185022132ae02e8012851709e41454ca9870214e41cb4b3196620b9417f82fb16492cc659882f305de2c9a598cb31060e2faa653c0cf01c932961798bec9947046c30d80e50aef171c2bb4229899e08a21cdc381073532861f9840e993f10fc21e83c4993b184c31fc6410c7d0b9e5978bf705ce2fc2603cb4117f20bc46034c9b8a1e145c27a4be196422f841788bde8457096411545958b72165264cc07f05b501260048048869f0e341c4834e992f0e2c1c682d687f70fec1fb8524992b05b4114492d832624b2649c4cf0455315629d8c548aab18342aa4c9185020fc41504149825a0fcc0a4422d84b208b2647c259099e08b2646c527090a13aa0c6c25d0319322e0c48c898896111c1e2428784f20a1a643c33d0676277a13ac54504e932161e6828a990724e44d1818f0fed320629484ea82d7014c0b54c7f892611b4189428d87a60a322e8c60d0ba1158e2dc856291bf0ff446f4c7d8a7e13ea63dc12500ae157630a86350aba01aa63cc545025209ca63bc43704aa064c02b817c98eb14b41324c73870214d41cc4c71818a0304584416980a605a2637c3d907aa2ffa636c08905b9074e12981d298b3093c62c4c6b80320a220d0c01312be06840f345978cb2165a071c3810732038c634c61118cf193c2b84c65899613241e2414b825a052a46fc12d11bd318e12b827481eb03d40354c61899a13ea1b1c0d106c5317e1c0812718b20e6462ec5c30c2f186430b4c5b849613da62cc12704d1315e26380d30425135e12c84d718ab10f429243a187120e82629c38b04b213642924c5188f202240d34c4f87d600ac14b46498266011602285538b0a19242a94c4d80fa0282625c4cf0a49312629d84f4988f18b42c34c45899a13d2621c5470b91310622b842a987f10642154c3d883610aa5e8c1c517a130ee2e6862d8c7618b22a7c3c7178a09e400f8c3b0b12153c2e8828898772f1400f83c7026530e625680bb03cd17762ee86470b9130de1eb801d060e0a3261ac4ad01760cb2619c11b01fa0e5c2bc86590c1d30c6056849b019612e4617c56b0c32190a616c30f015130ae0818101031a14740f4443188860632216c3f302a6077401c814c874b10c41d2842c98530284613c07b00f2044260ec25d031513fe1c7844d056d13f627e850d09fd2d4e0988c1c8bb718342ed45d58c8e17722a3c5470ba9164e32385928c4f106c61345f3883610645a9454d8a9a17ca14ac3e5052915262a486268baf15242eb45f18bc218ec2f84c278c5610ba612c5dd0c8e18aa2c7c6490b1d061e12e81868bc7153c2f1458d8c8e1632611c07f0616029a610c6350ab9307e05a80b90025257e05b80b3002509ce12b827291df015c0c7806c91bf00f40a64267849e099a24bc07d034d124e24b83af0925236e46d81fb03de237a46dc8ef03e6236a421cc1f12be07f40f9884292bf307c4af81f110b1307e0fd81ef03f2212a60ec07d08de069a60dc12d001a0ee40a74c1983ae08125d0cba1183206fc0d68ba8974306ec5d04c1998322e860e281b1174130665cd81b7177d305e0fc81fb0d65305601a80390221304e0c881950f953046289850d01b60daa607c2e305ea2cca606c12704c9) (ReplayFast.packedGroup 6 0x6926b1c46d1ac30f7424a4d5f8b121744144429787ca009414b427f88ce01dc13f4a45861a32c212bc25b04ae08144218a44993311b464c414784b6097401881469a5310dc694431f867a0c7a6aec251098a18726adc239047e25f266ac5370246065466a4d59803e339e1428ce702650b561db82a105a9355e097812d03110b5616a833088e711dc2394d55893a066c0f981d089db13142764d53983a06340b78141078933ee02d8cfa9aa3143c28e8460937b0dbc261852b023633c412189bc99b7036c66d49f38a5627ca6a7ccbf04d135360678d4b898a084a647c249191d352629e824909f5351e25581ea9a8b04946844d4386f6039a18fc0ad09360c7a6a0c5a90b65195611d86549a7f020c0094d3d86120cc2043c1f7010d07560fb80ab093a0752643c863190e27322b4c56910cd34ee05d8330904f0dbc4134d399a7227441a2885e9a730ce419d88669a6f126c25a4087815609d2041c0870106044269ac341138d15a619f885c84eb14c409083450ad102c605882749a6716c42de4cbd824e32f2209c46f0929104620883ab082503d608b855f0aea03d20a2c05d028a0632682cd0500d534c6166832c981b0e0419d80ad181a0e6a063c0cf04a2045c07085730ade0fdc2a88065018d34be011813a909711344254d2d821e07aa695c093022a0392694c19308b1349e0cd8c569a47066c10944a38162128a615c07d0345304605d832e93e70e5c4decc2b09d5128e1c282510946066c0e985ad0a1524f602c80571279263e16e831692df32ac0c6486f85060da2425c061031909d625181d284df22fc3fb826f13c609d44d1482f8096201e00480a084eb13744378493100e09d41be89c684eb095c13a8c7909ba124c0548245105e024c5a08489120a263c1008d2312dd20be429882f1a4608044254807822e27cc1be8c11100d21be12b89df18f209d42a282b907420d24693886e8acf159c070486f848a26f44c58387098a34a40678251022e34ac4b5886f042534ae0cd896a9a53080447e4d2780b226f2437c5b501fa02ac058886e9a4b15e42f64d23898a033c08b819b042616d42ba80e69a2b08046318cef8a1e14446904c818aee039a608cc1113e612245cc4c118326346c4a6480793e6264c244809d019e131407285771901195606784c50caa039a3ddc3f70ad915c61bd857084df22fc295811b06f633c42b8861118ce33bc3f387db02360914139826f0a1a1eec10087990126039406680d10456201c6288c1099df046c678861118ce0dec6778d2510f933be68a811b06f633c43088c6719de349442c4d1f827a06240c3851d1a3d33be1bd811b19e218446338d2303260914677883f1a4b024c075457d855e0ab41f2857d0551348e1bd852b0ae2262a690c13d031a347e08781e89a2b345445f4d1d859a30d268dc24519dd34660b68c5580c2315268bc24516e934561bd852b0ae20dec5ba8d150fce09143ed4d1582360dec678861118ce185461080f48b9715242e54d13807e04d41ff815e9a230fdc2df82689973049c65c4d0f80fa0292686c26701ce342e2ba85c29a1301640354cef845a05b413980ff020633ba683c51919a117e62fc860f0735067e0cf8012842b033c11d82149a0b30842bd46038c0617a2681c50f0a2e13ea680c53d19ff133c27d4cfd894a149267dc43b055911ce239852499f3150c139417d887605f267bc5490b0933d62e185e38c2e0e6a2bec5e30af933ce019804a8cbb015c21b865c99e30dec2958398845b05b42868511045a04246684c7b832631ea677ccd119db14641164215898a0852675c36b18a208aa674c26709da188c2de4569873615a40654ce78b16174a672c5970aad338e0b7842299c3099463a80ca99bf257c0f44cdd80b60aba66dc4d906d5333e667833099b3065465c4c8b886a322a66bc18f00ae33561338cd3997e01aa668c16d1839333e628822e8cab13b42bbc5770ca9333606984c7042903d607a80e6999702b40654cc9859a0d9a663c435055910be623842e998b18dc22d4cc381b613641b64cc18a6e099a65fc55f0b8532f629c82669977123427a4cb98a72099c64acc5d0731322e02c82ac990b0f7420746398b8a18e22b3cc670acd31d62b585c298d7185c31b4c5f8886307262ac44d183930ce21d817e8a9b15342e74c3189860d82615c6230c21165612b82748aff16542bf4c0d8aa2183a477c02d005e044232fc0fd0c41197603584590ac218e232dc443031119662d782128caf022423c81a88c9f13ac1e884ec830b09740c241a184b60682326c3811865062e096818a8c93097464540e38236038a323c0170c91190619e8c3085cf2cc4173463b849e317a31ac019190918ce2658c548c33097464a460d849e31d2146c27905190d8e13c8c6a82d310740b4429587060d8a082c105185509ee13d82948c0b0f3c0994269849e09a20bec25502f90aae13e82aa8b8f048c477439987020e62148c27b05210a5e13d829683ab094c0ea417f84aa05fa0e8c25303a1073e12981ce84230944108418184aa0602164c24f18190996127826484c7093c1314261849e0982144c27905110a1613c828484ff09fc164429384f60a4a14cc27b05310b1613f82c4859709fc16542c784fe0b1a156c387055915e62e385788b8b171c2e245b78b8e16da2d6c5c70b59)) (q (ReplayFast.packedGroup 6 0x338608f8ce09b8300bc1984dbf9056024c4424dbd9b7227724f8c935127220d46db890a90eb036c117486b807a052a156c48701320d0c59e426f84de21dc19f886a84df0d141a189f081ab121443a409784de2822039c7f513c625a443287511376279412980ab093a36cc028c4850a4e01641c3811d096a190c31e856b0bd603f46ae861d0192032c156807300a2130c0498097008203542a54dbb843206a22b4cd350ad136e64b48db782420d1424e80ab0a620e6c3098db587ee16a431f8db4894713142514db5980603240dc84b4989f149c24284b48cbf1274055865e8bb714c40908345073516462c885db189d36ce1998c7499970cf4665458f824e33d2158c2b1007a0a8220bc58f082e0ea26d5c11f1b5536c6659839a9b5f03246d6c0f301c136ae1a28cf4995332a462e82c899eb14e467a82c89b53020c16e4da7893a12e26d2cc9d0735368e01982a09b43172c1444d9f85620fd26cec5190a2213ea69dc3af0756075c69d8009035505ae13e816a9b230cf46c84d539aae004a644cc891aa530360908c0c8cbb064c32e41a1878206826c0c3c91b01350e08d8d4299af048c66b4571847215c26acc0851ab11576092855c956b0dc455a45f9867217e2625c259189534d61a28d3499b3049466c49f987b627e26cdc1551b0d35ee2a18c62816f02dc6bd4d4d802e18126a4c23b1a9933c62678d488c6b046c678427984f218d2164c539059132661868c989b2f0f341b14d9585fa0a2a6c5c3d7051530462568c109b0f0f746504c0987da0fbc2924c03893a074a600cc0118120d64601429f80760a7a16ac009016a0b521fac3f5054135f601b81109af7050c0f44d7987ce04e26acc10d0216349623981a88d4f047c06446a58d4a1a9c1e24c978232048c08f8788955f0ce45574c8f83360722222c445078915760c980570aba31ca31dc5390c750abe02c8435055d31d60948545074131b6288851909e92ad60688ab4957b046c0724ab58236039a557c5311a6d2a9e30d85c518b117e629881210bf20c7a542c46f1a19299623784908a2705b4647438f87120e3c16085210a260ffc2304a3f83ae06924fcc01f051127d600f8d9693df07e44f6c0c918ea099243ac48713e921c6011864688c722fc1b889de86770cec4fc438b9a4a0ab219dc33b10e501360a8804c869f11bc1a6c07d03510b1654282c505be29b216cc2df050d0b1654282c5192e2a9c16c82e915690b664388389071a0d344e089c306762aba162ca85157a0b1416f89ee858b007c16c887505890b6655e838d07162a9c1418c6d036e2992162cabd071a0e2c1628aa7050631b4532834f05b206e451f42d986160b621a7c87107120e341c58aaf069e35ec4fc434f87120e341c5833d1af90b1655e83d7051617242f78463058a35641a789ec9ab30b0c6748310953b177414649ef860e0bbc54e8a3e93db0e241c589ed155e0ce44f74abb88de06a254ec2d9154d21d643a8ab490e32ad44388a3f036a299455d8aa707162a741ac886095770e341c58d7890eb0d6454e487181520b7c55d8a8507aa356240fc81f1b0e21c41bd88749b0f0dc41ba887a82fb016c0be4c6b98d6116a026c03100990b661c6838b05b1325e2368c9685b301fc16c4d79850631b2674c389071a0d4a413c3cd1ab1208629684c319d1207e40f88271041312e29d8c4a8b97172c20248039af2200a6c1c5b1042535de53085e49ad313341b34d5f89ba0e9269dc1d7029934be1f38d2e880f0f942034d0d83ae069a620c4ad1a750a1e00f8286943f14cc1328a1f096930ae08c8d0c955318fc2d94a7587b6007c0994a6d87b63562310cd770c41290e1ec81b114b128d60608046945b14cc25a8269143f17143224a0f8a6609a22adc58d02710f660cc855b07b60f646c3455b941e156c5168d691ab20bc41838a1f155128b66b48a35143e290c1778d58943f096412d8d64941f156c51681c70332361a2adc25904b630aa12bc5a90ab5051e12b8d8b028e283c1e78a1f1b2e2962530c58b0265287e0a3801f14b1051e0a38a0f079e298452981330b0e18b450f4a61828e283c1e78133141e0f3c6af4147802e007c0d68a1304ae051c5334a1f941e0f3c5438c41083229d2507ca0f04ae287c0a38a6d035a298250fca0f143e360c54083630ba6162c5454d83941e3652545c0170265295e1f28404945700c40254a27832606544914a0f941e095c12d825d0292054c6c58a27145606d452b4a27837a289a507c25b04ae09740a4815302aa2a2c6c181bf141d360e54581bf002e2a2c1ec825b04ae09740a481531b06299a545cd9904ae096c12e814902a6299c5458b53035a2962513c1ad1b16289a6ccc01f07b6365e6af813282d710742bf816a94c3362c5304d95879e0f6c5404d938b5215b26c8c0ad1a6e363e61780c8924f06540c989269b1b0094023414782a2051a6c1cd830265362e12c825b04ba06940d183b71b1300240a74d8784b2096c5458d6514b136160b981769b0716242e883629b03115c2024d7f99ee10122f1c5e30b5535f61a289f69af70cec4ff4d79867a0d143ff480390061e6419d880c8aa7154c0994d77870e016c07e4d758bea16226b9c3fd007a053a6b8c3e5052135be029841d055135b62d5856b019135ae236848e9ad3096412d8d67811211e40d54d6588de) (ReplayFast.packedGroup 6 0x19406b81810dde004a4bcc45d008924de3fb87a50fe61fe40fe8dd090e3321c3fb87a50fde1fcc3ee80ad0a6207f44f64497926a063c3f943c790e21fe2159c937031e2682156c90b03ee24e2022cc8706a6144428e82b3008a09141e381ed18c605840808449075e0ab40f3834d15ca02fc4fa42ad83da058472f81591b8625e472581930012028418c82ac878f0acc022824b0462097c64383531cc609ac10089f1078e125c0c988719c7e1fda24bcdbd012d0f1e3fc819313c9011628c8511056609cc07f836d04e208040f68c7d190e0d4c0bb8bb318a20f1c2248a6502ba0c447258ae513e2008402280a9118627d2022c193008a30043f843c785661444138820104e603fc0bb8bb318a214640f68c7d190e0d4c1e383af092e069c18980091c9627c44fa88c3032621c43d282430ff10ace09582c10566321c1a98bb51cae024c4fa4947900a27f40c989469bc3163c42a42cf983e0b3a69ccd3910c936ee0888de11b7539e611b897e9cef08dc4be4e75840a056a739cdd113c93786291852101023782738c8c7140a38f44ba4e6f868a1d2a736c53304c939ae4f388bf1952268a734c345067a27ea733cbb303ae0572732c46f034d31a60678c68976714640ba822b083d2cee1f28d8096732ce40da8bb293eb2c9c4fa8b3a95cb2b944fa8ad8968f00e47254ad5824e3992438cad510e22d1a732c11b0242206a731c1610a9e11225dac5230a4230a24e0cd3d10c5217e1a1833d13810cd642e885f066a219a5d9cbb308ae2ed220fc41f02e539866088c869cbf0f7422449cd990e27344cf4e579cae22b269cc855032220d21fac03d07e927d61ea89f4990f34e46434965815a02ac4b24c17816e068225dc32909751a7660b873b03fa1a7272ec353059f147419882cf0506327a72dc12d06a60774620828307bd34f64338e4710d1273643189df1176273429980ad13d90f7e1aa83530a3a0b3c69e83df193d3966299853713c5395e45e81911121113e29185190a4214446048449075a113a72ac23d1181394e08c823d1c66342e68580e0915708f411988aa9ca308f411f889c919b08f411f88cc9c97148c28c85210a22392a727c72f047a1b1a726c0850432068a01bc037054102c60cd80b09c970fec0a74e498ad2321a723ce27103939161a28e269c870c4c18c846d092134f669e83529a6b34d44ef4e41825e04c439988750e2532ce1a08379196538fe3e887a51c7b024c08a8527090a38b271dcd41041d0396261837501a2039270bc4850a62385a634c37b18d2350a71ccd91121d17f62fe85c29a2b0d0c0fe8d149143024c04c88a0859f0b3c198408783ee021a6dac0ab093a36d271bc51d016e30e405d83f50bc60cc271ac5eb0b8538ce08c823d04c938c6092839a9bfb02ac647819b1bfa1682717c3b7077a113a072c0e50aef15dc6464e2d815612746c7431f858617ec18f4dd18a56024c1bd8dd09c4b38940f54e2b8a323322167c2cf065d021e0908e03193a021a714c237018d021e1a28531010d383e1be8e0e9c4f149c08d8e1c9c4b041c1174e238a32144424584f49c4304b409881e49c3f327425b4e1d848638726e8c115072e184c30883f718ce37440644e1d86f6121470bce17072d11261f6840c808b005c0228d4c888b11242224e1b8b7e168c0e44de39622115c5874b399676115c59c4da7985e1a9a4f6c11f13d9345604c84871b1d07be0f78de293db024c11e89ec9a2704f40ae432985060a0419445e382620a0c23c83c4820b080468a813d0209021e2f180871a26369a1b0c4c701a60d82167c2cf06a912ee60f832e896f12ec28184b69c33018c0884393890a14c41c98e178c26184431f8623096a14146464def865e37bc1944e1593ce121c4e448878132221a156c933055a24e2709c94f12aa36dc48c4e1189860344707c4eb0aee0392670c0ad19c1383609a815a9b5707fc6d54e0b8b52074a158c2b11b460572704c48d18d9363e6c784b49c0f07b410084b5093a1e2a702c1fd1b6e1f426e5c0931b95224e04980991125380e1a28e018a620e6a6fec5a51bf937fe00480629bfb16bc0e7817b042132ce65983949bf7024c0fe83450a62038c6d84df9817607aa6e5c2431b95230e0498099118537de090839b0c22319c0498dad1b61328e651839898d331a41cb4567819e159a4b0c093019122ce4b088b3130237d60678dea9be730840334df181fe0daa654c37b048232a26f7c0b505b5038e07980e2992b02ac60142c98a7232541644ded8a62178a6f5c0ab0126159a190c49b0641178e09085e29bd314d41cd4de7815603222b3c1150ace03226f2c15d027a08140b04de3847a163a2f1c1d5068a178a05cc0b9029d376e1a289a28f771eec06445ab8b5602ac6ed4de1810a04426efcc2f0195137e26f861c85330fac14c4ddd819630bc25a4ddb8ad6032a6ecc0bb03d1156e2ad85829baf02946e4c009009513be0428dba81d70464120860c81d313bc07480ed01d513be24285290ae615d431f8653191a13bc2828dc89bab006c0994dd3859a336a6e8c0f301c9373e0cc81c89b9b0d2463a4dcb86f618d463480ea9b93115c2594dc78a5615c26e2c2a100ba061a09cc3eb0056164409c41f592d207d44324dc39b8607f40f9878a9b871f540f8879892f325e40fe81f3109125e64bc81f110f9))) (q (q (ReplayFast.packedGroup 6 0xe4420f8de08a431f343f441a1811e06841fa4275868a14c41cd82750c2a03e46f941a1834214840f68201056a065c28c8345024a14c46db85710326229470e86ef12f515c66db8345024a14c41c8888b1c3a1bbc709452183420e2e0cb879102420d1410081ed0a62146470186130c220fdc6338db70f4238743ea87d7046231f20d0c1971a720e2c0fe8121068a14c42bb87cf0a4206821c5cd390242065c1a285310fce1efc1c587a31c3a15c43f44521868a14c428c85110a4237da2bbc195031e166c44c45738e760654424438b83220e2c3d585c3012627b411e85751b5915c609083450a6214642888e030c26184430d83f718ce17141c5888f0f461f54290c23109f5068629887cf1c3a10f20cbc519032e1e642f281a10dde22020d0c511104a146429582430ae218d44298611048a319c1388273156a080407f8ceb10e5065e0cb81ef03410fd60b082cf9456056a0f7c5190ddd068645f81211b96279a0cbc7f70722073c09586f70df211041fa82cf032e210c28e80b70a32144402581a1000e257c27d85211871065e3fb82cf0ae60e440cb857703de268a167c5730242372c16743f58fee15cc0f6820507ea15de0e7808f0126110421f87f70df21bdc090839107021464288819712be13ec118824919ea0ac44bf83df1c52304405689ac8ae722c40c7889a87eb065c73542cf92aa063c4db41978f8e376a047c45d032e1444047885918c6040407f811304e2092c12282310b2a147416783110fc607f41fa894b1322231c50280cf0126121426280e11bfa15cc4ba85a31b9e079a1fac5190326225c4a7809301ca0db44a342cf832e1444047885918c6044c138824b048a08c4167857703fa0fd22bbc5310b3e208c428887f019e0dec26285771a85167e0c98819106615c442043f587fe0d141fa859e81ab02a446180d509262c4a2cfce7311790fd61a28531032637a46fb8613111a2272167c7e1032f023c42c85950fe6144442c808f0b2a09c41258c6302261f6c3d682450462147444a88a1032e02dc1fa804b000e391c3cd41978a2221640478271046209141258c63022616543ed87ad112a228412f8451032e167c3178175059e2d445e783d518791eb63cc880d0f5a372c40a47db8a22023c42c8c63020209c412582450b2a1f6a450c53103fa1e243cd8c690f191f6e1f6851d1cbe10343fb87db03fa0ad23edc7f3075e22542a787db06aa079c1a68657062d22561a287908a43148c29080631b75223e71981910f3d223631f8485096d068671081a090fb022416d487183fa21523f3c8710fce07f43c7487183f207ec3cc473b8e76257242cc45d0f891f4e236830909291f3e4578193111d10f64da8193125d0a66015829887eb0fb4205843d088238da167c35307da102c22083f502b2368c025800d00160b3a1fac441025a0fd45a38e5c889f1f3c22787d28e77064c484408f88ba023a377c24b18f907be0c786ef113607bc48b4739847e08f43d746f98e76063c37c46f78e72063c37b409784be07b41188245049609ac04b46898d12064433a4849831e2452227c1910f79023e22782b9011d204e411884910fe214432cc49d189e033c262819b0cb218f2251c88b111a227425188949023024c3f284851c7a38e23f2c9191bea248204bc553012e064c44d89171bea247a3eac115012636ba14dc19b1a91023e1f6840d1cbe023c19981ed05360acc10087d50fc21f941888e710326200644b89131c7a253a3f2cd3d13e2064c6dc47e3929a064c50147e193c6064c49c429b866607b414d82010faa1f6e1e382b48fab14642888c5a85370a6c0e7833303da14642888d3906aa32ec3df87d50f46389c3f447d58f9a064465487aa8f9b1f340c888128f93063c42a408f88ba023c63a87c5856615ea3dfc7bf0f921e7c29b859b812627b40798e528af71f742bd87f48acf1f543d687db0156024c11b856686af166c3f087c485370d5c14d459b8fc6064c0c789aa86af166c0ca83568fc724a40ca894485370a6c40547e18fc2064440047c7831e24e2377c94d031e26c22f2c859031e20fa159ca270565166e4d7818f129515ee0c887c0839f073c2bd89b3031e25422bdcc131259073e0e788108aa721f441f81930f31011e2a9804687171f9471987aa86af064c495408f811e117415a4311907621dc0c98794856b1e44432819310690a6e3e381910fc5073e60987e6830315a469a83431385023e22e808f039e08040c0851d01fe0404135832d02ee31445d941cf811e04ac0c0c51d06520fb42918521089e10341d98c1f09760cb414d82b51a7d023e0ab800680cb0d1419e8942808b01fc18840438cae0d3c1894007808a11044bc8c8706a6148c2908433039e08c40b0815d15ca07b409a841f04960914100826b126e2d1c4b289f11c9622cc08e80410086019412a8009006a0e1c050811113ea033406e857b07160d5c2cd827d0302107402982a90bca023c003441f990e21c44e6811d19ea268c45685311bed073e4bc81610a2201144bc851909f60d4c64381ed083e33e410080ff12ca0f1c4f88057086605dc0ae8163176604d4725819918a206040048599014216a44fa8313039e228220fc1ed0a2225e428c84fb06a6321c4388205139a04747358e030c1e165c06bc43302ee0574572812f02c6107c73381350286) (ReplayFast.packedGroup 6 0x39d204fc87f18ea20a2032c2f906f6027c032840490ff241c47585a58a861182076c1f3033603b2159c5a50b5e0aca43ec37b023627ca439c7b918ba128a225c25d08961492435cc8109d5217e1ee840c90b3036c26c822a90a7036400944d1899a0daa252c4d109aa0f1220ec3ef094a0f12155c3870706014c20e82aa8c0f0a94303884890a30bec1808aaa90930e0c1c084e306fd0a961c3838308320a9241bc387070a35c22a6c54d00eb0e0c1c28075058d181e2ea8606852f151c14b482582020caa40ac0250525204e29f827085531064154481186f6090466c42c9824e0b22400c03d1001203660a814e9017071c0db8afe90030ff415042d185060b4465547ff876a0eb420747fd88e606923fdce15091212144e3447188ea11c429247e9894a149423a83308fcf32441f88037007a10c23f2c3f302991f8e23584690a491f7e0a98ca08fb7016c619406d824601b23ebc49b067a12e2036cd4f00d9128e0ca84a2864302b419e83208f7314d471847b183fe31620cbc7b111b21ee40c788ec812f025c0cb47cd981210323d9cd5b0f991ec63d9819503221ec23d9c8d503261eca3e7c12304cd1f364d2823313191f1e6a7806a892b0edc24a473b87e610322dbc3b7081916b639d85b70b591f0e1db80368f7f0c0c5be41a186e6120c60340ef97022e341788af481db03bc07681a081e716fc2dd85a90b5e03cc0e947ad8a321434230438f8812102c63242c5871e0b123d5c0151b2901ce08e80728f4707dc64a47a18876337216ac4a505a91e6e2568dd88f2f0ff4435478d806637023c5c9dd13ae0dc445e47798a620e5a39dc5ad05f60bf457c421f843e021406e46f985ce2cc417e82e316691bde083836a8c130a2c1bf85cd8c1217322bfc52f1b2105a620e857f02d11bce47388fd03fe20aa32cc41908362d3a31cc11b012a32ca21eccc10c7210f2314c3cf07aa0f6c5fd45e583d2236a2dbcb95060e2bca2d6cb8716fe0bfc577459f90aa0d044cc457b91fa23e419c88f48ae723f447c8345105502fe59380bf178915c617182fb15c515a623c887c8acf006c560456383ee38b219ac33510be271c19b89d08aa72ccc1778b288a0f03441b88abc830315a40c08862894714dc13444599b322dfa197c32f190d113e24e81d0887b14dc22c441f868a267a1fac1270a720e6c62e8cbc87bf0d541688352878f022418a438b82da09240bb400d866600321a6c5310672369455741a18342300a188c251093a07cc0cd850b0b5a16dc159cc0301e703cc109427584ea065421e42b180960572028c1fd067a126c0568050827707f4722402b805604ea137c0ad1bbe34da0f7c093015607dc0cd80cf1c52325428381a19b06169a06bc101074103560c98934811f15cc22740658ac618a2003c065057e035c0038862801b12ec643400780ca035c15f88bb0a320354032808f0dde0afc220843f01ae147408a80070096368c006800b006200bc1ef815b097607b41008c8713be278429384851c7a024c6c88970800f0354032808f057e110421f851d02c2001c10082b102ba04b460d8b470341039612180e483bb090c4ca40d580ca035c15f899f01ae035403282bf031e24d20d0c3df097503a67048e23193d035603280d7057e1fca032c06503de1f1204bc92703ba269a039c11f022a1e8a032c0d7012e068415980650622165463c81ed040208c41228c75066601cc0c9881280e7206442088330cb220c2032c2b301ae025c0d081fd00ca31d42ca820118f2091406a8433057201ca06ac33318f208c408e84330a5e064c06a889d0946222c2428349112638b206ac52f06661f9404988111c7a03a41a4837d1219019608e80d7012e147406a833300ca064c3bb8779118e28141378e690126090c60f80e51a6227f2032c34306661bcc03286f5112e253c49f8c1f0126090c69880e5128d035606b809703fa0474047834d118e281404982430a4e121471e8d9101ca25d44fd89fd040238ac06a434d8a2214740c986f310021bd444b820112be024c1388c1703ce09141a68de285670acc0d04275887a063c4a941dd831e25020d0c0d7012e15ec0d0859518f208041228c75066607743cb87890f161e6c3c6852f090a066c6a48aa91c0d07762ca81ed078d0686188880b0f52203c29781150126090c07281fd090a36444a380e90ffe0df471587fa832f065c3ef40e9848603a20cbc7fd03221f0a04bc1cf0aa6065c3f1859518f208046d98096832f20342ca8c7903da08041228db30acd035e04783f501ae144428c81dd0342065c1c8808f083e035c10081ed071604940d08441032e14c41c8808f0a3a0e6c30a8c2104ea00fc0ae812d1c96306c5a3803d07be0cbc00389c08717023c1fa838b01ad077612584fa81af065c06b83450722023c0ee81a081af023c0d084410ae2035c09281970a620e6c30a8c210b3e00fc0b0459f824a019c13a805900ae24940ff883681af06840cb8391011e035c20fc34503bb0ccc220843f0a3a321c34f82b10975035e1c8808f032e0684220857103da0494298839b0c2a308413a803f02ba08140ee860f0b2e10fc28e82b11cb60cbc06b8231083d09d6092806704ea016402b88368b372c1c0da8b9a8aef049c1cd45718ae2023c1fa4571832e225456a81970a620e6c30d85c503da1f7471987a4883f)) (q (ReplayFast.packedGroup 6 0x28c141826513de16fc046863f01ef0fac25a40cd81921cbc08f8533049e02b40fe849b070a0c6c1df80a305060d4c29e80cd08f60c5c04689ef0d4e03dc11882330aca0fdc27c85bf097a133c134861d08aa1c82066c72f0a6607f408f80a31a6e19142e28e4f04c9032600880a1077e14fc21980c9012619b425985f904be05a404986b900ae095405681fd070a028c141831711d611ec3698aaf0c86185c07e835b0ef103262198011014202b40fe838501460a0c064856b0c860a6c0668aaf07d711ec18b40cd8866028c28386f50d0e18843dd80cd01a20faa283c53f09671b5c09484b28867045408e866c872f028c14181ed0d3a10cc35985950efa1b74295812104860dec04983970c22319c28385b30d7910ce0f680a3090a07f42ca86ad0d22090c43e84c5098610ca1dfc3c1076212442bc43b987820ec41df83b905020a0c24d849d0d4a310434a40eb83fe03aa310c05900ae1be2219c283086516ce11d8ca689030d4c354433788761882194c6a901470044141833301460ca424086c086531b1c051c33305020a0c051832b02020ca428783a100221ab43be834309021b9a170ce0b0b65068629f84b281470ccc00882830902068436783bf07720ec41e086a500220a0c3b380a3012a303c59482e11649068619981a1066d1bfe6cc8b628d8f0d0436346f5849e09540b486f48df714dc0c8845a8df31d8c46d86f4866f1a8419b87428dcf1dac3b446e180b219fa363c33f0d651b063b586a28d7b1c9466d8774821b043429242cb870a0e0c16546b7838a070c59e40ed802e0f5407646a9850636645f58be50d6e23ac35487488d6f1d5c6cc83c107621d74248848517ed1aa61ac8bf28d330a5c2e444d187a60d8a1f5c4d10ee500ae1f5802a8cbf0a0c5988bf70cab2cf41788c0489a30a0c268460386661be22bcc01101420a0c18b455b8d821b8403286bc88eb15e42ad44338d52336c34c439985061c5c66d87488537092c63c416982d219e213bc11d0cbd06ae12584fc82d305a439741a180220a0c24041698d8e1b9c68d83c100220ec408281ab18f2165415f8c75046205d412580a103da1244199886f0536033c0b486b71bd61c420b4c0cf05060c5c08b88db02f209dc0d08deb0dfe1c2c0b4870083430a0c18b86a90d66068442e429b8df61a643928e3d0e5106ae08281171a36236c14d81ab0e321bec02c84330e5223ac1cc83710e3510ce1c086350c22186c63384750462241c34c871b01a210ca23acd43156a23b21ccc6991bf61c920d5cd1b00220f0408281ab022e371c11b847506e22ad42b78c670b5e184469383990a621c3223ac38108ea1954388447591d60acc38186a903da36dc3ba429b820a045c68d871d0e0e11d43c086030a0a15bc2d7829a88eb004414188eb049602843b986ad012608dc23a486f850621bc1b381090a323072483c28310de0d9c07f850d04e523b638d80cd10dd19560cd86e100221adc05080ab012607c47148ae88c07346c08286030d821af403286dc8c070dec38e870700ca1df214accc70c060a52244c09d0912383a240c0a1062505a611d80cf098a0944294843500b20e1c1be85050caa21ac2b784270b5e179c30e8481042a331c15783e902d123ae1418d6891b711341408061056d23666a28ce502f91dae1a2876a91ab0a0414180ab015a234a27fc06109fd234e3808c410ecd11d658b8b1d06b22c6216bc47505ad23466ed8854918f34cc07548b388e20b6a457c8e7031e235a452c8851b8e2382450c11b06e2328a446c88d04e5225659e81b71601224e0df81bb17c5208e461809d104511b623682da911f12b410345cb965e0bdc5944285850a0f9c2e545a1877a1682446c10303192206221800690ff195c61c487782360dc41cc4829988627e2405c1251c011ee629d8cac8c9712b46fc460d96c206d457c45a182de1922062c0c51b19164e1db83af081905260a68149006a30722bcc1b7038a071c57e455b8ab606d40e18ba88ab72c840d88b048a47046425185c30abe06540918d0880d332fc03445158156364c3d14505819e08ec07344e998fe1242259c24b04e50b4e1c68cfc81e30edc1d7840e81b3033c107406f81b20b4c1b4406980d203c4037443384a602ac2bc44078a5a03441ba8c2a880b016466a43e38a0a084a1ecc24518f109c62a182708623133c63e42b38496204a12ec8011821019611c806484b714d463587b883a3047c688416790162ec40da8b2e81f709742a084430a4903de29980ad1b4e1f5a079ca53028e074407d8a1300460f6452c8a8701ee293c20d80f307aa005c09985830b2616340b3819b026d07461ec8a5914a603dc0798a8704b2148c28a825b04ba2a042308457123a066c48a40fb94a603dc079825904ba07440ab80fb11a507461ec8a59035a299a07dc0f707b2296452980f304b609740cd88d081ef05d45218a6e81e7051c0bd8a4e81db10ac530862e815f0f3c6a68cf7080d027e2ad813280cb07cc0cd849d098a149c24282b30b4218f43258c8f096613a41e480650b66084c07b831108a60f8c00d8d7f0265019624284c50a4e066c0f982b30c9613a4275849d0c7a12cc1e483ff0b42323c6278333003603cc076860d039616a40e887a318060f9c07d80af062210cc2298065013e101442b85a510ed101609a83ff18ea) (q (ReplayFast.packedGroup 6 0x157c035405b80b61b1204dc3b3025a0eec206815c80b7009c02d809b0cf619cc1c380c90d1a14a4141843701c218f4073867100ca1a2a073c131025a192c34086690d160cf424d81fd189d0386098812d0b5e35746a4819b0ce2192c340849b0d150326067845103a608c412583e3019219d429b82670782342a04dc1d30136092c01380910e55026e013805b01361cfc1418193001e038417380a102ca1ad2070c28303260384073816b0cca06720b5c3c3001e0ecc2ca8201014212440b2869300ca1ac20b2c13101262be40db8ae881cf0f0c00783b301421a5c24887230126121457c40e18506064c1e18131001e0ecc24886eb090a036e050860c8137016c12681d280b7016c114875880b7009c29480db04160a0c21b845103a608c412a824507c6032404d867b0d0619d41c3805b01a2130c1ba882104ce0a5421385c30b7616e42f585970c3a30c43d0817d07d2038204dc0db01360dd43a3409b8506015c06d820b03a608c404887310e660e5c1c380d1052a026c15780e71a561a6a073c529050610dc0e9823104aa15bc2ba85970c0218743298c7718620fa432780e188ca05aa04dc0d103a608c42f48c6701cd0246141805703a608c466a402787f6009c048874b03a60494070865501360a04122872706f6074c11887230d2e07f413b409b83a608c438980db04521ccc39e80d10a56026a070c1d304620a0c35f84c101b6091436f86c30752063c65c409b937a071c4504091804e0fec33586850ce600a606d868306e203440e98231048a08a433a868d0a720b244de81c11141009e1fd81d304620a0c12a8373004e19ac33d86850236033c282838700b619d41fa8cbd1972170c1bd837106f217ac07e868d0d0619f43d0831d099a3324340402786e6074c118828304aa015c21d8381024a009c140806b0aae156461085970bce319c30a83b1019e18d455a855101c21d94333809b012233ec3d0817d005205942a543b184be1942013c43b024a0e04141805706e6082c0e9823104aa19541d886c30cc61cc40358d0511b2155c2ac81650b2e179c63387db19f6038455a8027013602442a546558506074c118853919ad10ee1fd874a86e70fec1418255026204b433b818f0ca20dcc3b086650e6a10ec140877b0d561dfc03280510e0a192c3b6465185060954098812d0d921984361843b05021b7c36d868f00ca014435d864b0d990dce141867700ae0954098812d019e19441408dc70f0e1ad429881ef181a0dca328c6770506063c39545058502371c346419d819e045c1c3828300ae074c118825500d634142ab85590b2e16bc2f38c6702fa1f6c6a48cfb0a0a03840b28027033a0dd404d854b8a9617846b743fb857e1d3a01dc03b1af90b161fd83f30589032e07c80ca866f131419b464d86de23da324c3c50c661032321c3490742040469845918b2200aa00ac01514690046008896e8b4300442d044a58022129220ec011083918860088852871f00441c746038022337a074c01101d1067e008819e888b004422245f98022354a2d9c011191115e60088c9e8aef0044324456b802231922b2c01112bd156e0088c1e8027004400943c580220f12075c5bf0b7616a42d780ea8a0f138c1d244c7987e0e945f484e317cd130611486be821b042c08644bf886e1bea203c241080d12d609388728947048c25140fb871203ea259c01102f20a0c65544898236328a0f7c23703dd120e1ba8e10890307cc6da445583e638f2219c2431ba110a60fe8db687d70f4c21443e385060f8c0c781930e6d0f8e34482828563002c09682b08783024c33443b98a7a31821d8c713019e1b0a1d4c3b106f60ea21d8c6d106de1b521d4c3750ee10e661ba8d2a872f12f426184c51c810dce3b7864b0e1d0cde06784888653192c1a842e787860ecc24842838dda04be6ab812d025e196c00583b3025a1124025815d0dc908a6098812f049208a2140c24b03a704bc0bb40eb87c6074a06dc0db01d509de1a28e16845f278445d837513a905a659882e70c061952075c131025e136411740c98232045c33a40a38a720faa008c3290022028c678871680231d7400880eb06e6028c1cc401181d61d5c24180eb07820ec4064848f00220a0c0528c0681ef130425f83a881d703243a140d383da1652051c757019203ac36583c10762034c247820b014600441408283014e197c2ad8c4106a103ae069875d019203ac1be874281d7032413b86a304ee03dc3ab8527098a033c12880c9022a235407586f102d21d7c19b80570cfd0cde051864d05721da20b4c387066d03ae06488d5022a1d5c46d81690ebe03ac1c385c30dc203f213bc23b0eae120c29384c509d6194c2ba86510c7e033c0518d2b072e0ee425a40d391d6034c06480a306a21aa2069c32904a21d242638433057e034c1c1875705020a0c62086a10ea619e437e852f086a016413b44338e820ae4194435b83fe047c25140f78eae0324140828301ed0ca60648355065103de24d849d11a503263ab80c90e9a0d6c35085db0c2618fc1408283188214c405186fd015607dc1df808d093a03da1f5caa70aed0efe0908db086b703240518480819303241df853d0e8a0a041418349104a0e82066c88108c1032635080a30d520efc064872f093602b41ad82330462033438b853b19fd0d6e08f853303fa) (ReplayFast.packedGroup 6 0x14520cfc131033d1a3e1848d6a8d1b2bac0e38b6c8b97070c0e28b1285f70bd417d44a18d1a12842e5468d97e62fdc1828b268bc7359c0b885e28c4f2bbc0da8b5a89a7002c31342fb85f6134a345cb87038e2bba344c8dd11fa23fc44284551055039608a80e48acb079c71085648d0f215404988ac8ab30bb42ac8bf087bf0d4c1ef8c408c0738843014679979a2b4401286788d0b07f44d4468383f607e4436468183f2219a33fc009192119e65e7867915a119f63aa8e6f0d3d192643c884f0c9221ea33dca6d17890cbe199832e8cf30f543234677810a044233ac66311f20b244734241910a23fc12088e68ce319c445f42d583460b540d2421593c222ec4cf88c7117608544c345058a0a2782339c55b0659189e2bc86268ce3229c4608065113d19be4f388bf1b8e262a2a9cc070aa632941cc466d872239221b9c08306e519ae1c781cc883b36645e242d385a607320e9c1d307fe0e3c20e84b68cd314ec27d421b84360692333c3a90295199610d831c89ef0a546b0441d88f613da179c30705e62f62131c53304c50b1628b841c828f051c16243b3853e1e5c6a3829c81930324325422f845e0ecc460837113b5198e47f88f906f622121b4c62106d119861bd88b48867221441588ff086623e232fcb87036e2d6a32ec2590221187630e8cda87eb239c1fa88f88cab239c05188f88ca7200414e829f1a8d097612e864a8ca3321c2ae88010c9513de29d84f68c9f2bb40e38b788c930194423441f90ae107c4d841d5815635b40ea4637821e10b40c644d789ae1fca319cd2d08610ab62568c8683e70ab40f9883e8c4f108c1e2461d98a2136225cc52f09711836298852714090b9e1ee84f105cd12461ee82950921134e2508b40862b0a541588314845309640e6822909a51076211841c8bd3145c2f445ed87be022a0f9c1f3106117a6211849e89b3136443a45e78a761182072c09301c917064d28485134514164c3850512cd16e6426884500ca219a2dbc87f1869167616282828b2336240d3457d8a2e086c0f3456f806a05322b0c8e70b1e23e22aec3331cc1156618183988aa70e641838c0689a7134c1e2454b93c212a62a589e685a70b4c25483c48a9721a4214896c8a4b2ebc0da8b2c8a0b01944ef44e190d22134032884489af1e943fc879102761fda260c4c106060c145e544c1978e0c1c5ea44bf86022c32253c307060a2fca250c2fd05fe0be45fc449f8956129c1e240e79006039a247c35506a60c9418b44799186208c42e4473871e13ea238cbcf16220be45e9446b977e071c583446987ca0f346d0446583ae35ca225c871134510f603e801288770344261886a884b2aec0d280b30849109e2528366884b07a41f7840c8553055c02740038baa162c154800302650fee623850687d3156c19543e3837e2be21e4c277034d0d961b2810c86db12941b643c395e606d45ae43c18386071457c43bb912a071c0da8bb687670dec1b788b88763176c62e87b0875300e401a81108113022423c8d0c87330e641d48b3506022c921d4c2e905d62cba1ccc5531681036e24780db08d211ac22e845f0399036e2db848e8077036c01d439781b619221c6c0db0ff90e2606d8e1886e7036c459435f81b6112a1aec0db0fd10c7606d8d2485cf036c3e642b181b611c214ac0db0fc50a0e06d880c8503036c604427d81b6312a13bc0db08e5020e06d808284cf036c477418581b6061212bc0db0c6508a606d84d68417036c61341cd81b61492088c0db0221070606d84711b51067606d8c2883230904164417d8b0a152452b416b85c629b20b2cd390132025a073c7950f260ce43cc40db87120e346438ce901b503863d787a706de1ea206dcd9914f900a608f802881931e5c608409b823a075412b806a804f0f74532400b804e0aec0054091838e2bea014c0ad13dd003e0688398801719dc0058029001d016e19e8ce08017002c0e9828307c6064c38486e90f06080412586af0b2a1e1436c813b0eed002e0e982830122002c0c98783049609143c280650e3d002e00581f303e21ac2005c1cb0052002c02d82070096026a048c1cb00520f8c421820500b5003e098800f01b606dc0e380a115d1016e098805396da06dc5ab4029804e0aec01480530dd219bc04886e280a70a04173402987660eec20682b0804f074c1188283004e016c070805700a633540144053824a015c0c980e68053009c01480e102ca016c64582af00a60a0c2ae8283024a064c1ae835f1a8a032461086151bd10326092828300ae064c29a8381086e09546a28d050aae0c742cb861d02fe07342c8405381c2009c01481651916016c14181930a6a10dc064859d0c6e31dc694845b0792014a0b2c16503a50326064828282cb1d9412587308193049402b81930191038601481d30d1a0384125867481c300a433d805b0506009c21b81d30462064465c8cbd024e10f42e185bb0b8217ac2cb863119f605f425f83c90cd60dc4029cd6f0baa189a014c05b00a619ac0148dc70ce5014e02d8027024a14d4141865d00a60a0c1bd855c80a70a0c0c9843700ae14d436480e1198a0a0c0c98057024a014c073c5ed0ac201aa029c2830326015c21b80e10b3a05fc63b8425084e14d41c0825519160abc13e80531a8a15742ab836f09c218742be84a1093e1642070c1250193))))) (q (q (q (ReplayFast.packedGroup 6 0x58238fc3f110bd1c762088ca10055005601280148e370554027417d879e05f46a6464f8cae192a16ac65718820b521e0c3c10c9d01a60ca806909451a162658ce28d07217434186848dfb176c1a28e1e87cf0f9c37e471999421c5e027802a8b9b173414541e983d23102389c54319590b3e0fb833a821b0b3c0274085821a0212388c2bf06a508361068c768e1f047c19e849b03fe28b2386ca6d178d1c2e17482868c870b3432183a10a2e37c2384c1cd03b60e32023c017008d1c1e41a87c90f211a6e129824f12b50ece3cb83b28777321c1dd43ab87560ebc2c84407917e268c4ec840713cd088613b82210399137e26f823d0d350b961728ad68e0b327425c4037892a00da381cd6901b91c061ed8c6e825b04b401e8012892b0eac24a422384460cc226fce771159118e23188f8867725dc451837512e50ce619c833a88c723dc1b8888486730ce426f433b88c60cea26fc8b706e2272a1e1cb3907850b7622984de838307046ff82dc8d8f314c0ed8858836306c457444ab827a212a1e4c69515d9096612c83c886bf12ac1af46c5992e206a35bc147029d1996293826e8bf3060c03140fb837603ea085c10b0cc90bee19982fa8b4314342fc452b872214aa28ec12f0b4110f6098843c884b11bc21242c58a3a0b12173c4f305cd10ee1ba843a81b70f7406d466581fe0672137c33d04dd17e628c86648b9706fc5dc44af895e2324467836f11890e6e0f18c4d17410486090839a895f1b141bd83711401048609086c688d712bc0c242d3827a1e6a0f1c1e30b9611aa111c50f05a50796455822283c706f40dd81bf1641035e0f281e30a1e035a192c6b7064a2c6a2cec21b1c9a1672194c13f0bf10c9e1948204864b071c5f1429d864e0c9414e46fd962a071c5ef46fb94da2e0a37cc49d0156377212cc25903450dae310836a8deb2cac0da8bac8de3057410445218d9235ca1d9c64b076509d613a85208d933154364880107563712376cadf036e2b2a375c349131d1ba66cc868a808b011418c46e795ce0bbc57041679b32059a372c8ff114a23e211ac54b0ce2141411a813b0cdd1b8e70287f68dc315cc219451f8966061a0eec51f046e0772362c6c5140d1b7e536865e8dbb366432f46db992e39b236ccd9916dd1b5636a80ee8daf26644e281950fd91b5617687be8da706544b446d194da2dfa367c7b511ce065447d46cd94da2e02365cd9916f51b2662a880108ee1f0c0c346bb8ff62e52357cd991701088e73c88b0821b07640ed8223021a0442306c8cd134114ae306852b0a6a282234dc233114d1a263408d990d110f9e0e181c5165d027e1f3809e8d132e8c0db8bde8447044411186ae85af133416b45fd8bfa0c82340c1b1038a19d66cc8bb08a3f232c11c88a8894b12940e281b1176d12965f181b717490b4e28b851d0a3e0b4a042c085034d0dae252836a8483090433a4655861e358226dc69b1909130629d843088e701f418e444b8b2a0a32218c00b08e500ae15f802a87d70e3c62442d18012018c2a942218442136a146c44b03f61a020afc3eb051900ae0ac868d005503ee0e28bca805700ac0af86890d9203ec118856081f700ac0af86c901f61eb4334835505be11441208bbd05a22b32015c02b04621b2434481590ac100ae0ac802a85a30b4435d8bc285a30f4c00c8ce680571a24015835306aa1b24005855b0caa19e41688d0304821582168c00b109610c43f382d1066112fe2608b09097e2c4a364c27104961a240ac84328057056401546c7824a046c3c443eb98760faa362c37513fd1a26199815901f508d640e854b1b8e213207dc6c5005635443d682350b2a03ec379867916cd08d6362802b0d1232b42a1853b0de61584118822d04691a263468b670d1219e2362c2bf0ae51b0e245848d07891b065368b6280570afc01546bf866a153a35ecb9d036e2f2a344c2b3086519e645787b480571a3401543e183fa2412015c02b194215cc2a7402b8ae6153c5688bcf168a103c00b802307aa04cc1f083f10b06027c5e6858d0056072c5b3867905661a2233cc679031e239a1fdc3d507f604ca35dc41901d91ae600486b88d63040c1d044db8842136a333c1470ccd07a640081e886cb29b45dc429f91261ac214ec365022107a63cd829d053e0fe40f4414987e6052235cc0dd07511ad61ba88048d6707f447e468d8d1a23f20f8c82b03e22372358cbd117751abe2a981a8883f234420f46ad8a3a34b2352c6a5134a090c45646ab836a2e8a354ccdb04990bee17d84a0846b23fc473823511c11a9611f8e548d4726944cf836f13391a865ff81b7175d1a7e5fc81b717551a7626686ee8d3713c414045e98a3a17a234bc3ab195d19de0d48e2f063915665368aee8aa7020433b43998aa60e6418285588d1b07f4415437395de0ba4578436586ca0dca32ece6508de021604280810cba06921f1c3e30d191a560e181b516b1120e03984828d2729b45b7469190ba024c45a467d95d606d45ab43e3837a0f8a1e3c07d078d120e049848286ef0de41bb88c08b6700cc6cf405b8a66016a253c4a7038606c458144a7974e06d458f405b83fe016a19bc239066d0bfe17f84a68023355c00845a1875a16822bbc12f0b6511de0978576843711dc10d460d8a5e183226ac4d51991051e09a8146801b19f4006451584a6) (ReplayFast.packedGroup 6 0xa9615280a514360aac0de81ad141628341878d0e854b0a4c15383cd057a007c6bb80a515320a9455842bd80020aac67981bd14620c3c6eb42a780022a546798a208527000450a8cf314e50a46178854d04f105ae53d80a5814a05ac17e8a6c82d70004539816b19e628520b5c16b15060fc415583dd0e3e114422f845d1512002c14a83c5082a03b20b5cd4d014a03041c283810b1217fc1a382f914fd02960528a2f014a0aac5228c4d14f2296c1828290814b02940b58a45055505ae0b58a0b146629042ee84d082d700046798a30814b02940b58a3680e30aac1c1838504f217242c685ef058e01dc0388a291cca072c0eb83d2814b0a4c00582ab014a0f74000838307020a1c2e485ef054e2a3c1f88807081a32441b582bd13a90a9e1c18385058e01c405040a5854e0e0c1c28aa505c60a1c2e485ef058e01dc0388a6306020292153c82f05560e0c1c282ef14320b8c14385c90bde0b1c03b8071054e2832177c29305150a9e052834f05ee3992145c3cd00320a2c2e982998b163532149c2e305ea2a8a144c303155500060008289142a19e42ec85e105230bbc544428980020aac5448a77054a177c2eb8299106e291c6cd8a82800320a400040058612358a000c38707060e1433c829305220014000802107460a242e485d5054e012c50b43d7857e0d521e9cd2f14490c1e0528a2e80eb0bc403a43058be201da176c4970a1e0bb217bc2f705550c06155834f16a60bde1c38383070a0e04186830f19b630d44fb82b913d10bb628682cc85d70bb403a42cb87ba117c140840e80ef119c03b82ca803b0e0c1c08303003a0f4c30442ab8cee0aac16f82eb14fe0c140548a2e85df0a9453b42eb85560b7c33b80a9060d0aae17782eb00320aac34c8ab6855719dc1eb828b0b9e182c2e485d507060e042e6837f153e13941558a7102ea2942177c67715120bdc53f42eb8cee0bbc5448a7f05d60bde3038a7685d70bbc53f867705ee0c141758a7b145e308c53c42ef8cee1a5418082ef060e21446118aa28d2b1a5455b801f0d331a6454d46958cee1ae400e85cd144619dc00e85cd0d2a2ae438d8a4d19e62a5c35382988d2b19dc00e85cd0d2a33cc54b46b98cee007c2e68a41105e288a2e6c3d70b991a9e6218c368b9b17344244699953a0a9214cc387070a0a6234acd8b188620da183c301060e28ea346c2a5184a146a33cc387070a205233bcd99151917762ee82a48cd7366456742af894638d4157466782461f1a331c117087500ee01d8c908c470d54579459d8ff602ba217c3d5085e04ca048c091015e06d433a4091836e02422bfc3510741086e0eb821a8aa7240448188e9080a1eda248c0930b7903ce0798490831703cc0c5452b81e6167227bc0f30e1108860798220838303cc0e0429d81e60a72239c0f308e513b607984f6883f03cc20f44eb81e6199a258c0f30d710ea6079855285cf03cc173431581e60c521cbc0f30751036e07980da807703cc01d438d81e60e5a1c4c0f307190d760798388863b03cc1ae42dd81e60c72158c0f305610a560798294850703cc141428181e60a02041c0f30105099e0798266833b03cc0ce420b81e6082a0e6c0f3039904460798110859b34c416686f684af03cc0058c4904ae1b0a11dc7b50afe23f447d88ff11f214ac1c088850cc618d430786110c4619ac4708251098a08ec27684eb09620b72335cd1b18f6235a2bfc8e711fa23e436783b11055130e18184c28ad7121c057451d8d1a1472168c0f305a219da28ec88511fa1ed447d88f5105636fc08b857e897308dc2de408581e62aec6ff8084879f12741e78c2f09710f3e08a8de6813f0f3c04f449f82da05da194c1ff1cd904be09e851d025e110c30c856b0816127a008c329002106461bd81908c8f0e7c18c464384020aca30ccd510ad703cc29d866b08c10efe07984090016009c237856b0a7615e41df87088b7b366458a43a7874e03b2261c301015d0dd61ba84c30b7a188c646422782da089c08486188657217404e881683a307443534073865601cc36245f9962a2c7458c82e914d9168644085a48ae3092c104449188be117424842f385e62f8217fc4a105fe0bec1818c0a850b0f34142417f886e05fa299cac316c62d945b586991b2d146e1e98c3e89b7097c0c743118a7a3112123c2470621125e1a48642806b00d42fc44838a361682218c243090510961ee8424883f13cc26d41d583ee07521fcc5710dcd074e1188694831f063c0e943bf849210c20e9c7c503a60afc4cf41d3990614c43ee812507221f1433c88810e0e0a3420f83f90bb6269430986110a7618fc6338461115a1a1c0e983bf046236b21fcc18f19060fe44cf8707027622b21fcc2bf0f89063e3e283f91906063c24b87a4831f063c4488497847a36ac38343f9857e125a196c52f0a52279a195c115022e04643c742418de6090214bc32d06560fe4150417d82fa14c4299899e82fb277c29c89a2815f36645974047804a005c02381330c8e02bc0be811d0b0614bc6c882968e4306b433a40cd8a82033235acdc902b90b3e25782cf103d062e62f818b0e42053a342c37b0d6918864c981f712b1042e084810a888f111c34240f39b3203ca13bc27706060bf45c7427795e60bd457a408584ee021216dc62105b51c8e04988868c33341c30c47218812)) (q (ReplayFast.packedGroup 6 0x321c162838d1c8503b615f818081c3000c5798b9316fe0f6c00184511baa29b42c382df0b5a18b46af8492818b29b40de8b2680f729b40d6402780922992009c0030025007615984e8802b130c53640039b32000c00a801d004e149200ec003002a2cb40e38bfe802b000c00a8add002e0afc1aa8353185a0b7c185831b0e022fbc09985830bde09fc6268bae8007005422882bf003a1c0403d835506a60b7c185831b018a2fe40018be8818b11440628adb17da2a2c2c485f504fe31345d540c587f6005c62686ec80f70074380801508a2131c317858b0189007603d80e102ea03cc4408409001614ec1c784230039038600a840b0812002c22884c10d1e124c18783d5018a161c31683a5085610541e2846f01c203b45d581b317b503b627386aa81c317e42738b28818b04cc6ea8017158101ee00a8ac7002e0f545c0840900161144076813308be117420a8587003a01ea013c0270092130203dc62d0a0e2e1a033c0170acd00be1e885070c5e162c6ea402d81c21a144048371101d0056388804b005e002c0cb83eb08ba37240088cf308be05540ab840b08120c741e28dc90f3609640258807005a00bc01f833300160afc1aa848f062e135411482c301ba0444089809103e6370c02b80670aae30843008615002a01ec167880b095d01ee1ca862103fa0d844ff4015903e0e5432440139002004c20587df02aa01ec085801702860f5409985890aaa00540628d99037a2c8a00ac01707aa04cc2c485551b322c2400a8bc08287050c2388a6d1791050e0a181bd1659050e53681bd05ea2cfa085c10b15a62b3c55f82f914d9042e6cc81bd158101ee0aa84510515004e009840b0fbe055403d844b06a60a341388d7b189a05d408188071872062a03dc01308161f7c03d827107ae0b7c187836509fa1a92071c18f0dfd01ee0ba80131846313420587df00160afc1aa835305be0c3c61c855b0e1a0fac290822309aa08ba01ec33508b1004e403803d08161f7c0aa8409057e321c005801308a201ec0a780e30316040c6bd8843179e2b4432c80ec81c7060c0ba810b041501ee005801300f601e409e80e30bd20aec0ba835d021709c4095403d8216040401e800b002601fc15d8296807b042c07f840b0fbe10240058143007a12ec1f4836d058a32640ba85e31741042e20587df0812042c00583970ab610f40098111187201fc1418061052d0a2e6cc81ad95b22fd4076841917c9057e00d862702be0a2a0cbc1ad032e130407941ad832e10241eb800b07ba05d4079848b071e134a0cbc2a902970f7438c414788be13b2098cc190de104be0ed81e102b102ce1cf812a8093092402440a594da2b1a04fc017085d012623784ef09e613c41188131069e195c0d481a5016605d4125812f00920afc15c809f091a0c4c2f4839f04120294301409f8cae154c367809e809304bc0ba824b08de06a400481a50cae0d3c27984f1046204c40a3804903da13dc6cf8c4102960b040cb8445013e1234479414b88de04c42bc848d1c9215820a3c4f309e211bc09886c9088e0d7c27f83c5196e0b02024c46f035201240d28009028e00ac3cd81970af60fd20a3c147029504be23781a904960694059800909de06b415f82bb025e0a520d6c46f035206940d686b503ae37240b041ad88de05d40d2813107ba17a472f81ac852b04ac1ae429380ae199a148c15b02c200c435b428b96be06d457b400180021eea144c0010a29031e00080c6850f000430f4279800215b207ec00101f9074e00085508363000428541ad89e613c40e64185863614ca0b5cdc90351006e00f801b15dd03be1e481d30361038e21e8564814b0614275409f8daa0dcc077407785f6128417f84c3166d01d629a80e30c7101c603889e111760df44e1407186ee19844e4402185c62dc2001c41907aa03b42158ad70c5618bc1ac8002803b0f7414a83c480030aac00e83dd00020fc4038802102d501c605280711562000400e80a500e20fc415583dd081a11443468a9880e3007400082ab07ba0fc4010c40d050e0074005800107e20aac1ee838707060e0415f82bb084e27aa000c0011526000400e80a515220aac1ee80210fa62a3a010c001014a2a4400e8a7305560f7438585c90bde01d403b8a3114ba0c3c209401d800201c4539800100e22a540528a91004200745188a9318460a2c1748a8e803b00040388a95014a2a4401082ab05222a3c1848a930926137400e8a9680e336640388a69037a28bc04f807d035a296a04fc2ab02d628bc187830680e30084155807102d62a0c6168a7f145e0a1c53c82eb053217da038c021014a01c4556809f15420a2c1748aaa813f0294155809f148a28e204fc0a50512029413c85c9036a163452f8c510112072c6978a4a80e30aac6168071156628f415e809f154901c61558c2d00420a1c149829114760ba40384293946e2a8c1818826850f0aac1c3838506120c8c4dc82b90695008605282ab07060e0414982a7054a008450d8c2d143a282c18182870b92173c2f7860b00ea0dfc50c84dd053b0c24249402199e6008204fc30906460d42010c2c7014a00041558a91151e007c184804f009a012c1aa835114920084016839f073a295414e800702f2027a163c0a500020aac6798a91185a2a4c51882bd85d635d453a42a580020a945088cf314d5) (q (ReplayFast.packedGroup 6 0x3c4160404381160f740898697092a1f7c002853d18ea34041d082050202010c6a3408b82e20f74001820904da04440d34005820e0f7404a8003032e03841f98593000a15dc23b8109021e05b432a8d65011612ca083c3dd02920e7408584bd012a000c38f819702ca03841f983ef0892164c002833308f60ffc620810706a20b7c69081ed02e218dc23b81eb02c606640d884b70c7a19142d785c509be1b6c108897c836307940a58692832f02540018593196a0254001814902860b9c6788d84820f03841f980950006164c0cb8d4702e2041c6498cb4832f052404a80030b260f740138d01196905960a4809500060a6c0b24149800a0254001871f00160f74224814305820adc0878280812b0f7407084111942025434b4147958206d456540f7886e14bc22d40e387e6044c01ac03509fa092c0a98208806b03dc1d78197006a038c09e81a5028d038e27e81970496038a01ac4110a76065c01a84fd01ee05d422e81491892326c0f981e7097e195c18b88f2832f13f4125828c81ef092427e4095800603dc0cb841f012a00aa07bc00309fa013c2b8802a804b0fdc2fd863f03b6332c01280f681d702a423c801480cf033c0fc8119047a02ac0cd80eb04ca140428182e100cd03de296824f0fae0c84387849b0796295c1f2847d0c4a15242a3858101ee09ec21c81b0857b37246f242ab9a3208d20a0c14110950a9e1218490854b04a4631427783021aea00ec277003a2e02110c84b0312061c16085110d6105a60b4868283b7047c2fe8a0e82bf27840af89a503fe0d14352858e82bf27841a288ff0a9608040fe841c81e3000c10380f1000631e410440f182be025400180f1196a08840ed8474844311740bb80f3028605cc22f86c702be025400180f1196a088423a415f812a000c0788cb501e60aec1038c4d015202841d9815e81e7117c0798443000605dc0b682a7111a1f7c69d847502ee05b422f8443054e22343ef80031a7603cc31b82bb0fce0a942528651040d0a961a98c23111e0cc2079c0f3012b000c22e81430a7605dc27e83dd012a1f7c26782a502e50aa60bb814302161f7c267884b02e50a9e0018208854b2234104411189e2042a010cb7300422dba041c11101060b6a14cc1870d5a06220dfc1f70df106be32b825c812302440df81ae84730fe411c417185ce0592033c23702e1003e121800e803f007c0334295823e0ca2149c34905d90a2e375831883830ac40e0428387220ce2030c0610d790a061118352835f02bc33a81af012109fe63c8595047723f41418281049609fc47f823b090a0d2428e428383da092c63a86e0850320ac47e82830f6a0474140428383da23e437e8485049623fa140c8fb11fa14bc0f6824b04fe23fc6df8349090a364447a427f849602a424988f3110a02742ce425994da107417e801484732b641728ade84530b7c36f405380c2014a109c2bf0dc9082e4f287f9032624ea0f9c5170afa11cc0f341df848a092c33841c5990e0d4c20e41b39bca063a0d6c3550839069e34b80e0819b000c066418b898a066c11c821282e3033c69141658b2632d20afc3df0089055647c864d11fd053e2de81bd0b350536054801501330264348414b8fee278c0ca89a280f300e403c801514da071c5e54079897e00e61f980e0806b00e403c810103be0fcc08783a9034e0ebc01a41479b321af203cc42d0296024403c814682970f7401c80030e75051e0508090807300e421680a900ee005201cc3f3007205340ef842d05be361c53686bc82870ed41d68112825b02a42de410b8502044a06dc097039e05942b540b9838607140574061837e1c8201ac003081900be22f8003009e000c05c844308a200bc32d814918720afc643828a805f00bc0308035005500be01782bf02ea09c4095819c805f02e400180db005e00ac1f9810b020615bc6bd8c3900061bcc38e854f06320cd2085c0030172036c017844319a2042c6bd86f30121042e001871d021616dc0f8809082170eec09486470de61afa06dc003029502e6001844301b6096400487e50171036e001804f0056000c2218ca103be07841ee81cd01b605b42be817681b711cc2db82dd0cae05a41e383350a9e0f844164015961a2c445758b09003e0054587810b188e181200acb09003e2c2c20c8a6d002a10bc16f84dd01b5042e22b810a82271034001840e8217146c58540e190be000c642409580060b2a03ac09506f201d204cc099013a2072062c20b025902e6001871680ff04540fe896080f7000c0ae40778e460caa017c003009d007613b8aef05f22dfa009cc870aba02e4197400d926a0a4c3f94003857e003400980030016321c2ad82bb003a201c14b401d801a01fc0504013801a20bc001801305be114403d40138152003601782df000601dc00680c50cf5003607082bb002601dc01580030812102c44082bf005e117c18a800b078a37246d1804b0632321c00684d5058a05c400e80dd0256099a03bc003005e0c640ab840b00160aec16f82bf08a201ec1df86511c8608141c786ee805f038415f88810006002c017814707d500be0c0845101b601dc5368bf5164e2fcc0178bf681c30384076800305be042c204840b0016114422f845d062a0c641e284150842390c26e84fb0092057a085c0030812102c070800b08be11740768315057e) (ReplayFast.packedGroup 6 0x278c094854507420ccc47d88650b2a1154100896880a3000c656403580061ee200ccb9717022b2400c8b8b08d22e02017c05700b224c2014c029010e00bc01a82710b2a0acc12286e4806b00a404380350f5a07b4017805118f215cc3778432806b00a4078805b006a00bc0148087048a1ffc0b940518052021c028802e80b700bc014808702ee01461258245042500d60148087005e346c15f80350e2603cc12586e4806b00a4043802f057e346c15986e4805f00a40438209005200bc0438716805f00a40c78443010e016c02885e7006a00ba02dc4dd0052021c12082bf00510146014808711fd00d622185e71942001401a40298052020402e895b0296127402d852f0d361f740c78171023a02ac68a86d700a2020402e81711086063c07f8067020d0146297872d0fba26942e0806512fa34644cb843500a2266c6e9899d086222b202ec081031e1b3c09e80290fba041c02e897d02e2025426f8687051a031c056899b0c9631340a480911bc902562c983ff0102041c014805d0fba045c02d814b0a5e1b3c0c7813d02e20254169899b02b200fc1468640812b0204014897d0d9e063c255813d0fba07b40c880ad1336192c16a867f03510176040818f0d9e04f4014816d030e062414c805d071610f42e08687019a397c057408180b603543da88fd04fe14bc0c988d71a3623e44708885019e08dc37286ef1b7e1334231848880b700a44d080d511f500a612f86cf09b600a402d813d010205b40858187031208c40848cec8103097c0148113029607ec72c810702e2033c0498e5280b700a40ca812304be052c0fd86cf09b605e44b4805b022608cc0cd80651cda27942df85bb02ae16a42d781071aaa02c406c80810272058c3648b9e80b700a40ca84db021603fc466402984be052c0fd8e5909b600a402d80ff0ff208fc08c8095020e1fc41ba8e328233097c0a584db0052016c07f87f9090a08fc0b68e5918a205dc083811908761aa43f840ff8a26092426780ff0212089c116865d09f1016e12f814b005207ec0a2402984be1b3c26d813d0052347c169815902da1fbc01f87d90466016c0b84081833206540fa89691cb2097c0a584db0016314411e8e33021616fc08981a5034616a406780b1076e0ef41d780090102053c4e782a10445042e12f81071cb2097c0a581fb1c6616fc2d1819509b60e2c4f284850cc6275c04a819902820722014c1ed0fea05ac0c786cf0fba04f429b810b029605c43ec838b0ff21ce408386db090a00a40498e1a82d703543da410b8fea07b412f84db0a6e08cc367813d029605c414a85c30b76185c2d785db0fe600a408580cf0f4900a608f81990c961fbc19e849b005206e450f410b841e315c6a581630fe21fe40c4810b1cbe0c420abc0d5010e063c1c581ed028b0514083414f9096315409a81631c76113a0a2c17100cf019c089819101561b4c4ad411392fa06544c440678fa21f7403387d8812302440a881570225024606a8087031e05140ad85930716137c04882e7084a053a048c38b02d602420a2c0d5010e041c0c7813d1086050400a41138216056c0ae882f007e07b406a818f010e0e2c26f81750b7a044c0a0c09302e1044e45687a500d222f2085c0d5031e061c02e80cd81aa012c0d9408781aa063c2218003001618640668d5108c2021c677813d028a18cc0f686a5031210f40b1816d0226042c10a81491b561a1a043c0d5031e110c001800b0c3203346a887ad1086063c102854b038a05042dc80870a090506668816d0212043c3648cce810f081442181c50a961ecc04381410592163c6d5836f0666060416689d88283256c03289a281fb033c07e411580061eb414840d581aa000c2d040d5836203541ec81b481ab03540b781410342076408a819f131626244ab87d90e2a260414d852f093a065c21a82530156345402889831b9a26120cfc1d9022a16540f6829b033e06444b280ab12d625a44b6852f066e37344b141d983be31e20d0c0d502de06c40d040d583620414100859501a906d668d80d482df06c415a81051a3605ba0d8c14107220b020c8c093046e031a0a0c14103223464255816f057206863f98967130e277c0f788ba832f25b40f7898c82df218c433829b09c105060c88c5502c6212c09a8d1909560504422884d0336219c6aa85a7103a16c411b80d8828306442558d19109604d40cb839118aa05bc0a0844d001606c40a982ab0342092c29f80ff02020e2400881b501521b0c27e41b588ea17b43618181078506c61598234832f25a46f689e283230ad40c8820b05660a6c10080d5032e06d44f141978dc6064c49c84291215064615a84dd0362035463c8595032e08c412281ed0402024c0c8819f018e02ac485819312d106d6214896883630ad41c884dd032e04ec3f084d6810f21344c5808712ad067e3e887f70fb201943fc40d593ba03543f941978f4a22f40c98890832326243ec8193123505c642a8865032a1e420b2c2f30b79052612687b30b79050e0ec865c822721a440e88550322218a05ac009016a0a5a088c3350839042e33789de820f22f43d28195115902560b684d880a70f8c62680528117009c4098a6480bf047468440438116010c1ee81130d2e1f7c425811307da0fc40a182a902ee0adc286853f02e6042402f8205033e08aa021c0430116)))) (q (q (ReplayFast.packedGroup 6 0x15d42df83f70d4a1f52019c93b0ff2010447f811d0eb6000c014810512da279c1968253093a02ac4608033012601642408d8f03aa10042018453050e11fc20b8d7880330e44254805b0666006202dc7f90006279c405861b0b8a183c2cb8125005201b462c805b134a0ffc47f8201020a24ec02b8e0d02fd01b60f687f90006279c40586150c62183c2cb802911fe01cc02b817f00da03da039c93b020a0a32036c3ff1c19009608f82690b7e0fdc065806c8007000c012407180060882037c00311f501ae00180da80ab000c16840478006395a018c003012d00b6001883c8057000c4a840218006226200ec8070096313440380a9061a30b4021804700521abc00e803102ba013c0aa8c75057200ac101401d87fa04d422c8807054600c461a801d1ae6081428b8c751a361bbc40f84af005a0d1419d81dd0136008402a826b0189011e05480290d96010c31482df011a11ec0f6806b008e1bea035c2df014901a6001823a809f019c12581750de6013c104866b09ba00a40198b4d0836027a033c06705be00a42ac86cd110a037c349406780ce340c27e830d061e007416f8029190e1b42033c02905be31e410486f30d81006e61680a9189a08a2006c1ed0bc9000e001804f00360032029c64f186900ae12e8652801b00a4015800d07e60384029400d8056000c014800d03e2237c15f818503890176027866a802324f4008405b84b637a4284870480b307dc1e7404d866a02a40b4841c807f366431340339b322e12005c00b010500c60058368803b002c33940138016156a008c25101f9001e014804b006600440f6800718ea201c1028c11009e00fc22c801d006a1564343806900261fda008c00718ea0a34003841d00522da45b182f50d81001e1cf804b000a0434616804d073a013c6e482b9000e336c1b385170a321e340088351010a0b7c0148a6d0c4d001e002810d185a07b41cf804b04ce00c4028839d0666013c6e4847b057e0164003849302ea091410e821905be0d24102851f1c4a01cc24c805b0ab2101c516868680b700fc13a81cf1a7219941ab4007807e09cc0bb8073043e05b411280ef04ea073c69c80070a4e06fc13781cd011e12b41ab40599b920372028c04d073e37240258cf10e06099a026cdc9061211b41ce8005009e01340ad829d099a13ec024829b064d0136002804d021900860108692806b000c012402f80522b1200dc003040e003615f800c8033279c0af8868801b000c47c8003110a00340148019003600bc30a8c210576351442d402f90ce14c409088770666321c0c08d1d10c1006e006800311fa006408d80290bb60d14309861507ee308403f80f900d5006626b82b3049603c400d400d801a000c473400d801a000c15f88f880271e4419e87ee801b00a400980a3066618ec006800300160064017844318da03a46ce8049019219b2017c3330a7609f40e684cd050630d415d81ae803300a400980a307220ab2009c25f00061bca006c39104be000c01486f30c76028c1998c87030234740aa40038026097c1468029000600d422180510a821a9400c85c3001a32e43f980f511750036117807100de0042001c01304be0a3402c82310032170c2f5855f0006002c0148d5105760afc0be800d024e028c199802f0f821fac07387a1051e12ea017c029005e01aa02cc0290db2004c12f86a50006006e3d68668803300a4131826102461fda006c0290019004e15f805b0026267c00c85c10052006c249859f06aa2e5200dc28d133e1f7409285c113460d344cd89a500361a944d188d10725006e6e986a28033016c00989a512fa0afc4cf8dc71159004e15f805d05be000c2a185a5087e11046a887ad0e261144014806700b2020403d815110021adc0098807003602441a98dd3045e006203dc02900f6372405080030b4a01ec2d984510df6006c043828508d22d0a043c68b1cca189a02cc00300b1019e001823500b3080402c405d80520d54249827680b7000c01487ad1aa2179c21f82bf04ae03b405480990c4501660438160804b016c02c8025051a03aa02dc05b13c607f4432405b93c6016401289c500b6277419f81ac80b7019c02c859513c600944e288bd13ba0cfc7134059804a016424989e513c627142438029117a0df45cc4059804a271402c81ed117a027412582491342262472c80cf1ca5016645e8025138a00a404e8059047a268463c89dd10ca0d54054834115e5016601289c5013a04b2012c8bd00b602bc0128243048e2792012c05d004a01643c5802916e902be02e802500b21e2c45e8029131208dc5ba405d917a016c02c89dd0496091405889e480b701644ee89a1004a00a445e878b047a32e202cc7f50052016c4d0828d1cb20ae44dd80590ccd016e02e8025815e279402d860d004902be06383b9015d031e0578293139e08c406389e50536219405689a10052278c1468e59067a1c3c14a81d108f616fc046831f062d031e11880258fea016c0578293004a273a02dc05b015d00964f1852710ca04743a8802913420a343e785bf0b8a0092057c0af13ca277466188bd0163371c4c440af815e1a744d040af93ba00a44f183b110c9016e02d88bc812b00a45bb409197122dfc2348b90810f013c001810c8103014408a405d80ba019e14d89e480bb275c45e89e301ca219202dc29b13ca) (ReplayFast.packedGroup 6 0x16002801594da0f9a008c007003e0034001815d0c521194099858514da152400881c315de2c8c5968b3b1655004604a869317ba2cec5eb400d8002000c0038161001a0e6c1ee808a801b000c0038161002a05641f9800d08de164409780b7087a002412c8010801b000c0f1800d00fa29d42c480a70ba20b6200ac333000a00c2006c0fb0b962f7a001cc4d0002003400d8043002a11bc003815d01122a140eb8a3f042e009c1d58c55026202d40014011800e00443838aef037a2d8a00dc001001a01242378007196a058200ac00d000a005400d800108de001c0ae8245147d000e135800304da012434b846f09de001c0ae8201043611ac295401b800a001c0984015801a0014009c00702c20002008c0110cd62b640618ac0802331c405f4007905e00a46cc800715de070c5b74007800e20bc014803e800f372400080111576399410c80130402012c13380070255004e0088049034e0432008c82f001b00a4374400983760032000c0130022004c004806f11f21ed400088850c6a371c00d88e080271ed4037882b11ce00540ca88fd06b6170c2af82b90025005612080098012008410488f91056008447381f900ba01bc00a80c1012612d43ce4015804220ac47381f9002a0d1447e402180120084415888901260024159824b048e06ac472801d09710086037882b0042092c35982471106019c03a88e28043092c03380a900ee16f411b88848037346c63d800e802331e40348594801f003c00d83d90021006e49187c1001e009400d84050041009600780091ca1003e007893480430ae449840119236004401288d71082003c41f883b0b2a080401040258012003c41d402180ca20c2008c0110002003c48d88d700122534321824b122605dc0cd889702c61e8c11b8d4101b10046448891b0022371c49a40119236004401585270041004646b891b004a1f2c08e889b0b2a033c10089170156062c15c80110b690096294891b0043235c2ca81ed0402121403287bd1116047404980e5066e364448889330526243a007c0211272003c491402192721f0441a8539068a176c0ff84b50c3617147198020801f003c01288410f82003c0128531024a235c1a285db0c2600cc1008481123100ce1a2800f004a227404981fd00290096298824b02ee058c01288190d3a20e443b860f0b5e00cc1238832806708dc666402591ae190c3e081250066024c012890a806710a44454025868a14c42b1847b0355003e00787cb0f2204ec3cf401b806a235a007c89111ae00d400788111245003e014837b003631cc6e3861118ce009448f8245107e003c1538949189a2162012c24306f604ec68b80248037006c0154031853e00640f1402d88ea314400540259b8e20ca00dc13b0059005620e8015003300a400d4007840a075c0218006802720ac478805f0f6900360de85bc801702e40b240098052009400c800906a213f4002839f0a7a13ec26484cb1a0636741dc8cf105720a6c028817702e6004c005818d02ba003401b831b041214ca005c4b11002060c0058330804b00a429e83a10206006427d84c90996340c6ce83b919e20ae4004802502e606344008def007900960bb80198536009400480a9006200a400c4031804a002429e829b057208241028031073e0d44193804909ea31b426784831ab20b5402a8dc90076344a018c025053608140188cf100a500c600480a900520cd404c8af2804b0024054829b0066210c0208031001214f43cd8351004a012406b4041853600cc0048682806300c4019c009029900c6018853d054a210a018c0090a7a00c408080bb0afd00c601881e700920024188856905360ae40f48351009900c6256803100120d4463a86f3022100c6018828d0a7a0a92018c53d054a04f40048041002a00cc018809d008d010600480a88067078433e4007800e0572004c29b00120a3401486fe8013002400e829b000e0824014804302ba006610281d7007d002629e829b05720064004804501660d2427e8c4518da05d402780330382018c0ce831680670af407181888033028400c402589ea0b5c1cc40198a7a0c44636831705620a2a001c10f028500064348001000607e44d24003803227840698001806600944f3820500020cf44e9801913c20d0c4e4829313b623fc3fc80030066269425185bb0b86157c1278333023a304414782af137e12ac49d8057008202f403681d28083171c3fc403380020ccc00c8c7513c1009600c89e10b2a1fe400189a5003227844608523057226fa000c001131a009400c83d913c10006019802500021fe408e805912da16ac0204059840223fa020c96d03361e8c4f3402580021fe40018029004900ce00087f9000600a402c8025934a14dc012400180b6276c47f8033008226943fc80570006095408e8001040225b44f3832d0156120413c806d81a22302000c05b13b600cc00c89e10ff2015c12a811d083a23040a6809301a20d2400080ad13a5016e47f80330082269402d898d00da1074460814d012600541858cda80db1fe408e8003040225b44f3832d0902166463b81630c39016e47f8033008226943fc8057000610dc12a811d00b208044b689e7065a12740cd848105121664106828680b300642ca89e08083000c3fc8033023a00a4251805719a500ce46087f9000600cc4d284a30b86)) (q (ReplayFast.packedGroup 3 0x18142c285490b1217440018d970c4e149422b83a71b0100266cc80088017000c6cc80608013000c0038146800b1a04001c0010006002c00480050086001c689849f1ac9001600080030012002c0bc800d02a631343808007003e02e41f38133005e16f42c18589038e16342e88b490f56008c09b8325039600b4002400d8002002c00180071a26057409f843d0019002600080030026002c0038159027e04f40088b53001201e2008c43d03c50036016801480170004006800300220b7c0058d0f000e057402182df005a006c1e0400b85be02240eb83ab0826343c005401b840201aa008cc4d001a000c00880430029) (q (ReplayFast.packedGroup 2 0xc00386ed14da0b7c6588238801f003400e8701002e04cc2c485d106c6003400e80090022054c00180190cbe005c0ba869f0be601c4217800f09c62d2c0bd8b548027366400186a08023000c5d681b717f90036001800d0012000c6cc86f4801b010c0b340098012007401480030db900260048007003e) (ReplayFast.packedGroup 1 0x4003800302c2056401c800a8007000c004800d000a010c34440058006129c04a801d000900360068019003a004400780128023))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18400 : (runProg 6 (evenMask 217) (s18400,get4 s18400 0) p18400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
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
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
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
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h18 h20 h22 h26 h36 h70 h76 h82 h86 h88 h90 h100 h102 h104 h110 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u86 (R u70 Z283 70) 86) 102)
  have u72 := (R u102 (R u86 (R u70 Z289 70) 86) 102)
  have u66 := (R u102 (R u86 (R u70 Z292 70) 86) 102)
  have u78 := (R u102 (R u86 (R u70 Z293 70) 86) 102)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u101 := (R u104 (R u102 (R u70 Z1954 70) 102) 104)
  have u98 := (R u104 (R u102 (R u70 Z1963 70) 102) 104)
  have u118 := (R u104 (R u102 (R u70 Z1966 70) 102) 104)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s18400 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4891 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1425,(R Z5868 u124 124),Z1425,Z1425⟩,⟨Z2652,(R Z7809 u101 101),Z2652,Z2652⟩,Z3733⟩,⟨⟨(R u65 Z446 65),(R (R Z5056 u76 76) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6558 u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2971,(R Z4026 u72 72)⟩,⟨⟨(R u79 Z743 79),(R Z5285 u20 20),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2153,Z7102,Z2153,Z2153⟩,(R u63 Z3232 63),Z4444⟩,⟨⟨Z1155,(R (R Z5664 u36 36) u100 100),Z1155,Z1155⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z7527 u88 88) u98 98) u110 110),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3467,Z4720⟩⟩,⟨⟨⟨Z88,(R (R Z4917 u76 76) u78 78),Z88,Z88⟩,⟨Z1491,Z6019,Z1491,Z1491⟩,(R u113 Z2744 113),Z3773⟩,⟨⟨(R (R (R (R Z506 u66 66) u76 76) u78 78) u90 90),(R Z5120 u78 78),(R (R (R (R Z506 u66 66) u76 76) u78 78) u90 90),(R (R (R (R Z506 u66 66) u76 76) u78 78) u90 90)⟩,⟨(R Z1814 u100 100),Z6655,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u63 Z3031 63),(R (R (R Z4084 u36 36) u76 76) u100 100)⟩,⟨⟨(R u15 Z765 15),Z5453,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2214,Z7127,Z2214,Z2214⟩,(R u127 Z3260 127),Z4504⟩,⟨⟨Z1277,(R (R Z5714 u36 36) u100 100),Z1277,Z1277⟩,⟨(R Z2503 u110 110),Z7577,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3563,(R (R Z4755 u72 72) u78 78)⟩⟩,⟨⟨⟨Z146,(R Z4965 u76 76),Z146,Z146⟩,⟨Z1516,(R Z6163 u118 118),Z1516,Z1516⟩,(R u127 Z2840 127),Z3861⟩,⟨⟨Z580,(R (R (R Z5156 u36 36) u78 78) u100 100),Z580,Z580⟩,⟨(R u104 (R (R Z2081 u72 72) u100 100) 104),(R Z6738 u98 98),(R u104 (R (R Z2081 u72 72) u100 100) 104),(R u104 (R (R Z2081 u72 72) u100 100) 104)⟩,(R u63 Z3126 63),(R Z4144 u78 78)⟩,⟨⟨Z950,Z5491,Z950,Z950⟩,⟨Z2255,(R Z7169 u110 110),Z2255,Z2255⟩,(R u127 Z3298 127),(R (R Z4560 u36 36) u100 100)⟩,⟨⟨(R u26 Z1304 26),(R (R Z5768 u36 36) u100 100),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u113 Z2537 113),(R Z7643 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3617,(R (R (R Z4803 u36 36) u72 72) u100 100)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1627,Z6438,Z1627,Z1627⟩,(R (R Z2907 u88 88) u118 118),(R Z3903 u78 78)⟩,⟨⟨(R Z692 u6 6),(R (R (R Z5248 u20 20) u36 36) u100 100),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z2137,Z6869,Z2137,Z2137⟩,Z3185,(R Z4188 u78 78)⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R (R Z5609 u36 36) u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2318,(R Z7500 u88 88),Z2318,Z2318⟩,Z3399,Z4634⟩,⟨⟨Z1382,(R (R Z5785 u36 36) u100 100),Z1382,Z1382⟩,⟨Z2594,Z7722,Z2594,Z2594⟩,Z3665,(R Z4853 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4897 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z5872 u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨Z2680,(R Z7843 u110 110),Z2680,Z2680⟩,Z3745⟩,⟨⟨(R u65 Z452 65),(R (R Z5069 u20 20) u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6563 u98 98) u118 118),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u26 Z2984 26),(R Z4038 u72 72)⟩,⟨⟨(R u79 Z748 79),Z5432,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2165,(R Z7108 u98 98),Z2165,Z2165⟩,(R u63 Z3241 63),Z4458⟩,⟨⟨(R Z1177 u88 88),(R (R Z5669 u36 36) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7534 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3495,(R (R (R Z4733 u72 72) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4926 u20 20) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1495,Z6119,Z1495,Z1495⟩,(R Z2774 u38 38),Z3800⟩,⟨⟨(R (R (R (R Z511 u66 66) u76 76) u78 78) u90 90),(R Z5134 u78 78),(R (R (R (R Z511 u66 66) u76 76) u78 78) u90 90),(R (R (R (R Z511 u66 66) u76 76) u78 78) u90 90)⟩,⟨(R Z1896 u38 38),Z6670,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z3061 127),(R Z4104 u76 76)⟩,⟨⟨(R u79 Z794 79),Z5458,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2236,(R (R Z7133 u98 98) u110 110),Z2236,Z2236⟩,(R u63 Z3266 63),Z4512⟩,⟨⟨(R Z1286 u90 90),(R Z5736 u124 124),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z7587,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3575,(R (R Z4764 u72 72) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R Z4988 u76 76),(R (R (R Z188 u66 66) u72 72) u76 76),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨(R u86 Z1535 86),Z6259,(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R u127 Z2849 127),Z3868⟩,⟨⟨Z588,(R (R Z5188 u78 78) u124 124),Z588,Z588⟩,⟨Z2107,(R (R Z6802 u88 88) u110 110),Z2107,Z2107⟩,(R u127 Z3151 127),(R Z4158 u78 78)⟩,⟨⟨Z965,(R Z5501 u124 124),Z965,Z965⟩,⟨Z2269,Z7352,Z2269,Z2269⟩,Z3320,(R (R Z4572 u36 36) u100 100)⟩,⟨⟨(R u26 Z1311 26),(R (R Z5773 u36 36) u100 100),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u49 Z2542 49),(R (R Z7650 u98 98) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3632,(R Z4810 u72 72)⟩⟩,⟨⟨⟨(R (R Z376 u6 6) u40 40),(R (R (R Z5020 u36 36) u76 76) u100 100),(R (R Z376 u6 6) u40 40),(R (R Z376 u6 6) u40 40)⟩,⟨Z1631,(R Z6455 u98 98),Z1631,Z1631⟩,(R u113 Z2940 113),(R (R Z3974 u72 72) u76 76)⟩,⟨⟨(R Z696 u6 6),(R Z5261 u20 20),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z2141,(R Z7082 u88 88),Z2141,Z2141⟩,Z3199,(R Z4242 u20 20)⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R (R Z5614 u36 36) u100 100),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R (R Z2343 u101 101) u110 110),(R (R Z7508 u88 88) u110 110),(R (R Z2343 u101 101) u110 110),(R (R Z2343 u101 101) u110 110)⟩,Z3434,Z4660⟩,⟨⟨Z1392,Z5823,Z1392,Z1392⟩,⟨(R u49 Z2608 49),(R (R Z7747 u98 98) u101 101),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3682,(R Z4858 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4901 u72 72) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1469,Z5983,Z1469,Z1469⟩,(R (R Z2698 u100 100) u124 124),Z3759⟩,⟨⟨(R u26 Z465 26),(R (R (R Z5092 u36 36) u78 78) u100 100),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R Z1786 u36 36),Z6583,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R (R Z3013 u90 90) u124 124),(R (R Z4052 u76 76) u78 78)⟩,⟨⟨(R u79 Z757 79),Z5438,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z2183 u98 98) u110 110),(R Z7116 u118 118),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,(R u127 Z3250 127),Z4468⟩,⟨⟨Z1191,Z5702,Z1191,Z1191⟩,⟨Z2454,(R Z7558 u88 88),Z2454,Z2454⟩,Z3505,(R (R (R (R Z4741 u36 36) u72 72) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4953 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1500,Z6135,Z1500,Z1500⟩,(R (R Z2779 u22 22) u38 38),Z3823⟩,⟨⟨(R u15 Z531 15),(R (R Z5146 u78 78) u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u104 Z2009 104),(R Z6683 u118 118),(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z3073,(R (R Z4114 u76 76) u124 124)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5465 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2241,Z7158,Z2241,Z2241⟩,(R u63 Z3270 63),Z4522⟩,⟨⟨(R u26 (R u18 Z1293 18) 26),(R Z5748 u124 124),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨(R u113 Z2528 113),(R Z7596 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3591,(R (R Z4769 u20 20) u72 72)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4999 u76 76),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6343 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2859,Z3876⟩,⟨⟨(R u15 Z622 15),(R Z5209 u20 20),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2113,Z6824,Z2113,Z2113⟩,(R u127 Z3162 127),(R Z4170 u78 78)⟩,⟨⟨Z1004,(R Z5506 u124 124),Z1004,Z1004⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z7429,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,Z3327,(R (R Z4579 u36 36) u100 100)⟩,⟨⟨Z1363,(R (R (R Z5777 u36 36) u100 100) u124 124),Z1363,Z1363⟩,⟨(R u49 Z2546 49),Z7681,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3639,(R (R (R Z4828 u36 36) u72 72) u100 100)⟩⟩,⟨⟨⟨Z406,(R Z5047 u76 76),Z406,Z406⟩,⟨(R Z1654 u88 88),(R Z6527 u118 118),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2952 113),(R Z3998 u72 72)⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5269 u20 20) u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2145,(R Z7089 u88 88),Z2145,Z2145⟩,Z3210,Z4344⟩,⟨⟨(R u86 Z1058 86),Z5639,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2352,(R Z7516 u88 88),Z2352,Z2352⟩,Z3452,Z4694⟩,⟨⟨(R u26 Z1397 26),Z5847,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2623 113),(R Z7758 u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3701,(R (R (R Z4863 u36 36) u72 72) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4906 u76 76) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1479,Z6007,Z1479,Z1479⟩,(R u49 Z2706 49),Z3763⟩,⟨⟨(R u26 Z475 26),(R Z5099 u78 78),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1791,(R Z6611 u101 101),Z1791,Z1791⟩,Z3018,(R Z4076 u76 76)⟩,⟨⟨(R u15 Z761 15),Z5442,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z2188 u98 98) u110 110),Z7122,(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,(R u127 Z3254 127),Z4484⟩,⟨⟨Z1235,(R (R Z5710 u36 36) u100 100),Z1235,Z1235⟩,⟨(R Z2478 u40 40),(R (R Z7563 u88 88) u110 110),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3539,(R (R (R Z4749 u72 72) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4961 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1507 26),Z6151,(R u26 Z1507 26),(R u26 Z1507 26)⟩,(R u63 Z2820 63),Z3832⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5152 u36 36) u78 78) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z6703 u118 118),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,Z3096,(R Z4132 u78 78)⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R (R (R Z5471 u36 36) u100 100) u124 124),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2248,Z7164,Z2248,Z2248⟩,(R u63 Z3274 63),(R Z4546 u124 124)⟩,⟨⟨(R u26 Z1298 26),(R (R Z5762 u36 36) u100 100),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u113 Z2532 113),(R Z7633 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3613,(R (R Z4781 u20 20) u72 72)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z5010 u76 76) u124 124),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6410 u98 98),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R Z2883 u40 40),Z3881⟩,⟨⟨(R u79 Z657 79),(R Z5219 u20 20),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2131,(R Z6843 u98 98),Z2131,Z2131⟩,(R u127 Z3166 127),(R Z4178 u78 78)⟩,⟨⟨(R (R Z1017 u82 82) u88 88),Z5594,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2300,(R Z7490 u88 88),Z2300,Z2300⟩,Z3393,(R (R Z4586 u36 36) u100 100)⟩,⟨⟨Z1370,(R (R (R Z5781 u36 36) u100 100) u124 124),Z1370,Z1370⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z7691 u98 98),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3645,(R (R (R Z4839 u36 36) u72 72) u100 100)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z5052 u76 76) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6547 u98 98),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2958 113),(R (R (R Z4012 u36 36) u72 72) u100 100)⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5273 u20 20) u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2149,(R Z7094 u88 88),Z2149,Z2149⟩,(R Z3226 u110 110),(R Z4364 u124 124)⟩,⟨⟨Z1129,(R Z5650 u124 124),Z1129,Z1129⟩,⟨Z2361,(R Z7521 u88 88),Z2361,Z2361⟩,Z3460,Z4712⟩,⟨⟨(R u26 Z1406 26),(R Z5855 u124 124),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2634 113),(R (R Z7765 u98 98) u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3716,(R (R (R Z4867 u36 36) u72 72) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4892 u72 72) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5869 u124 124),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2658,Z7834,Z2658,Z2658⟩,Z3735⟩,⟨⟨(R u65 Z447 65),(R (R Z5061 u20 20) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6559 u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2977,(R Z4030 u72 72)⟩,⟨⟨(R u79 Z744 79),(R Z5295 u20 20),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2154,Z7104,Z2154,Z2154⟩,(R u63 Z3233 63),Z4452⟩,⟨⟨Z1167,(R (R Z5665 u36 36) u100 100),Z1167,Z1167⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7528 u88 88) u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3488,(R Z4722 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4918 u76 76) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1492,(R Z6023 u118 118),Z1492,Z1492⟩,(R (R Z2750 u101 101) u118 118),Z3774⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u78 78),(R Z5123 u78 78),(R (R (R Z507 u66 66) u76 76) u78 78),(R (R (R Z507 u66 66) u76 76) u78 78)⟩,⟨(R Z1815 u100 100),(R Z6659 u110 110),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u63 Z3037 63),(R Z4096 u76 76)⟩,⟨⟨(R u15 Z766 15),(R (R Z5454 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2217,(R Z7128 u98 98),Z2217,Z2217⟩,(R u127 Z3261 127),(R Z4506 u124 124)⟩,⟨⟨(R Z1282 u90 90),(R (R (R Z5715 u36 36) u100 100) u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u49 Z2509 49),(R Z7578 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3566,(R (R Z4757 u72 72) u78 78)⟩⟩,⟨⟨⟨Z152,(R Z4980 u76 76),Z152,Z152⟩,⟨(R u26 Z1519 26),Z6166,(R u26 Z1519 26),(R u26 Z1519 26)⟩,(R u127 Z2841 127),Z3863⟩,⟨⟨Z581,(R Z5175 u78 78),Z581,Z581⟩,⟨Z2083,(R Z6794 u88 88),Z2083,Z2083⟩,(R u63 Z3127 63),(R Z4146 u78 78)⟩,⟨⟨Z951,Z5495,Z951,Z951⟩,⟨Z2258,(R Z7311 u88 88),Z2258,Z2258⟩,(R u127 Z3299 127),(R (R Z4564 u36 36) u100 100)⟩,⟨⟨(R u26 (R u18 Z1305 18) 26),(R (R Z5770 u36 36) u100 100),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨(R u113 Z2538 113),(R (R Z7644 u98 98) u101 101),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3618,(R Z4806 u72 72)⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),(R (R (R Z5017 u36 36) u76 76) u100 100),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1628,Z6439,Z1628,Z1628⟩,(R u49 Z2920 49),Z3931⟩,⟨⟨(R Z693 u6 6),(R Z5251 u20 20),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z2138,Z6873,Z2138,Z2138⟩,Z3194,(R Z4210 u20 20)⟩,⟨⟨Z1023,(R (R Z5610 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2319,(R (R Z7502 u88 88) u98 98),Z2319,Z2319⟩,Z3420,Z4636⟩,⟨⟨Z1388,(R (R (R Z5786 u36 36) u100 100) u124 124),Z1388,Z1388⟩,⟨(R u49 Z2595 49),Z7726,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3668,(R Z4855 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4898 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1447,Z5959,Z1447,Z1447⟩,⟨Z2686,(R Z7845 u110 110),Z2686,Z2686⟩,Z3746⟩,⟨⟨Z455,(R Z5089 u78 78),Z455,Z455⟩,⟨(R Z1736 u36 36),(R Z6566 u98 98),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2997,(R (R Z4042 u72 72) u124 124)⟩,⟨⟨(R u79 Z749 79),(R (R Z5433 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2166,(R Z7110 u101 101),Z2166,Z2166⟩,(R u63 Z3247 63),Z4460⟩,⟨⟨(R Z1179 u88 88),(R (R (R Z5670 u36 36) u100 100) u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7535 u88 88) u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3496,(R (R Z4738 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z4927 u20 20) u36 36) u76 76) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1496,Z6122,Z1496,Z1496⟩,(R (R Z2776 u22 22) u38 38),Z3810⟩,⟨⟨(R u15 Z518 15),(R (R Z5136 u78 78) u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1897,(R Z6675 u110 110),Z1897,Z1897⟩,(R u127 Z3062 127),(R Z4106 u76 76)⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u78 78),Z5460,(R (R (R Z810 u72 72) u76 76) u78 78),(R (R (R Z810 u72 72) u76 76) u78 78)⟩,⟨Z2237,(R Z7134 u98 98),Z2237,Z2237⟩,(R u63 Z3267 63),(R (R Z4514 u36 36) u100 100)⟩,⟨⟨Z1287,Z5740,Z1287,Z1287⟩,⟨(R u113 Z2525 113),(R (R Z7593 u98 98) u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3578,(R (R Z4765 u72 72) u78 78)⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u72 72) u76 76) u100 100),(R (R Z4989 u76 76) u124 124),(R (R (R (R Z189 u66 66) u72 72) u76 76) u100 100),(R (R (R (R Z189 u66 66) u72 72) u76 76) u100 100)⟩,⟨(R u86 Z1541 86),Z6275,(R u86 Z1541 86),(R u86 Z1541 86)⟩,(R u127 Z2850 127),Z3873⟩,⟨⟨Z590,(R Z5189 u78 78),Z590,Z590⟩,⟨Z2109,(R Z6808 u98 98),Z2109,Z2109⟩,(R u127 Z3152 127),(R Z4164 u78 78)⟩,⟨⟨Z966,Z5503,Z966,Z966⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z7361 u98 98),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3321,(R (R Z4574 u36 36) u100 100)⟩,⟨⟨Z1341,(R (R Z5774 u36 36) u100 100),Z1341,Z1341⟩,⟨(R u49 Z2543 49),(R Z7651 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3633,(R (R Z4811 u72 72) u124 124)⟩⟩,⟨⟨⟨(R (R Z377 u6 6) u40 40),(R Z5039 u76 76),(R (R Z377 u6 6) u40 40),(R (R Z377 u6 6) u40 40)⟩,⟨Z1644,Z6459,Z1644,Z1644⟩,(R u113 Z2943 113),(R (R Z3978 u72 72) u78 78)⟩,⟨⟨(R Z697 u6 6),(R Z5264 u20 20),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z2142,(R Z7083 u88 88),Z2142,Z2142⟩,Z3200,(R (R Z4246 u20 20) u124 124)⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R (R (R Z5615 u36 36) u100 100) u124 124),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2344 u110 110),(R Z7509 u88 88),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3437,(R Z4668 u124 124)⟩,⟨⟨Z1393,Z5828,Z1393,Z1393⟩,⟨(R u49 Z2610 49),(R Z7754 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3686,(R (R (R Z4860 u36 36) u72 72) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4902 u72 72),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1470,(R Z5990 u98 98),Z1470,Z1470⟩,(R (R Z2699 u100 100) u124 124),Z3760⟩,⟨⟨(R u26 Z471 26),(R Z5095 u78 78),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R Z1787 u36 36),(R Z6587 u110 110),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z3014 u90 90) u124 124),(R Z4070 u76 76)⟩,⟨⟨Z758,Z5439,Z758,Z758⟩,⟨(R (R Z2184 u98 98) u110 110),Z7117,(R (R Z2184 u98 98) u110 110),(R (R Z2184 u98 98) u110 110)⟩,(R u127 Z3251 127),Z4470⟩,⟨⟨Z1192,(R Z5703 u124 124),Z1192,Z1192⟩,⟨(R Z2475 u40 40),(R (R Z7559 u88 88) u118 118),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3517,(R (R Z4745 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4954 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1501 26),(R Z6139 u101 101),(R u26 Z1501 26),(R u26 Z1501 26)⟩,Z2806,Z3829⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5149 u36 36) u78 78) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u104 Z2013 104),(R Z6691 u110 110),(R u104 Z2013 104),(R u104 Z2013 104)⟩,Z3093,(R (R Z4116 u76 76) u124 124)⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R Z5466 u36 36) u100 100),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z2242,(R Z7159 u110 110),Z2242,Z2242⟩,(R u63 Z3271 63),Z4534⟩,⟨⟨(R u26 Z1294 26),(R Z5750 u124 124),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u113 Z2529 113),Z7624,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3593,(R (R Z4773 u20 20) u72 72)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5000 u76 76) u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6362 u88 88) u98 98),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2860,Z3878⟩,⟨⟨(R u15 Z634 15),(R Z5210 u20 20),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2116,(R Z6825 u110 110),Z2116,Z2116⟩,(R u127 Z3163 127),(R Z4172 u78 78)⟩,⟨⟨Z1005,Z5507,Z1005,Z1005⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R Z7445 u98 98) u101 101),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,Z3352,(R (R Z4580 u36 36) u100 100)⟩,⟨⟨Z1364,(R (R Z5778 u36 36) u100 100),Z1364,Z1364⟩,⟨(R u49 Z2547 49),(R (R Z7683 u110 110) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3641,(R Z4835 u72 72)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R Z5049 u76 76) u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1656 u88 88),(R Z6535 u98 98),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u113 Z2953 113),(R Z4002 u72 72)⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5270 u20 20) u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2146,(R Z7090 u88 88),Z2146,Z2146⟩,Z3216,Z4354⟩,⟨⟨(R Z1075 u69 69),Z5643,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2354,(R Z7517 u88 88),Z2354,Z2354⟩,Z3454,Z4696⟩,⟨⟨(R u26 Z1398 26),(R Z5848 u124 124),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2624 113),(R (R Z7759 u98 98) u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3703,(R (R (R Z4864 u36 36) u72 72) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z4910 u76 76) u78 78),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1480,Z6011,Z1480,Z1480⟩,(R u49 Z2707 49),Z3764⟩,⟨⟨(R u26 Z476 26),(R (R Z5100 u78 78) u124 124),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1809,(R (R Z6615 u101 101) u110 110),Z1809,Z1809⟩,(R u63 Z3024 63),(R Z4078 u76 76)⟩,⟨⟨(R u15 Z762 15),(R (R Z5444 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2189,Z7123,Z2189,Z2189⟩,(R u127 Z3256 127),Z4496⟩,⟨⟨(R u26 Z1236 26),(R (R Z5711 u36 36) u100 100),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2479 u40 40),Z7567,(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3540,(R (R Z4750 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4962 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1510,(R Z6155 u110 110),Z1510,Z1510⟩,(R u63 Z2826 63),Z3854⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5153 u36 36) u78 78) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6704 u118 118),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,Z3097,(R Z4138 u78 78)⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R (R Z5472 u36 36) u100 100),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2249,(R Z7165 u118 118),Z2249,Z2249⟩,(R u127 Z3292 127),(R Z4548 u124 124)⟩,⟨⟨(R u26 (R u18 Z1299 18) 26),(R (R Z5765 u36 36) u100 100),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨(R u113 Z2533 113),Z7638,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3614,(R (R (R Z4782 u20 20) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6411 u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R Z2884 u40 40),Z3883⟩,⟨⟨(R u79 Z660 79),(R Z5236 u20 20),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2134,(R (R Z6844 u98 98) u110 110),Z2134,Z2134⟩,Z3175,(R (R Z4182 u78 78) u124 124)⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R (R Z5598 u36 36) u100 100),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2302,(R (R Z7491 u88 88) u98 98),Z2302,Z2302⟩,Z3394,(R (R Z4587 u36 36) u100 100)⟩,⟨⟨Z1371,(R (R Z5782 u36 36) u100 100),Z1371,Z1371⟩,⟨(R u49 (R u18 Z2551 18) 49),(R (R Z7693 u98 98) u110 110),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3649,(R (R Z4847 u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R Z5053 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6551 u98 98),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2965,(R Z4018 u72 72)⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5274 u20 20) u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2150,Z7095,Z2150,Z2150⟩,(R (R Z3227 u110 110) u118 118),Z4424⟩,⟨⟨Z1130,Z5651,Z1130,Z1130⟩,⟨Z2364,(R (R Z7522 u88 88) u98 98),Z2364,Z2364⟩,Z3463,(R Z4714 u124 124)⟩,⟨⟨(R u26 Z1407 26),Z5857,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2635 113),(R (R Z7766 u98 98) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3719,(R Z4885 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4894 u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z5870,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R (R Z2670 u20 20) u36 36),Z7836,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3739⟩,⟨⟨(R u65 Z449 65),(R (R (R (R Z5063 u20 20) u36 36) u78 78) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6560 u98 98),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u26 Z2978 26),(R Z4034 u72 72)⟩,⟨⟨(R u79 Z745 79),(R (R Z5296 u20 20) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2155,Z7106,Z2155,Z2155⟩,(R u63 Z3237 63),Z4454⟩,⟨⟨Z1174,(R (R Z5666 u36 36) u100 100),Z1174,Z1174⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z7529 u88 88) u98 98) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3489,Z4726⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4919 u76 76) u78 78) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1493,Z6107,Z1493,Z1493⟩,Z2755,Z3793⟩,⟨⟨(R (R (R Z509 u66 66) u76 76) u90 90),(R Z5124 u78 78),(R (R (R Z509 u66 66) u76 76) u90 90),(R (R (R Z509 u66 66) u76 76) u90 90)⟩,⟨(R Z1892 u38 38),Z6663,(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u127 Z3056 127),(R Z4098 u76 76)⟩,⟨⟨(R u15 Z767 15),Z5456,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2218,(R Z7131 u98 98),Z2218,Z2218⟩,(R u127 Z3263 127),(R Z4508 u124 124)⟩,⟨⟨(R Z1283 u90 90),(R (R Z5716 u36 36) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u49 Z2510 49),Z7583,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3572,(R (R (R (R Z4758 u36 36) u72 72) u78 78) u100 100)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R (R Z4981 u36 36) u76 76) u100 100),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u86 Z1528 86),Z6246,(R u86 Z1528 86),(R u86 Z1528 86)⟩,(R u127 Z2846 127),Z3864⟩,⟨⟨Z585,(R (R Z5185 u78 78) u124 124),Z585,Z585⟩,⟨Z2104,(R Z6795 u88 88),Z2104,Z2104⟩,(R u63 Z3128 63),(R (R (R Z4150 u36 36) u78 78) u100 100)⟩,⟨⟨Z960,Z5496,Z960,Z960⟩,⟨Z2261,Z7338,Z2261,Z2261⟩,(R u127 Z3300 127),(R (R Z4568 u36 36) u100 100)⟩,⟨⟨(R u26 (R u18 Z1306 18) 26),(R (R Z5771 u36 36) u100 100),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨(R u113 Z2540 113),(R Z7647 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3619,(R Z4807 u72 72)⟩⟩,⟨⟨⟨Z359,(R (R (R Z5018 u36 36) u76 76) u100 100),Z359,Z359⟩,⟨Z1629,Z6440,Z1629,Z1629⟩,(R u49 Z2926 49),Z3959⟩,⟨⟨Z694,(R Z5254 u20 20),Z694,Z694⟩,⟨Z2139,(R Z6876 u118 118),Z2139,Z2139⟩,Z3196,(R (R (R Z4214 u20 20) u36 36) u100 100)⟩,⟨⟨Z1037,(R (R Z5611 u36 36) u100 100),Z1037,Z1037⟩,⟨Z2340,(R Z7503 u88 88),Z2340,Z2340⟩,Z3432,Z4646⟩,⟨⟨Z1389,(R (R Z5787 u36 36) u100 100),Z1389,Z1389⟩,⟨(R u49 Z2597 49),(R (R Z7743 u98 98) u101 101),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3670,(R Z4856 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4899 u72 72) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1467,Z5979,Z1467,Z1467⟩,(R (R Z2694 u100 100) u124 124),Z3756⟩,⟨⟨Z459,(R Z5090 u78 78),Z459,Z459⟩,⟨(R Z1737 u38 38),(R Z6567 u98 98),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z3008,(R Z4046 u72 72)⟩,⟨⟨(R u79 Z750 79),Z5436,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2172,(R Z7114 u110 110),Z2172,Z2172⟩,(R u127 Z3248 127),(R Z4464 u124 124)⟩,⟨⟨(R Z1180 u88 88),(R (R Z5671 u36 36) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7553 u88 88) u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3498,(R (R Z4739 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4930 u20 20) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1497,(R Z6130 u98 98),Z1497,Z1497⟩,(R (R Z2777 u22 22) u38 38),Z3813⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5138 u36 36) u78 78) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z2001 u40 40),Z6679,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u127 Z3063 127),(R Z4108 u76 76)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5462 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2238,(R (R Z7135 u98 98) u118 118),Z2238,Z2238⟩,(R u63 Z3268 63),(R (R Z4515 u36 36) u100 100)⟩,⟨⟨(R u26 (R u18 Z1290 18) 26),(R Z5741 u124 124),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨(R u113 Z2526 113),(R Z7594 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3579,(R (R (R Z4766 u72 72) u78 78) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),(R (R (R Z4992 u36 36) u76 76) u100 100),(R (R (R Z191 u66 66) u76 76) u100 100),(R (R (R Z191 u66 66) u76 76) u100 100)⟩,⟨(R (R Z1549 u78 78) u90 90),(R Z6287 u118 118),(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,(R u127 Z2852 127),Z3874⟩,⟨⟨Z618,(R Z5191 u78 78),Z618,Z618⟩,⟨Z2110,Z6818,Z2110,Z2110⟩,(R u127 Z3153 127),(R Z4166 u78 78)⟩,⟨⟨Z967,(R Z5504 u124 124),Z967,Z967⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z7399 u88 88),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3324,(R (R Z4576 u36 36) u100 100)⟩,⟨⟨Z1361,(R (R Z5775 u36 36) u100 100),Z1361,Z1361⟩,⟨(R u49 Z2544 49),Z7655,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3635,(R Z4812 u72 72)⟩⟩,⟨⟨⟨(R Z378 u40 40),(R (R Z5040 u76 76) u124 124),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1645,Z6482,Z1645,Z1645⟩,(R u113 Z2946 113),(R (R Z3980 u72 72) u78 78)⟩,⟨⟨(R u15 Z726 15),(R Z5265 u20 20),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2143,(R Z7084 u88 88),Z2143,Z2143⟩,Z3201,(R (R Z4330 u36 36) u100 100)⟩,⟨⟨(R u86 Z1051 86),(R (R Z5616 u36 36) u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z2345 u101 101) u110 110),(R Z7511 u88 88),(R (R Z2345 u101 101) u110 110),(R (R Z2345 u101 101) u110 110)⟩,Z3445,Z4678⟩,⟨⟨Z1394,Z5843,Z1394,Z1394⟩,⟨(R u113 Z2621 113),(R (R Z7755 u98 98) u110 110),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3688,(R (R (R Z4861 u36 36) u72 72) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4903 u72 72) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1471,(R Z5991 u98 98),Z1471,Z1471⟩,Z2700,Z3761⟩,⟨⟨Z472,(R Z5096 u78 78),Z472,Z472⟩,⟨(R Z1788 u36 36),Z6591,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z3015 u90 90) u124 124),(R Z4072 u76 76)⟩,⟨⟨(R u15 Z759 15),Z5440,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2186 u98 98),(R Z7118 u98 98),(R Z2186 u98 98),(R Z2186 u98 98)⟩,(R u127 Z3252 127),(R (R Z4475 u36 36) u100 100)⟩,⟨⟨Z1202,Z5704,Z1202,Z1202⟩,⟨(R Z2476 u40 40),(R Z7560 u88 88),(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3525,(R (R Z4747 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1504,Z6146,Z1504,Z1504⟩,(R u63 Z2814 63),Z3830⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5150 u36 36) u78 78) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z2022,(R Z6692 u110 110),Z2022,Z2022⟩,Z3094,(R Z4118 u76 76)⟩,⟨⟨Z917,(R (R Z5469 u36 36) u100 100),Z917,Z917⟩,⟨Z2245,Z7162,Z2245,Z2245⟩,(R u63 Z3272 63),Z4538⟩,⟨⟨(R u26 (R u18 Z1296 18) 26),Z5751,(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨(R u113 Z2530 113),(R Z7625 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3595,(R (R (R (R Z4774 u20 20) u36 36) u72 72) u100 100)⟩⟩,⟨⟨⟨Z300,(R (R (R Z5002 u36 36) u76 76) u100 100),Z300,Z300⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6367 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2866,Z3879⟩,⟨⟨Z643,(R Z5211 u20 20),Z643,Z643⟩,⟨Z2125,Z6834,Z2125,Z2125⟩,(R u127 Z3164 127),(R Z4174 u78 78)⟩,⟨⟨Z1006,(R Z5508 u124 124),Z1006,Z1006⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z7452 u98 98),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,Z3357,(R (R (R Z4582 u36 36) u100 100) u124 124)⟩,⟨⟨Z1366,(R (R Z5779 u36 36) u100 100),Z1366,Z1366⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z7684 u110 110),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3642,(R (R Z4836 u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z5050 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1657 u88 88),(R (R Z6538 u98 98) u101 101),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u113 Z2955 113),(R Z4006 u72 72)⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5271 u20 20) u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2147,(R (R Z7091 u88 88) u110 110),Z2147,Z2147⟩,(R (R Z3224 u110 110) u118 118),Z4356⟩,⟨⟨(R u86 (R u70 Z1110 70) 86),Z5647,(R u86 (R u70 Z1110 70) 86),(R u86 (R u70 Z1110 70) 86)⟩,⟨Z2358,(R (R Z7518 u88 88) u110 110),Z2358,Z2358⟩,Z3456,(R Z4704 u124 124)⟩,⟨⟨Z1400,Z5851,Z1400,Z1400⟩,⟨(R u113 Z2632 113),(R (R Z7761 u98 98) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3704,(R (R (R Z4865 u36 36) u72 72) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z4911 u36 36) u76 76) u78 78) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1483,(R Z6015 u110 110),Z1483,Z1483⟩,(R u49 Z2719 49),Z3765⟩,⟨⟨(R u26 Z478 26),(R Z5101 u78 78),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R Z1812 u100 100),(R Z6620 u101 101),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u63 Z3025 63),(R Z4080 u76 76)⟩,⟨⟨(R u15 Z763 15),Z5451,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2198,(R Z7124 u110 110),Z2198,Z2198⟩,(R u127 Z3257 127),Z4500⟩,⟨⟨(R u26 Z1241 26),(R (R Z5712 u36 36) u100 100),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u104 Z2497 104),(R Z7568 u98 98),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3542,(R (R (R Z4751 u20 20) u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4963 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1512 26),Z6159,(R u26 Z1512 26),(R u26 Z1512 26)⟩,(R u127 Z2834 127),Z3858⟩,⟨⟨Z574,(R (R (R Z5154 u36 36) u78 78) u100 100),Z574,Z574⟩,⟨(R u104 Z2064 104),Z6708,(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z3124,(R Z4140 u78 78)⟩,⟨⟨Z948,(R Z5486 u124 124),Z948,Z948⟩,⟨Z2252,Z7166,Z2252,Z2252⟩,(R u127 Z3293 127),Z4550⟩,⟨⟨(R u26 (R u18 Z1302 18) 26),(R (R (R Z5766 u36 36) u100 100) u124 124),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨(R u113 Z2534 113),(R Z7641 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3615,(R Z4800 u72 72)⟩⟩,⟨⟨⟨(R u79 Z343 79),(R (R (R Z5014 u36 36) u76 76) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6415,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u104 Z2891 104),Z3885⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R (R (R Z5237 u20 20) u36 36) u100 100),(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨Z2135,(R (R Z6846 u98 98) u118 118),Z2135,Z2135⟩,Z3177,(R (R Z4184 u78 78) u124 124)⟩,⟨⟨(R (R Z1019 u82 82) u88 88),Z5605,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2303,(R Z7496 u88 88),Z2303,Z2303⟩,Z3395,(R (R Z4588 u36 36) u100 100)⟩,⟨⟨Z1375,(R (R Z5783 u36 36) u100 100),Z1375,Z1375⟩,⟨(R u113 Z2569 113),(R (R Z7695 u98 98) u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3661,(R (R (R Z4849 u36 36) u72 72) u100 100)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R (R Z5054 u76 76) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6552 u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2966,(R Z4022 u72 72)⟩,⟨⟨(R u15 Z741 15),(R (R (R (R Z5275 u20 20) u36 36) u100 100) u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2151,Z7096,Z2151,Z2151⟩,(R (R Z3228 u110 110) u118 118),(R (R Z4432 u36 36) u100 100)⟩,⟨⟨Z1153,(R (R Z5653 u36 36) u100 100),Z1153,Z1153⟩,⟨Z2367,(R (R Z7525 u88 88) u98 98),Z2367,Z2367⟩,Z3464,(R Z4716 u124 124)⟩,⟨⟨(R u26 Z1410 26),Z5863,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2636 113),(R Z7767 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3722,(R Z4886 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R (R Z4896 u72 72) u124 124),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z5871 u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z7839 u110 110),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3742⟩,⟨⟨(R u65 Z450 65),(R (R Z5066 u20 20) u78 78),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6562 u98 98) u118 118),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u26 Z2981 26),(R Z4036 u72 72)⟩,⟨⟨(R u79 Z747 79),(R Z5307 u20 20),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2156,Z7107,Z2156,Z2156⟩,(R u63 Z3239 63),Z4456⟩,⟨⟨(R Z1176 u88 88),(R (R Z5668 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7530 u88 88) u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3491,(R Z4730 u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4920 u76 76) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1494,Z6118,Z1494,Z1494⟩,Z2764,Z3794⟩,⟨⟨(R (R (R Z510 u66 66) u78 78) u90 90),(R (R (R Z5128 u36 36) u78 78) u100 100),(R (R (R Z510 u66 66) u78 78) u90 90),(R (R (R Z510 u66 66) u78 78) u90 90)⟩,⟨(R Z1893 u38 38),Z6664,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u127 Z3057 127),(R Z4100 u76 76)⟩,⟨⟨(R u15 Z768 15),Z5457,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2219,(R Z7132 u98 98),Z2219,Z2219⟩,(R u63 Z3265 63),Z4510⟩,⟨⟨(R Z1285 u90 90),Z5735,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u49 Z2514 49),Z7585,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3574,(R (R Z4763 u72 72) u78 78)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4987 u76 76),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1530,(R Z6255 u98 98),Z1530,Z1530⟩,(R u127 Z2847 127),Z3866⟩,⟨⟨Z586,(R Z5187 u78 78),Z586,Z586⟩,⟨Z2105,(R (R Z6796 u88 88) u98 98),Z2105,Z2105⟩,(R u63 Z3140 63),(R (R (R Z4152 u36 36) u78 78) u100 100)⟩,⟨⟨Z964,Z5499,Z964,Z964⟩,⟨(R Z2264 u36 36),Z7348,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3318,(R (R Z4570 u36 36) u100 100)⟩,⟨⟨(R u26 (R u18 Z1308 18) 26),(R (R (R Z5772 u36 36) u100 100) u124 124),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2541,(R (R Z7648 u98 98) u110 110),Z2541,Z2541⟩,Z3620,(R Z4809 u72 72)⟩⟩,⟨⟨⟨(R (R Z375 u6 6) u40 40),(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),(R (R Z375 u6 6) u40 40),(R (R Z375 u6 6) u40 40)⟩,⟨Z1630,(R Z6454 u98 98),Z1630,Z1630⟩,(R u49 Z2932 49),Z3971⟩,⟨⟨(R Z695 u6 6),(R (R (R Z5258 u20 20) u36 36) u100 100),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z2140,Z6877,Z2140,Z2140⟩,Z3197,(R (R (R Z4216 u20 20) u36 36) u100 100)⟩,⟨⟨(R (R Z1045 u17 17) u22 22),(R (R Z5613 u36 36) u100 100),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R (R Z2342 u101 101) u110 110),(R Z7507 u88 88),(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,Z3433,Z4652⟩,⟨⟨Z1390,(R (R (R Z5788 u36 36) u100 100) u124 124),Z1390,Z1390⟩,⟨(R u49 Z2598 49),(R (R (R Z7744 u98 98) u101 101) u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3680,(R (R Z4857 u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4900 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1468,Z5982,Z1468,Z1468⟩,(R (R Z2697 u100 100) u124 124),Z3758⟩,⟨⟨(R u26 Z462 26),(R Z5091 u78 78),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1765,Z6579,Z1765,Z1765⟩,(R Z3012 u124 124),(R (R Z4050 u76 76) u78 78)⟩,⟨⟨(R u79 Z751 79),Z5437,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2178,Z7115,Z2178,Z2178⟩,(R u127 Z3249 127),Z4466⟩,⟨⟨Z1190,(R Z5691 u124 124),Z1190,Z1190⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7557 u88 88) u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3500,(R (R Z4740 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4935 u20 20) u76 76) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1499,(R Z6131 u98 98),Z1499,Z1499⟩,(R (R Z2778 u22 22) u38 38),Z3817⟩,⟨⟨(R u15 Z524 15),(R Z5145 u78 78),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z2002 u40 40),Z6680,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R Z3068 u124 124),(R Z4110 u76 76)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5463,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2240,(R Z7136 u98 98),Z2240,Z2240⟩,(R u63 Z3269 63),(R (R Z4516 u36 36) u100 100)⟩,⟨⟨(R u26 Z1291 26),Z5747,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u113 Z2527 113),(R (R Z7595 u98 98) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3589,(R (R Z4767 u72 72) u78 78)⟩⟩,⟨⟨⟨(R (R (R (R Z193 u66 66) u72 72) u76 76) u100 100),(R Z4998 u76 76),(R (R (R (R Z193 u66 66) u72 72) u76 76) u100 100),(R (R (R (R Z193 u66 66) u72 72) u76 76) u100 100)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6310 u98 98),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2855,Z3875⟩,⟨⟨(R u15 Z621 15),(R (R Z5192 u78 78) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2112,(R Z6819 u98 98),Z2112,Z2112⟩,(R u127 Z3154 127),(R Z4168 u78 78)⟩,⟨⟨Z969,Z5505,Z969,Z969⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z7426 u101 101),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3326,(R (R Z4578 u36 36) u100 100)⟩,⟨⟨Z1362,(R (R Z5776 u36 36) u100 100),Z1362,Z1362⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z7680 u118 118),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3637,(R Z4827 u72 72)⟩⟩,⟨⟨⟨(R (R Z379 u6 6) u40 40),(R (R Z5045 u76 76) u124 124),(R (R Z379 u6 6) u40 40),(R (R Z379 u6 6) u40 40)⟩,⟨(R Z1653 u88 88),(R Z6494 u98 98),(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u113 Z2947 113),(R (R Z3982 u20 20) u72 72)⟩,⟨⟨(R u15 Z727 15),(R (R Z5266 u20 20) u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2144,(R (R Z7085 u88 88) u98 98),Z2144,Z2144⟩,Z3203,(R (R Z4332 u36 36) u100 100)⟩,⟨⟨(R u86 Z1053 86),(R Z5636 u124 124),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2351,(R (R Z7512 u88 88) u98 98),Z2351,Z2351⟩,Z3451,Z4690⟩,⟨⟨(R u26 Z1395 26),(R Z5845 u124 124),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u113 Z2622 113),(R (R Z7757 u98 98) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3697,(R (R (R Z4862 u36 36) u72 72) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R (R Z4904 u20 20) u76 76) u78 78),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1478,(R Z5999 u101 101),Z1478,Z1478⟩,(R u49 Z2705 49),Z3762⟩,⟨⟨(R u26 Z473 26),(R Z5098 u78 78),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R Z1789 u36 36),(R Z6595 u118 118),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R (R Z3017 u90 90) u124 124),(R Z4074 u76 76)⟩,⟨⟨(R u15 Z760 15),(R Z5441 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z2187 u98 98) u110 110),(R Z7120 u101 101),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,(R u127 Z3253 127),(R (R Z4476 u36 36) u100 100)⟩,⟨⟨(R (R Z1208 u20 20) u22 22),(R (R Z5709 u36 36) u100 100),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨Z2477,(R (R Z7561 u88 88) u110 110),Z2477,Z2477⟩,Z3536,(R (R Z4748 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4958 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1506 26),Z6147,(R u26 Z1506 26),(R u26 Z1506 26)⟩,(R u63 Z2815 63),Z3831⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5151 u36 36) u78 78) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z2029 u101 101),(R (R Z6695 u110 110) u118 118),(R Z2029 u101 101),(R Z2029 u101 101)⟩,Z3095,(R Z4120 u76 76)⟩,⟨⟨(R (R Z938 u17 17) u20 20),(R (R Z5470 u36 36) u100 100),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨Z2246,(R Z7163 u110 110),Z2246,Z2246⟩,(R u63 Z3273 63),Z4542⟩,⟨⟨(R u26 (R u18 Z1297 18) 26),(R Z5752 u124 124),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨(R u113 Z2531 113),Z7626,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3596,(R (R Z4777 u20 20) u72 72)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z5008 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6402,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2872,Z3880⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5212 u20 20) u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2130,(R Z6842 u98 98),Z2130,Z2130⟩,(R u127 Z3165 127),(R Z4176 u78 78)⟩,⟨⟨Z1016,(R (R Z5588 u36 36) u100 100),Z1016,Z1016⟩,⟨Z2295,(R Z7489 u88 88),Z2295,Z2295⟩,Z3392,(R (R (R Z4584 u36 36) u100 100) u124 124)⟩,⟨⟨Z1369,(R (R Z5780 u36 36) u100 100),Z1369,Z1369⟩,⟨(R u49 Z2549 49),(R Z7688 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3644,(R Z4837 u72 72)⟩⟩,⟨⟨⟨(R u1 Z426 1),(R Z5051 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1659,(R (R Z6539 u98 98) u101 101),Z1659,Z1659⟩,(R u113 Z2956 113),(R (R (R Z4010 u36 36) u72 72) u100 100)⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5272 u20 20) u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2148,(R (R Z7093 u88 88) u118 118),Z2148,Z2148⟩,(R Z3225 u118 118),(R Z4362 u124 124)⟩,⟨⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z5649,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2360,(R Z7519 u88 88),Z2360,Z2360⟩,Z3458,Z4710⟩,⟨⟨Z1404,Z5853,Z1404,Z1404⟩,⟨(R u113 Z2633 113),(R Z7762 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3706,(R (R (R (R Z4866 u36 36) u72 72) u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z4916 u76 76) u78 78),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1490,Z6018,Z1490,Z1490⟩,(R u113 Z2739 113),Z3767⟩,⟨⟨Z481,(R (R (R Z5117 u36 36) u78 78) u100 100),Z481,Z481⟩,⟨(R Z1813 u100 100),(R (R Z6623 u101 101) u118 118),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u63 Z3030 63),(R (R (R Z4082 u36 36) u76 76) u100 100)⟩,⟨⟨(R u15 Z764 15),(R Z5452 u124 124),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2212,Z7125,Z2212,Z2212⟩,(R u127 Z3259 127),Z4502⟩,⟨⟨Z1273,(R (R Z5713 u36 36) u100 100),Z1273,Z1273⟩,⟨(R u104 Z2498 104),Z7569,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3551,(R (R Z4753 u72 72) u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z4964 u76 76) u124 124),Z141,Z141⟩,⟨(R u26 Z1513 26),Z6160,(R u26 Z1513 26),(R u26 Z1513 26)⟩,(R u127 Z2837 127),Z3860⟩,⟨⟨Z579,(R (R (R (R Z5155 u36 36) u78 78) u100 100) u124 124),Z579,Z579⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6736,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,(R u63 Z3125 63),(R Z4142 u78 78)⟩,⟨⟨Z949,Z5490,Z949,Z949⟩,⟨Z2254,(R (R Z7168 u110 110) u118 118),Z2254,Z2254⟩,(R u127 Z3294 127),(R (R Z4558 u36 36) u100 100)⟩,⟨⟨(R u26 (R u18 Z1303 18) 26),(R (R Z5767 u36 36) u100 100),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨(R u113 Z2535 113),Z7642,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3616,(R Z4802 u72 72)⟩⟩,⟨⟨⟨(R u79 Z344 79),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1606,Z6431,Z1606,Z1606⟩,(R u104 Z2902 104),Z3886⟩,⟨⟨Z690,(R (R Z5245 u20 20) u124 124),Z690,Z690⟩,⟨Z2136,(R Z6847 u98 98),Z2136,Z2136⟩,Z3182,(R Z4186 u78 78)⟩,⟨⟨(R Z1021 u88 88),(R Z5606 u124 124),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2304,(R (R Z7499 u88 88) u118 118),Z2304,Z2304⟩,Z3397,Z4624⟩,⟨⟨Z1381,(R (R (R Z5784 u36 36) u100 100) u124 124),Z1381,Z1381⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R Z7696 u98 98),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,Z3663,(R Z4852 u72 72)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z5055 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6555 u98 98) u110 110),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u26 Z2969 26),(R Z4024 u72 72)⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5276 u20 20) u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2152,(R Z7097 u98 98),Z2152,Z2152⟩,(R (R Z3229 u110 110) u118 118),Z4440⟩,⟨⟨Z1154,(R Z5661 u124 124),Z1154,Z1154⟩,⟨(R Z2369 u38 38),(R (R Z7526 u88 88) u98 98),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3465,Z4718⟩,⟨⟨Z1413,(R Z5864 u124 124),Z1413,Z1413⟩,⟨Z2647,(R (R Z7768 u98 98) u118 118),Z2647,Z2647⟩,Z3730,(R Z4890 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18400 ok18400)
