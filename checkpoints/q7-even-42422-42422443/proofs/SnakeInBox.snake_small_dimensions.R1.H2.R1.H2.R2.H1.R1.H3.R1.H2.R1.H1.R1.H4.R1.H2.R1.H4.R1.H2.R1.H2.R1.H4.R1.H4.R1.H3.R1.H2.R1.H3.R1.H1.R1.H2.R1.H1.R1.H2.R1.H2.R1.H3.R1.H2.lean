import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s28441 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260781) (lf 57349) (lf 57349)) (node (lf 100617059360903) (lf 864790088797028396) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551710789) (lf 945860937054306354) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846332147) (lf 909820590465564714) (lf 16846332147) (lf 16846332147))) (node (node (lf 5033517067) (lf 105564055535660) (lf 5033517067) (lf 5033517067)) (node (lf 11289920813158069854226) (lf 117659824472116) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 51132995510293) (lf 1098993770618060882) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303956185305) (lf 1098986069003436100) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10182981046450943836164) (lf 1080976071694614604) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916399583387) (lf 1135019264605585484) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766813) (lf 7748515291257270468616) (lf 139103053766813) (lf 139103053766813)) (lf 8658067577)) (node (node (lf 12684861595) (lf 9150449837458353291292) (lf 12684861595) (lf 12684861595)) (node (lf 1441222253865320508) (lf 945860935041040404) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 13282196226605860044900) (lf 8560262109091584475156) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3506487))) (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 58827831877675) (lf 1135009369000722476) (lf 58827831877675) (lf 58827831877675)) (node (lf 113813078204559) (lf 945860937725395004) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434676557187077582258228) (lf 9002902918560800620594) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 13758603409) (lf 837768497676632116) (lf 13758603409) (lf 13758603409)) (node (lf 4094074901) (lf 113261912113206) (lf 4094074901) (lf 4094074901)) (node (lf 8191327264458147414166) (lf 1099005867393450088) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16846315707)) (node (node (lf 1761431) (lf 9664036880) (lf 1761431) (lf 1761431)) (node (lf 68723839311931) (lf 1080983764853276756) (lf 68723839311931) (lf 68723839311931)) (node (lf 942183) (lf 972852293551194120) (lf 942183) (lf 942183)) (lf 3162371)) (node (node (lf 10551816850932691550222) (lf 98959536521256) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1613893) (lf 860290894061338662) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 6936777503711955402790) (lf 7315742763) (lf 7315742763)) (lf 3178821))) (node (node (node (lf 1613957) (lf 1080953530431176720) (lf 1613957) (lf 1613957)) (node (lf 7315365933) (lf 1117004865827602476) (lf 7315365933) (lf 7315365933)) (node (lf 50033618231379) (lf 1004421477313478724) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147479) (lf 8560181066288524214332) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745239183) (lf 864793393975787578) (lf 11745239183) (lf 11745239183)) (node (lf 30239992635415) (lf 138551351017536) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696388745191374874) (lf 6936723444023752441864) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 139105067245757)) (node (node (lf 14563844233) (lf 927820693713305616) (lf 14563844233) (lf 14563844233)) (node (lf 68723570745373) (lf 1004400582565707784) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876069) (lf 7231889370199221420052) (lf 1876069) (lf 1876069)) (lf 3277077)) (node (node (lf 270365) (lf 864793387331960872) (lf 270365) (lf 270365)) (node (lf 98531217821735768159698950) (lf 122606687453222) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 891803992932794406) (lf 1957999) (lf 1957999)) (lf 3244369))) (node (node (node (lf 13355901063) (lf 10939105320) (lf 13355901063) (lf 13355901063)) (node (lf 12953444497) (lf 837765193840148526) (lf 12953444497) (lf 12953444497)) (node (lf 48933972369477) (lf 1004418179181199434) (lf 48933972369477) (lf 48933972369477)) (node (lf 70926621024345) (lf 9003056046445689634876) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 5570207763) (lf 13691543628) (lf 5570207763) (lf 5570207763)) (node (lf 16711688375) (lf 14630469716) (lf 16711688375) (lf 16711688375)) (node (lf 1810525) (lf 9002776794681489833992) (lf 1810525) (lf 1810525)) (lf 2105595)) (node (node (lf 12550627475) (lf 927827290380140572) (lf 12550627475) (lf 12550627475)) (node (lf 1135012671898730676) (lf 1098983321566609416) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 7986815079) (lf 846758101054357524) (lf 7986815079) (lf 7986815079)) (lf 3326247)) (node (node (lf 1315106070263595048) (lf 112155823800360) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 99740291233317385788735498) (lf 1004421475568648234) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584194665) (lf 7305757423382114566186) (lf 7584194665) (lf 7584194665)) (lf 3514795)))) (node (node (node (node (lf 90119) (lf 3482023) (lf 90119) (lf 90119)) (node (lf 1035927981061849222) (lf 981883680853491756) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7315628109) (lf 990896933328093234) (lf 7315628109) (lf 7315628109)) (node (lf 16577880243) (lf 990885383758381098) (lf 16577880243) (lf 16577880243))) (node (node (lf 1400971) (lf 112161125400620) (lf 1400971) (lf 1400971)) (node (lf 102816619585683) (lf 138550545711156) (lf 102816619585683) (lf 102816619585683)) (node (lf 48934106587207) (lf 1044953873624399960) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854497302812360920) (lf 1044946171472969802) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10182981059645553156100) (lf 1080977171206242382) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 138001260109995) (lf 9298239989218691383372) (lf 138001260109995) (lf 138001260109995)) (node (lf 138553297944732) (lf 882780301003620360) (lf 138553297944732) (lf 138553297944732)) (lf 1056889)) (node (node (lf 12684894365) (lf 10469670940) (lf 12684894365) (lf 12684894365)) (node (lf 1581245) (lf 990896931314827284) (lf 1581245) (lf 1581245)) (node (lf 13282196226605860044840) (lf 1044916484659019796) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3440955))) (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 10994736881380318609451) (lf 1116998268757737516) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1071978770998050958) (lf 1004423675799896124) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104933028083) (lf 9002983983354093436978) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 112159850840196) (lf 918833290969448500) (lf 112159850840196) (lf 112159850840196)) (node (lf 11363716799950764785684) (lf 113262180548666) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1777753) (lf 6567707497755597504520) (lf 1777753) (lf 1777753)) (lf 9298289549712696230074)) (node (node (lf 14429642887) (lf 8043591143241168617488) (lf 14429642887) (lf 14429642887)) (node (lf 33539064438813) (lf 8855419057754612645974) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925349) (lf 9003001974662858768392) (lf 1925349) (lf 1925349)) (lf 3285391)) (node (node (lf 1826977) (lf 131948911886376) (lf 1826977) (lf 1826977)) (node (lf 11953940565910645915652) (lf 1004411579695415334) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250187) (lf 7748479278952925855782) (lf 16846250187) (lf 16846250187)) (lf 3293509))) (node (node (node (lf 1543577607) (lf 85766403620892) (lf 1543577607) (lf 1543577607)) (node (lf 61026049810471) (lf 136347495596076) (lf 61026049810471) (lf 61026049810471)) (node (lf 63228026183699) (lf 107764958199876) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130791) (lf 909830486070214716) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222791) (lf 102265520816186) (lf 11745222791) (lf 11745222791)) (node (lf 11437512784544503480342) (lf 13690896460) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 138003542139091) (lf 7969741112153366380552) (lf 138003542139091) (lf 138003542139091)) (lf 141304224522429)) (node (node (lf 1777825) (lf 1080943082922999824) (lf 1777825) (lf 1777825)) (node (lf 95509714830349899516968988) (lf 882810539452432392) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 860261) (lf 6936777493816350752788) (lf 860261) (lf 860261)) (lf 3490077)) (node (node (lf 1319069) (lf 12885426216) (lf 1319069) (lf 1319069)) (node (lf 963883583311200390) (lf 1004400584847409194) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194343) (lf 8560262118987189125158) (lf 16175194343) (lf 16175194343)) (lf 3408215))) (node (node (node (lf 22541129293831) (lf 105564055535656) (lf 22541129293831) (lf 22541129293831)) (node (lf 12886327440) (lf 6863008549512073887796) (lf 12886327440) (lf 12886327440)) (node (lf 64327672045651) (lf 1044957722653294666) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872496543863466164312) (lf 909834884116725828) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10403094675) (lf 1335380) (lf 10403094675) (lf 10403094675)) (node (lf 2040001) (lf 119861129461846) (lf 2040001) (lf 2040001)) (node (lf 6241869853) (lf 9002812823478508863496) (lf 6241869853) (lf 6241869853)) (lf 2105535)) (node (node (lf 14698373275) (lf 1134992876326191132) (lf 14698373275) (lf 14698373275)) (node (lf 1135012671898681500) (lf 860280997248581652) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 6912794663) (lf 8117450179329202356244) (lf 6912794663) (lf 6912794663)) (lf 3309867)) (node (node (lf 1368103) (lf 1080977167783411752) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 1044957720505810986) (lf 129207314800843) (lf 129207314800843)) (node (lf 17248952553) (lf 8560136020396645777450) (lf 17248952553) (lf 17248952553)) (lf 3228003)))) (node (node (node (node (lf 1106053) (lf 3309941) (lf 1106053) (lf 1106053)) (node (lf 57727112241161) (lf 12214255660) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832738507) (lf 105015306715186) (lf 14832738507) (lf 14832738507)) (node (lf 9224480056519836713138) (lf 8117414167024857743410) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476885643) (lf 119857706909740) (lf 11476885643) (lf 11476885643)) (node (lf 8929043885775664726162) (lf 927840484922605620) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441748167) (lf 1098997069152944216) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615675) (lf 1044950569519480914) (lf 8389615675) (lf 8389615675))) (node (node (lf 12147990677) (lf 1135039058432458864) (lf 12147990677) (lf 12147990677)) (node (lf 9224227824150620029098) (lf 1080977167783460942) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827031) (lf 891787500258377736) (lf 1827031) (lf 1827031)) (lf 1056833)) (node (node (lf 14832345237) (lf 138548935098396) (lf 14832345237) (lf 14832345237)) (node (lf 565315) (lf 105013293449236) (lf 565315) (lf 565315)) (node (lf 1117024664621465828) (lf 6936741474914936373286) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3277117))) (node (node (node (lf 4630585349) (lf 3441023) (lf 4630585349) (lf 4630585349)) (node (lf 837765199679471754) (lf 688172) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 647185) (lf 1098983325056270396) (lf 647185) (lf 647185)) (node (lf 139104664461493) (lf 1098976173398786098) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1171471) (lf 1135006070465912884) (lf 1171471) (lf 1171471)) (node (lf 103915996995733) (lf 9298077849736501100602) (lf 103915996995733) (lf 103915996995733)) (node (lf 8120901717) (lf 7453151213295266594824) (lf 8120901717) (lf 8120901717)) (lf 68727329366109)) (node (node (lf 14563860629) (lf 105562780467216) (lf 14563860629) (lf 14563860629)) (node (lf 35738221977629) (lf 122608834625599) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925351) (lf 6272640663966070390804) (lf 1925351) (lf 1925351)) (lf 3178761)) (node (node (lf 1826971) (lf 918829986595848232) (lf 1826971) (lf 1826971)) (node (lf 1026932878448541828) (lf 1004418176765280294) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 68727060930637) (lf 846767996659007526) (lf 68727060930637) (lf 68727060930637)) (lf 3227975))) (node (node (node (lf 4765048839) (lf 864780749122306076) (lf 4765048839) (lf 4765048839)) (node (lf 11745452199) (lf 1117024657037197356) (lf 11745452199) (lf 11745452199)) (node (lf 120410953375891) (lf 1004413780866187334) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880247) (lf 8117540273311982485564) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187857) (lf 12886237248) (lf 1187857) (lf 1187857)) (node (lf 12282290327) (lf 138552156323916) (lf 12282290327) (lf 12282290327)) (node (lf 120410684874907) (lf 6567806576947399835656) (lf 120410684874907) (lf 120410684874907)) (lf 9445872513900345000124)) (node (node (lf 3959660571) (lf 9298239956233342550032) (lf 3959660571) (lf 3959660571)) (node (lf 103916399665309) (lf 945860934235734024) (lf 103916399665309) (lf 103916399665309)) (node (lf 7852564549) (lf 9002812830075578630164) (lf 7852564549) (lf 7852564549)) (lf 3490079)) (node (node (lf 1581217) (lf 13690830888) (lf 1581217) (lf 1581217)) (node (lf 1663051) (lf 1004410480452206634) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 990883184735125542) (lf 16040943791) (lf 16040943791)) (lf 3359067))) (node (node (node (lf 1188972292462395396) (lf 113260637044776) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 131954281660560) (lf 9297978767246163886132) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327135158293) (lf 1099000918181838922) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130805) (lf 9002956971651933814852) (lf 16712130805) (lf 16712130805))) (node (node (lf 14161207443) (lf 14631067738) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 136354072559706) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389369941) (lf 7748479262460251439112) (lf 8389369941) (lf 8389369941)) (lf 2056383)) (node (node (lf 33537319477269) (lf 98966515908636) (lf 33537319477269) (lf 33537319477269)) (node (lf 516151) (lf 860290892853379092) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 8560181044298291658772) (lf 15638257831) (lf 15638257831)) (lf 3506479)) (node (node (lf 30239321546759) (lf 138546787287080) (lf 30239321546759) (lf 30239321546759)) (node (lf 8634004080183119200394) (lf 1099000916034355242) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255348851) (lf 8117450191423830261802) (lf 8255348851) (lf 8255348851)) (lf 3178857)))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (node (lf 32438747504683) (lf 918836583665713196) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302214727) (lf 882810542942093372) (lf 5302214727) (lf 5302214727)) (node (lf 68727597867061) (lf 882803390747803698) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13758505099) (lf 11678277678) (lf 13758505099) (lf 13758505099)) (node (lf 4094074931) (lf 1135006070466052148) (lf 4094074931) (lf 4094074931)) (node (lf 135804116164807) (lf 122610311331932) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599019) (lf 1098997064119713880) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838921751) (lf 9664004112) (lf 5838921751) (lf 5838921751)) (node (lf 1548349) (lf 8855419053356566134862) (lf 1548349) (lf 1548349)) (node (lf 1585337443753328672) (lf 9002920909869565952008) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 17249018097)) (node (node (lf 270363) (lf 981870486714220572) (lf 270363) (lf 270363)) (node (lf 1614019) (lf 1099000914557960212) (lf 1614019) (lf 1614019)) (node (lf 136355549880550) (lf 8117333095634495160358) (lf 136355549880550) (lf 136355549880550)) (lf 3440961))) (node (node (node (lf 1122437) (lf 864780748316999696) (lf 1122437) (lf 1122437)) (node (lf 8633913991695749628042) (lf 16643981356) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583932433) (lf 1004413780731969604) (lf 7583932433) (lf 7583932433)) (node (lf 1117027414004498612) (lf 8560172059089269456956) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5301723143) (lf 981884785264377910) (lf 5301723143) (lf 5301723143)) (node (lf 16443154581) (lf 12885590080) (lf 16443154581) (lf 16443154581)) (node (lf 1794139) (lf 8559955857719852957704) (lf 1794139) (lf 1794139)) (lf 114852675792889672658419772)) (node (node (lf 10805747849) (lf 119856431841296) (lf 10805747849) (lf 10805747849)) (node (lf 68723839311901) (lf 1004393985495842824) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925283) (lf 7969741118750436147220) (lf 1925283) (lf 1925283)) (lf 3326217)) (node (node (lf 1564815) (lf 98961684070440) (lf 1564815) (lf 1564815)) (node (lf 56630687948871) (lf 1004423674323501094) (lf 56630687948871) (lf 56630687948871)) (node (lf 110016824881924623630630988) (lf 8560172046994641551398) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3195211))) (node (node (node (lf 13355786375) (lf 89620667334684) (lf 13355786375) (lf 13355786375)) (node (lf 16040452263) (lf 98967723868206) (lf 16040452263) (lf 16040452263)) (node (lf 1089988771729391762) (lf 1044957722384859206) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9150697582724241866934) (lf 8560280145480326545468) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1187977) (lf 105564055699520) (lf 1187977) (lf 1187977)) (node (lf 12953510069) (lf 131955220676686) (lf 12953510069) (lf 12953510069)) (node (lf 8191345281055680184474) (lf 7453250292487068925960) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1056887)) (node (node (lf 10537361555) (lf 85767544438812) (lf 10537361555) (lf 10537361555)) (node (lf 139101174472885) (lf 1044940126038065160) (lf 139101174472885) (lf 139101174472885)) (node (lf 15638241477) (lf 7748479269057321205780) (lf 15638241477) (lf 15638241477)) (lf 3260709)) (node (node (lf 1466531) (lf 16107044904) (lf 1466531) (lf 1466531)) (node (lf 58829174300683) (lf 1004413778987139114) (lf 58829174300683) (lf 58829174300683)) (node (lf 8855513644349823500462) (lf 6936777505910978658346) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3375457))) (node (node (node (lf 9731907717) (lf 95662008287276) (lf 9731907717) (lf 9731907717)) (node (lf 32439284424723) (lf 105565196386356) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327403610181) (lf 1004423677276291154) (lf 64327403610181) (lf 64327403610181)) (node (lf 17249018101) (lf 9002983993249698086980) (lf 17249018101) (lf 17249018101))) (node (node (lf 7748434236364146507923) (lf 16644333688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 7896134317226884448332) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369885) (lf 846751503984590856) (lf 8389369885) (lf 8389369885)) (lf 1958111)) (node (node (lf 10478164998020239958042) (lf 9150422815860589019164) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1564855) (lf 891817739512496148) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 8117513229723985657876) (lf 16577781927) (lf 16577781927)) (lf 3326259)) (node (node (lf 56628540137479) (lf 11677319212) (lf 56628540137479) (lf 56628540137479)) (node (lf 5167996997) (lf 1004410480989077554) (lf 5167996997) (lf 5167996997)) (node (lf 8255332403) (lf 7453376411968333201450) (lf 8255332403) (lf 8255332403)) (lf 3342697))))) (node (node (node (node (node (lf 90117) (lf 3342701) (lf 90117) (lf 90117)) (node (lf 819750800901554310) (lf 12080021548) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59929625469003) (lf 1004418177570586674) (lf 59929625469003) (lf 59929625469003)) (node (lf 16443662547) (lf 972870985248866346) (lf 16443662547) (lf 16443662547))) (node (node (lf 9814001136677396004875) (lf 105557613084716) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 11289920815357093109778) (lf 119858847760436) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 64327672045589) (lf 1099000918718709842) (lf 64327672045589) (lf 64327672045589)) (node (lf 17249018089) (lf 909835983628353606) (lf 17249018089) (lf 17249018089))) (node (node (lf 10182981059645553156114) (lf 1135019267223158860) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 138001394393259) (lf 8855401037858544992332) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053652125) (lf 7969876220142187741192) (lf 139103053652125) (lf 139103053652125)) (lf 8658067569)) (node (node (lf 14832345243) (lf 9298023790048298139676) (lf 14832345243) (lf 14832345243)) (node (lf 11806492703664705601568) (lf 1004418175557320724) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 108807751488355205487820840) (lf 972858890620960788) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3522871))) (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 32438747488267) (lf 12885426220) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405532717199) (lf 1004418178241675324) (lf 131405532717199) (lf 131405532717199)) (node (lf 112434528969722038816768052) (lf 909824988512075826) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13758603397) (lf 864790095440904244) (lf 13758603397) (lf 13758603397)) (node (lf 7852236853) (lf 12214501430) (lf 7852236853) (lf 7852236853)) (node (lf 9076798002144061571222) (lf 134153237332076) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16846250203)) (node (node (lf 12282159251) (lf 79170474704912) (lf 12282159251) (lf 12282159251)) (node (lf 33539064504365) (lf 1117012562409111636) (lf 33539064504365) (lf 33539064504365)) (node (lf 942187) (lf 9002983960264349253640) (lf 942187) (lf 942187)) (lf 3187075)) (node (node (lf 1319067) (lf 100059182366760) (lf 1319067) (lf 1319067)) (node (lf 11953940565911115702338) (lf 1004406082137194534) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7181262891) (lf 801732000385220646) (lf 7181262891) (lf 7181262891)) (lf 3195205))) (node (node (node (lf 13221666949) (lf 1134996725959720976) (lf 13221666949) (lf 13221666949)) (node (lf 1351139265865949226) (lf 1135019264605519916) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 63227757764691) (lf 990899682979577924) (lf 63227757764691) (lf 63227757764691)) (node (lf 8121147447) (lf 891816087560699964) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892722831) (lf 12483584058) (lf 13892722831) (lf 13892722831)) (node (lf 65424633258023) (lf 7600977398250670227520) (lf 65424633258023) (lf 65424633258023)) (node (lf 12765696388745191309338) (lf 7231871349203642138632) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 139105067049149)) (node (node (lf 1777813) (lf 9150512881256066826256) (lf 1777813) (lf 1777813)) (node (lf 95507501207548606221221916) (lf 846751500964691976) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7315726437) (lf 7969759133148945661972) (lf 7315726437) (lf 7315726437)) (lf 3293461)) (node (node (lf 4362346513) (lf 12482723880) (lf 4362346513) (lf 4362346513)) (node (lf 127008023109831) (lf 1098983323579875366) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584210991) (lf 8560199068592405823526) (lf 7584210991) (lf 7584210991)) (lf 3342673))) (node (node (node (lf 13356032135) (lf 98966985670696) (lf 13356032135) (lf 13356032135)) (node (lf 16174817455) (lf 9297996778346138517550) (lf 16174817455) (lf 16174817455)) (node (lf 64327403610195) (lf 972888583004946506) (lf 64327403610195) (lf 64327403610195)) (node (lf 113643749955258445950943320) (lf 1098981670956924988) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3422740499) (lf 13691805772) (lf 3422740499) (lf 3422740499)) (node (lf 2039991) (lf 16107044948) (lf 2039991) (lf 2039991)) (node (lf 6241869909) (lf 6936777487219280986120) (lf 6241869909) (lf 6241869909)) (lf 2105591)) (node (node (lf 14698111123) (lf 85767544471580) (lf 14698111123) (lf 14698111123)) (node (lf 9298023808194401697948) (lf 1099000913752653832) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7047274567) (lf 9002857866071852417044) (lf 7047274567) (lf 7047274567)) (lf 3424553)) (node (node (lf 1315106069726691332) (lf 981896874993221672) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 120410416455883) (lf 990896932791222314) (lf 120410416455883) (lf 120410416455883)) (node (lf 8657969261) (lf 7453331375972059414570) (lf 8657969261) (lf 8657969261)) (lf 3539297)))) (node (node (node (node (lf 155655) (lf 3424627) (lf 155655) (lf 155655)) (node (lf 8486322024707295297670) (lf 1135006070465789996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59929625468997) (lf 1004423675128807474) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846315731) (lf 1044928579286925354) (lf 16846315731) (lf 16846315731))) (node (node (lf 1663115) (lf 113260637044780) (lf 1663115) (lf 1663115)) (node (lf 133603213631667) (lf 7600977391653600460852) (lf 133603213631667) (lf 133603213631667)) (node (lf 65426915254343) (lf 1044957723592818776) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056315) (lf 1098989367538319434) (lf 2056315) (lf 2056315))) (node (node (lf 10537312403) (lf 1135020366734786638) (lf 10537312403) (lf 10537312403)) (node (lf 138001260109979) (lf 9298276018015710412876) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135028616763637916) (lf 9002893888271801679880) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 8658034753)) (node (node (lf 14832378013) (lf 119857237147676) (lf 14832378013) (lf 14832378013)) (node (lf 12953559201) (lf 1004423673115541524) (lf 12953559201) (lf 12953559201)) (node (lf 13282196226605860028456) (lf 9003056024455457079316) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3473723))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736874783114616842) (lf 1135012667535654956) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1071978770998018190) (lf 1044940129527726140) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104664576181) (lf 9003001997752602951730) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 112160656195722) (lf 927840490224205876) (lf 112160656195722) (lf 112160656195722)) (node (lf 12685058227) (lf 12482936890) (lf 12685058227) (lf 12685058227)) (node (lf 5973401685) (lf 6936642379230459625480) (lf 5973401685) (lf 5973401685)) (lf 2072701)) (node (node (lf 14429905047) (lf 100065222246416) (lf 14429905047) (lf 14429905047)) (node (lf 68723570860077) (lf 9298276037806919712880) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990885) (lf 1044909887589253128) (lf 1990885) (lf 1990885)) (lf 3293443)) (node (node (lf 1269911) (lf 136347495268392) (lf 1269911) (lf 1269911)) (node (lf 97926681115943859833552900) (lf 909832139229970470) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16846250155) (lf 7969840207837843128358) (lf 16846250155) (lf 16846250155)) (lf 3342661))) (node (node (node (lf 2617319431) (lf 810737553593761820) (lf 2617319431) (lf 2617319431)) (node (lf 11142112669538808283150) (lf 138546787287084) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102158438002440724053245970) (lf 122608700719172) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130775) (lf 7969939299124273365052) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706439) (lf 981886984287633466) (lf 13892706439) (lf 13892706439)) (node (lf 12282388647) (lf 117661435084876) (lf 12282388647) (lf 12282388647)) (node (lf 121510733439131) (lf 8117315064743311228936) (lf 121510733439131) (lf 121510733439131)) (lf 139104664395965)) (node (node (lf 1777801) (lf 1134986279256752144) (lf 1777801) (lf 1777801)) (node (lf 106115557187765) (lf 1004410478170505224) (lf 106115557187765) (lf 106115557187765)) (node (lf 7852630117) (lf 7231925398996240449556) (lf 7852630117) (lf 7852630117)) (lf 3522845)) (node (node (lf 10805813393) (lf 918839882200645672) (lf 10805813393) (lf 10805813393)) (node (lf 1035941177349128326) (lf 860290894329774122) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194319) (lf 972868786225610790) (lf 16175194319) (lf 16175194319)) (lf 3424599))) (node (node (node (lf 9740061023700435124228) (lf 1335336) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16107700398) (lf 7084369478396991160372) (lf 16107700398) (lf 16107700398)) (node (lf 51132995624981) (lf 111063493083210) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710259417176) (lf 7969939303522319876164) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 12013707411) (lf 1597524) (lf 12013707411) (lf 12013707411)) (node (lf 136352328237236) (lf 131955757547606) (lf 136352328237236) (lf 136352328237236)) (node (lf 51133398294557) (lf 7231970428395444469768) (lf 51133398294557) (lf 51133398294557)) (lf 2056439)) (node (node (lf 8043618171440365453450) (lf 6641611578635998052380) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564735) (lf 1004396185324437524) (lf 1564735) (lf 1564735)) (node (lf 16040927463) (lf 8560172037099036901396) (lf 16040927463) (lf 16040927463)) (lf 3391789)) (node (node (lf 30239724216359) (lf 1135020364117164072) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416439435) (lf 105014769844266) (lf 120410416439435) (lf 120410416439435)) (node (lf 140753663541480) (lf 846770195682263082) (lf 140753663541480) (lf 140753663541480)) (lf 3260771)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 7046766601) (lf 100061195714604) (lf 7046766601) (lf 7046766601)) (node (lf 14832738501) (lf 122607492759602) (lf 14832738501) (lf 14832738501)) (node (lf 2007157) (lf 8560136024794692288562) (lf 2007157) (lf 2007157))) (node (node (lf 13624369291) (lf 131952334995500) (lf 13624369291) (lf 13624369291)) (node (lf 8929061900174174208146) (lf 8043708256622689763380) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804250415315) (lf 1099000919121363032) (lf 135804250415315) (lf 135804250415315)) (node (lf 8255332443) (lf 9003056058540317540434) (lf 8255332443) (lf 8255332443))) (node (node (lf 12147925125) (lf 7084252365015470014480) (lf 12147925125) (lf 12147925125)) (node (lf 9224227824150620029082) (lf 1135020364117213262) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827023) (lf 9002902895471056437256) (lf 1827023) (lf 1827023)) (lf 17249050873)) (node (node (lf 121508719730837) (lf 918820091528314908) (lf 121508719730837) (lf 121508719730837)) (node (lf 581699) (lf 122605479493652) (lf 581699) (lf 581699)) (node (lf 1117024664621465828) (lf 7231889380094826070054) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3350935))) (node (node (node (lf 172037) (lf 3506559) (lf 172037) (lf 172037)) (node (lf 1053944579064422562) (lf 14362001452) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7583948817) (lf 1099000917242314812) (lf 7583948817) (lf 7583948817)) (node (lf 1135043461982863588) (lf 7453367414664683094076) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3154255887) (lf 837769597188259894) (lf 3154255887) (lf 3154255887)) (node (lf 134702322573461) (lf 927843783457488954) (lf 134702322573461) (lf 134702322573461)) (node (lf 1549304248486510676) (lf 7748299118475156291592) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 68727329366077)) (node (node (lf 1237129) (lf 112159850332176) (lf 1237129) (lf 1237129)) (node (lf 68723839311925) (lf 860268901815189512) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990887) (lf 6936723450620822208532) (lf 1990887) (lf 1990887)) (lf 3211529)) (node (node (lf 1237135) (lf 819754091852234792) (lf 1237135) (lf 1237135)) (node (lf 125357547602052) (lf 972882534013272102) (lf 125357547602052) (lf 125357547602052)) (node (lf 68727060930605) (lf 9002857875967457067046) (lf 68727060930605) (lf 68727060930605)) (lf 3293511))) (node (node (node (lf 9597689991) (lf 10940022812) (lf 9597689991) (lf 9597689991)) (node (lf 11745452175) (lf 1135043453861691436) (lf 11745452175) (lf 11745452175)) (node (lf 133605092909203) (lf 1004418178912763974) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781975) (lf 8560262131081817030716) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187983) (lf 13087801408) (lf 1187983) (lf 1187983)) (node (lf 16577388711) (lf 13825114190) (lf 16577388711) (lf 16577388711)) (node (lf 138003407855771) (lf 6936741458422261956616) (lf 138003407855771) (lf 138003407855771)) (lf 1153060609606779068)) (node (node (lf 6107144219) (lf 810733698323644444) (lf 6107144219) (lf 6107144219)) (node (lf 139100906021045) (lf 1004418174752014344) (lf 139100906021045) (lf 139100906021045)) (node (lf 958565) (lf 7231970434992514236436) (lf 958565) (lf 958565)) (lf 3178789)) (node (node (lf 12953329809) (lf 13825065000) (lf 12953329809) (lf 12953329809)) (node (lf 58829040082955) (lf 891817740988891178) (lf 58829040082955) (lf 58829040082955)) (node (lf 16040911055) (lf 1044926380263669798) (lf 16040911055) (lf 16040911055)) (lf 3391835))) (node (node (node (lf 1188972292932182022) (lf 119857706909736) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 16107700368) (lf 102266661453876) (lf 16107700368) (lf 16107700368)) (node (lf 51133264076869) (lf 972892981051457618) (lf 51133264076869) (lf 51133264076869)) (node (lf 136905775456473) (lf 8117540277710028996676) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013756563) (lf 14631329882) (lf 12013756563) (lf 12013756563)) (node (lf 67623924949035) (lf 138553095848026) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241820701) (lf 7969840191345168711688) (lf 6241820701) (lf 6241820701)) (lf 2023663)) (node (node (lf 51131384569877) (lf 8043591149838238384156) (lf 51131384569877) (lf 51131384569877)) (node (lf 516143) (lf 1004406080929234964) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 9002902902068126203924) (lf 16040911047) (lf 16040911047)) (lf 3162419)) (node (node (lf 56628540153895) (lf 1117010363385823272) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634058123378647646346) (lf 860290894866645042) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7852679251) (lf 8560172049193664806954) (lf 7852679251) (lf 7852679251)) (lf 3211625)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 25841543503883) (lf 102260219002924) (lf 25841543503883) (lf 25841543503883)) (node (lf 5302214671) (lf 1004410481660166204) (lf 5302214671) (lf 5302214671)) (node (lf 66528305913909) (lf 9002893911361545863218) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13758603403) (lf 13087653934) (lf 13758603403) (lf 13758603403)) (node (lf 3557187605) (lf 9298140896832749518900) (lf 3557187605) (lf 3557187605)) (node (lf 118211661586583) (lf 1098999268176199772) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599003) (lf 1044956067077619804) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237139) (lf 927820693310341136) (lf 1237139) (lf 1237139)) (node (lf 35738222026805) (lf 9298140911126400680014) (lf 35738222026805) (lf 35738222026805)) (node (lf 843877) (lf 945830695786921992) (lf 843877) (lf 843877)) (lf 17249018049)) (node (node (lf 270359) (lf 1134992876326518812) (lf 270359) (lf 270359)) (node (lf 1630403) (lf 860280998456541222) (lf 1630403) (lf 1630403)) (node (lf 136355549880548) (lf 8560054953404329705510) (lf 136355549880548) (lf 136355549880548)) (lf 3506497))) (node (node (node (lf 10000343173) (lf 10939924496) (lf 10000343173) (lf 10000343173)) (node (lf 4094009387) (lf 16912449580) (lf 4094009387) (lf 4094009387)) (node (lf 925713) (lf 945863686705791044) (lf 925713) (lf 925713)) (node (lf 1135041812513980596) (lf 882808888305942588) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5301985295) (lf 1080963977066709046) (lf 5301985295) (lf 5301985295)) (node (lf 134702859460757) (lf 119859653066816) (lf 134702859460757) (lf 134702859460757)) (node (lf 51133398278219) (lf 666607518889443336) (lf 51133398278219) (lf 51133398278219)) (lf 114852675792889672658288700)) (node (node (lf 1319061) (lf 131951059927056) (lf 1319061) (lf 1319061)) (node (lf 33538661785629) (lf 860280996443275272) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990851) (lf 747678909252026388) (lf 1990851) (lf 1990851)) (lf 3457291)) (node (node (lf 8191210140627507527822) (lf 963869282075574312) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736550504854511682) (lf 1044940128051331110) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 110016824881924623630630956) (lf 882796793678037030) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3293515))) (node (node (node (lf 11208351879) (lf 981874339434151964) (lf 11208351879) (lf 11208351879)) (node (lf 16040452239) (lf 810743596075876398) (lf 16040452239) (lf 16040452239)) (node (lf 1089990970752647314) (lf 108858899480639) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2039929) (lf 990895279363031100) (lf 2039929) (lf 2039929))) (node (node (lf 1319057) (lf 981890282822516800) (lf 1319057) (lf 1319057)) (node (lf 1499317) (lf 136353267253326) (lf 1499317) (lf 1499317)) (node (lf 9224371956933029675162) (lf 8117333079141820743688) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1007735)) (node (node (lf 10537361547) (lf 1134992876326158364) (lf 10537361547) (lf 10537361547)) (node (lf 139101174472861) (lf 1044957718224109576) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443547845) (lf 7969840197942238478356) (lf 16443547845) (lf 16443547845)) (lf 3309861)) (node (node (lf 3557138473) (lf 16643981352) (lf 3557138473) (lf 3557138473)) (node (lf 99740291233317385855918146) (lf 945860936517435434) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1974385) (lf 7231925411090868355114) (lf 1974385) (lf 1974385)) (lf 3408225))) (node (node (node (lf 79174032212100) (lf 98966985670700) (lf 79174032212100) (lf 79174032212100)) (node (lf 63225878470707) (lf 864790090139303988) (lf 63225878470707) (lf 63225878470707)) (node (lf 48933972254741) (lf 1044957723190165586) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905641238745) (lf 9003002007648207601732) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1220629) (lf 16644595832) (lf 1220629) (lf 1220629)) (node (lf 103916399648939) (lf 8855365009061525962828) (lf 103916399648939) (lf 103916399648939)) (node (lf 51132995575837) (lf 9002857859474782650376) (lf 51132995575837) (lf 51132995575837)) (lf 1958079)) (node (node (lf 10478164998020038606868) (lf 105563585773596) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564847) (lf 1004411578487455764) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 8560235087493820203028) (lf 15503777959) (lf 15503777959)) (lf 3375413)) (node (node (lf 10846928735012546469894) (lf 95663149137964) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 6241755211) (lf 1004411580500721714) (lf 6241755211) (lf 6241755211)) (node (lf 7718199347) (lf 8560181056392919564330) (lf 7718199347) (lf 7718199347)) (lf 3178861))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 1035927981531652258) (lf 98961684070444) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6241755205) (lf 972882534818578482) (lf 6241755205) (lf 6241755205)) (node (lf 16443662515) (lf 9002983978956046925866) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171595) (lf 1335340) (lf 1171595) (lf 1171595)) (node (lf 11289920815357227327506) (lf 131953475846196) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 64327135043605) (lf 990910678095855704) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249018073) (lf 990900776921169990) (lf 17249018073) (lf 17249018073))) (node (node (lf 10182981059645083369476) (lf 113260637093966) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 138001394393243) (lf 9298140910026889052236) (lf 138001394393243) (lf 138001394393243)) (node (lf 138553297944780) (lf 8117450172732132589576) (lf 138553297944780) (lf 138553297944780)) (lf 1056893)) (node (node (lf 121508719730843) (lf 112160655638556) (lf 121508719730843) (lf 121508719730843)) (node (lf 11806492703664705601568) (lf 972882532805312532) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282160193960349040680) (lf 9002983966861419020308) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3359035))) (node (node (node (lf 1597579) (lf 3375485) (lf 1597579) (lf 1597579)) (node (lf 58827831894059) (lf 105558753935404) (lf 58827831894059) (lf 58827831894059)) (node (lf 1071978770998051014) (lf 972882535489667132) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 112434676543674628493180980) (lf 9002920932959310135346) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 85771571773572) (lf 12080930868) (lf 85771571773572) (lf 85771571773572)) (node (lf 64325524299797) (lf 105565599039546) (lf 64325524299797) (lf 64325524299797)) (node (lf 9076798002144061472918) (lf 134155384815724) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16846250171)) (node (node (lf 14429642899) (lf 98965710602256) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504349) (lf 1135026961187029076) (lf 33539064504349) (lf 33539064504349)) (node (lf 13060808272824844976194) (lf 8560280116893024223240) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3219847)) (node (node (lf 1319055) (lf 102258474057768) (lf 1319055) (lf 1319055)) (node (lf 11953868503918561476612) (lf 882810541465698342) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040943819) (lf 9002812839971183280166) (lf 16040943819) (lf 16040943819)) (lf 3227973))) (node (node (node (lf 1105927) (lf 89620666974236) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 113255335444524) (lf 1433647) (lf 1433647)) (node (lf 63228026216531) (lf 1004423676336767044) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986667575) (lf 8117477222917199183932) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222795) (lf 918836589504331834) (lf 11745222795) (lf 11745222795)) (node (lf 11437512784544503578662) (lf 1135012667535818816) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12765696388194831515674) (lf 7305658325498614562824) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 141304224719069)) (node (node (lf 1319049) (lf 9298086833846011674640) (lf 1319049) (lf 1319049)) (node (lf 95509714830349899919687724) (lf 860290892048072712) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 7852597349) (lf 765693307761541140) (lf 7852597349) (lf 7852597349)) (lf 3326229)) (node (node (lf 270353) (lf 102260219002920) (lf 270353) (lf 270353)) (node (lf 118211393151111) (lf 1099000915765919782) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449731119) (lf 909818391442309158) (lf 7449731119) (lf 7449731119)) (lf 3162451))) (node (node (node (lf 7305658333200028598407) (lf 100066497314856) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16174669969) (lf 864786791604420654) (lf 16174669969) (lf 16174669969)) (node (lf 48933972369429) (lf 1004421477716131914) (lf 48933972369429) (lf 48933972369429)) (node (lf 13872528070710259515496) (lf 891820485607211076) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5570453523) (lf 13825761358) (lf 5570453523) (lf 5570453523)) (node (lf 1581237) (lf 16643981396) (lf 1581237) (lf 1581237)) (node (lf 6241869901) (lf 7231925392399170682888) (lf 6241869901) (lf 6241869901)) (lf 2105583)) (node (node (lf 12550627467) (lf 981870486713892892) (lf 12550627467) (lf 12550627467)) (node (lf 1135012671898730652) (lf 860278798225293332) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047274535) (lf 7748515297854340235284) (lf 7047274535) (lf 7047274535)) (lf 3522857)) (node (node (lf 1315106070263562244) (lf 1080976068271767592) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 113813212455051) (lf 1004423674591936554) (lf 113813212455051) (lf 113813212455051)) (node (lf 13577380161132323242088) (lf 7969840210036866383914) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3162467)))) (node (node (node (node (lf 155659) (lf 3178869) (lf 155659) (lf 155659)) (node (lf 2751782921) (lf 837769590141796396) (lf 2751782921) (lf 2751782921)) (node (lf 121509793849541) (lf 1044940128856637490) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846315699) (lf 9003056036550084984874) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476787339) (lf 10939433004) (lf 11476787339) (lf 11476787339)) (node (lf 6863008549520194945170) (lf 918833285667848244) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12618104419557713788950) (lf 118760074477656) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8389615731) (lf 9002984000946279481426) (lf 8389615731) (lf 8389615731))) (node (node (lf 12147925139) (lf 119857706909780) (lf 12147925139) (lf 12147925139)) (node (lf 138001260044443) (lf 963883575726997582) (lf 138001260044443) (lf 138001260044443)) (node (lf 138553297830044) (lf 7453376393276635529224) (lf 138553297830044) (lf 138553297830044)) (lf 1056881)) (node (node (lf 121508719763613) (lf 131951865233436) (lf 121508719763613) (lf 121508719763613)) (node (lf 1581217) (lf 1044940126843371540) (lf 1581217) (lf 1581217)) (node (lf 136905372803303) (lf 1098959680724369428) (lf 136905372803303) (lf 136905372803303)) (lf 3506491))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 10994736881380184383498) (lf 13690830892) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 647245) (lf 1044957721713770556) (lf 647245) (lf 647245)) (node (lf 139104933028069) (lf 1044932977333436466) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 112160656146564) (lf 1080962877555081268) (lf 112160656146564) (lf 112160656146564)) (node (lf 12148170901) (lf 136351925076026) (lf 12148170901) (lf 12148170901)) (node (lf 66526426882133) (lf 7231790284410349322248) (lf 66526426882133) (lf 66526426882133)) (lf 68727732019261)) (node (node (lf 10134659209) (lf 102264245534736) (lf 10134659209) (lf 10134659209)) (node (lf 68723570860061) (lf 122606687084582) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 9003056017858387312648) (lf 1876163) (lf 1876163)) (lf 3318163)) (node (node (lf 1269903) (lf 138546786959400) (lf 1269903) (lf 1269903)) (node (lf 125358017388738) (lf 1004413778718703654) (lf 125358017388738) (lf 125358017388738)) (node (lf 15772246187) (lf 8117414160427787976742) (lf 15772246187) (lf 15772246187)) (lf 3162439))) (node (node (node (lf 4764803079) (lf 819744752848519196) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594852366) (lf 1117012562409111596) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020455122562727954) (lf 1098986074036666436) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130743) (lf 8560235109484052758588) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892968591) (lf 1080966176089964602) (lf 13892968591) (lf 13892968591)) (node (lf 12282388631) (lf 131955086458956) (lf 12282388631) (lf 12282388631)) (node (lf 121510733373595) (lf 8560036922513145774088) (lf 121510733373595) (lf 121510733373595)) (lf 1153060609606975708)) (node (node (lf 972865490509791368) (lf 9298140877041540218896) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 106115557187741) (lf 1004411577682149384) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315693637) (lf 7969795161945964691476) (lf 7315693637) (lf 7315693637)) (lf 3440927)) (node (node (lf 12953329821) (lf 105558753935400) (lf 12953329821) (lf 12953329821)) (node (lf 1035945575395639430) (lf 1004406082405629994) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194287) (lf 9002983976757023670310) (lf 16175194287) (lf 16175194287)) (lf 3490135))) (node (node (node (lf 1188959098322862084) (lf 1597480) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16107552912) (lf 100067638165556) (lf 16107552912) (lf 16107552912)) (node (lf 64327135158341) (lf 122609103372362) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710125199448) (lf 8117513256112264724548) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 14161191059) (lf 14362632278) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 136353804124246) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 7305757404690416893960) (lf 68725718605853) (lf 68725718605853)) (lf 2056431)) (node (node (lf 1286173) (lf 95667980976156) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 860285395295158292) (lf 532543) (lf 532543)) (node (lf 16577798375) (lf 882786898073387028) (lf 16577798375) (lf 16577798375)) (lf 3359023)) (node (node (lf 25841275035655) (lf 119852807913512) (lf 25841275035655) (lf 25841275035655)) (node (lf 8634058124478226456770) (lf 122606955888682) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1990771) (lf 7305793452179133595690) (lf 1990771) (lf 1990771)) (lf 3309923)))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (node (lf 1333122667058085896) (lf 864793387331960876) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 120960038027460) (lf 1098983324385181746) (lf 120960038027460) (lf 120960038027460)) (node (lf 66528306159669) (lf 846774593728774194) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 13624500363) (lf 136350381572140) (lf 13624500363) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 963869282075836468) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804250415303) (lf 1044956072647655516) (lf 135804250415303) (lf 135804250415303)) (node (lf 8255135803) (lf 9003002018643323879512) (lf 8255135803) (lf 8255135803))) (node (node (lf 810733704834072708) (lf 85771570872336) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9224227824150619963546) (lf 8043744299713359953998) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 761945) (lf 8560199052099731406856) (lf 761945) (lf 761945)) (lf 17249050865)) (node (node (lf 14832607389) (lf 8043699236229295472668) (lf 14832607389) (lf 14832607389)) (node (lf 614467) (lf 1098959680724000788) (lf 614467) (lf 614467)) (node (lf 131957033582820) (lf 7305676356389798494246) (lf 131957033582820) (lf 131957033582820)) (lf 3375425))) (node (node (node (lf 4630683653) (lf 3539327) (lf 4630683653) (lf 4630683653)) (node (lf 1053937981793255562) (lf 14630469676) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 925773) (lf 891820491177246788) (lf 925773) (lf 925773)) (node (lf 9298276040563618513076) (lf 7969876248729490063420) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3154239499) (lf 864791194952532022) (lf 3154239499) (lf 3154239499)) (node (lf 12685058197) (lf 112163071557696) (lf 12685058197) (lf 12685058197)) (node (lf 16711885015) (lf 7969660047360073564168) (lf 16711885015) (lf 16711885015)) (lf 68727329235005)) (node (node (lf 14563860617) (lf 113259361976336) (lf 14563860617) (lf 14563860617)) (node (lf 35738221912093) (lf 1004384089891045384) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892515) (lf 7231871355800711905300) (lf 1892515) (lf 1892515)) (lf 3227913)) (node (node (lf 1564823) (lf 837768490630152232) (lf 1564823) (lf 1564823)) (node (lf 1026932878448541828) (lf 1004421475300212774) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129722466349) (lf 7748515307749944885286) (lf 62129722466349) (lf 62129722466349)) (lf 3342663))) (node (node (node (lf 10134560903) (lf 13087506460) (lf 10134560903) (lf 10134560903)) (node (lf 16040452267) (lf 6715425586424339398702) (lf 16040452267) (lf 16040452267)) (node (lf 1089990970954113218) (lf 1004421477447696454) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781943) (lf 972880880853516348) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956873) (lf 918839888039215168) (lf 9731956873) (lf 9731956873)) (node (lf 16577388695) (lf 117661569302606) (lf 16577388695) (lf 16577388695)) (node (lf 138003407790235) (lf 7231889363602151653384) (lf 138003407790235) (lf 138003407790235)) (lf 1139548161054572732)) (node (node (lf 3959644179) (lf 864776894657396764) (lf 3959644179) (lf 3959644179)) (node (lf 139100906021021) (lf 1004421473286946824) (lf 139100906021021) (lf 139100906021021)) (node (lf 827461) (lf 7305757411287486660628) (lf 827461) (lf 827461)) (lf 3195173)) (node (node (lf 1368227) (lf 688168) (lf 1368227) (lf 1368227)) (node (lf 58829979639883) (lf 1004411579963850794) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911023) (lf 9003056034351061729318) (lf 16040911023) (lf 16040911023)) (lf 3490139))) (node (node (node (lf 1188972292932182020) (lf 131952334995496) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 1466419) (lf 837768492375031860) (lf 1466419) (lf 1466419)) (node (lf 64327672078421) (lf 1004421478253002834) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712130793) (lf 8560262135479863541828) (lf 16712130793) (lf 16712130793))) (node (node (lf 14161240211) (lf 16107462768) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665770) (lf 136355548954736) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389369933) (lf 8117414143935113560072) (lf 8389369933) (lf 8389369933)) (lf 2023647)) (node (node (lf 10478020867438799962132) (lf 100066027552796) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1581247) (lf 882810540257738772) (lf 1581247) (lf 1581247)) (node (lf 16040911015) (lf 9002920916466635718676) (lf 16040911015) (lf 16040911015)) (lf 3277107)) (node (node (lf 30239724199943) (lf 1135043453861691432) (lf 30239724199943) (lf 30239724199943)) (node (lf 8634058124478159274122) (lf 1004406082942500914) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 882798992701292586) (lf 7852679219) (lf 7852679219)) (lf 3228009)))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (node (lf 58827026571307) (lf 981886979388424236) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731143) (lf 1004411581171810364) (lf 7449731143) (lf 7449731143)) (node (lf 68727329169461) (lf 8560181060790966075442) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10537279621) (lf 95663149309998) (lf 10537279621) (lf 10537279621)) (node (lf 7852171315) (lf 837769591886659638) (lf 7852171315) (lf 7852171315)) (node (lf 135804116066455) (lf 1099000919389798492) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980598971) (lf 9003056064037875679324) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237127) (lf 981863889644093456) (lf 1237127) (lf 1237127)) (node (lf 35738222026797) (lf 9150666037728258162766) (lf 35738222026797) (lf 35738222026797)) (node (lf 942181) (lf 9002956938666584981512) (lf 942181) (lf 942181)) (lf 17248952513)) (node (node (lf 221207) (lf 9298140883638609985564) (lf 221207) (lf 221207)) (node (lf 1663171) (lf 860285396503117862) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 765703203366191142) (lf 1925227) (lf 1925227)) (lf 3522881))) (node (node (node (lf 13221568645) (lf 13087408144) (lf 13221568645) (lf 13221568645)) (node (lf 7315234859) (lf 112155823800364) (lf 7315234859) (lf 7315234859)) (node (lf 1513271052682756112) (lf 1004418178778546244) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 1135043461982748852) (lf 9002893916859104002108) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 9731956875) (lf 1116992774085738550) (lf 9731956875) (lf 9731956875)) (node (lf 1098981675319574676) (lf 131954281152576) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 67626206978123) (lf 9002677715489687502856) (lf 67626206978123) (lf 67626206978123)) (lf 114852675792889672121417788)) (node (node (lf 14563942549) (lf 136349106503696) (lf 14563942549) (lf 14563942549)) (node (lf 68723570810925) (lf 1004396184519131144) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990819) (lf 9002758786880050085908) (lf 1990819) (lf 1990819)) (lf 3178773)) (node (node (lf 2214830097) (lf 1135006070465789992) (lf 2214830097) (lf 2214830097)) (node (lf 12027736546106338197510) (lf 1044957720237375526) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 110016382146554406048989228) (lf 9002893904764476096550) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3178833))) (node (node (node (lf 13355835527) (lf 1080953531236483100) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971407) (lf 9297969756748374245422) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929206034056095482002) (lf 122608834936902) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440295513) (lf 9003002003250161090620) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1204243) (lf 1080969474624847936) (lf 1204243) (lf 1204243)) (node (lf 16711606453) (lf 138552290541646) (lf 16711606453) (lf 16711606453)) (node (lf 9224371956933029609626) (lf 8560054936911655288840) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1007727)) (node (node (lf 12550643867) (lf 864776894657429532) (lf 12550643867) (lf 12550643867)) (node (lf 139100905971869) (lf 105012488142856) (lf 139100905971869) (lf 139100905971869)) (node (lf 134155989721284) (lf 8117414150532183326740) (lf 134155989721284) (lf 134155989721284)) (lf 3326245)) (node (node (lf 3020234757) (lf 16912449576) (lf 3020234757) (lf 3020234757)) (node (lf 99740291179273090748661770) (lf 1004418177033715754) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856946281) (lf 9002812842170206535722) (lf 62129856946281) (lf 62129856946281)) (lf 3440993))) (node (node (node (lf 1138699) (lf 100066497314860) (lf 1138699) (lf 1138699)) (node (lf 11289668611578937106450) (lf 113261777895476) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 64327403610133) (lf 115461539594322) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712114409) (lf 1044942872938086468) (lf 16712114409) (lf 16712114409))) (node (node (lf 46732801187861) (lf 927853684363739212) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916399648923) (lf 9150512914241415659596) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766861) (lf 7305793433487435923464) (lf 139103053766861) (lf 139103053766861)) (lf 9445859000902036996286)) (node (node (lf 10478164998020239958036) (lf 864776895999770652) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1581121) (lf 909832138022010900) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 9002956945263654748180) (lf 1908841) (lf 1908841)) (lf 3359031)) (node (node (lf 10847144907794660253702) (lf 819754091852234796) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7315497035) (lf 909832140035276850) (lf 7315497035) (lf 7315497035)) (node (lf 111830139851395719213236274) (lf 891806191956049962) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3195245))))) (node (node (node (node (node (lf 548869) (lf 3408241) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 963869282075574316) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7315497029) (lf 1004421476105519154) (lf 7315497029) (lf 7315497029)) (node (lf 16577880275) (lf 8560280135584721895466) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269899) (lf 1597484) (lf 1269899) (lf 1269899)) (node (lf 102816485367955) (lf 136351522422836) (lf 102816485367955) (lf 102816485367955)) (node (lf 1761367) (lf 1004423677678944344) (lf 1761367) (lf 1761367)) (node (lf 16712016089) (lf 1044943972449714246) (lf 16712016089) (lf 16712016089))) (node (node (lf 83418980840616371454885892) (lf 981897979403911246) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 102816351084699) (lf 9150666036628746534988) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510666272924) (lf 8560172030501967134728) (lf 121510666272924) (lf 121510666272924)) (lf 8658067521)) (node (node (lf 10805813397) (lf 113260167282716) (lf 10805813397) (lf 10805813397)) (node (lf 1441222253865320480) (lf 1004421474092253204) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 13282196222757368004648) (lf 9003001981259928535060) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3391803))) (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (node (lf 10994520702001000833034) (lf 981890277923356716) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 999912930287337614) (lf 1004421476776607804) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 112434676557187076642734132) (lf 9002956961756329164850) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 918820095555354756) (lf 13087703092) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 7852171285) (lf 9150449853951027707962) (lf 7852171285) (lf 7852171285)) (node (lf 9076798001593970114710) (lf 6272559592575707807752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16846119099)) (node (node (lf 12282159239) (lf 810727103401459728) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860085) (lf 1135043453861691476) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892581) (lf 990866692060708872) (lf 1892581) (lf 1892581)) (lf 3252619)) (node (node (lf 1564833) (lf 360488) (lf 1564833) (lf 1564833)) (node (lf 11953940561512599404548) (lf 1004410480183771174) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040943787) (lf 7231970444888118886438) (lf 16040943787) (lf 16040943787)) (lf 3260741))) (node (node (node (lf 1006706695) (lf 89620667007004) (lf 1006706695) (lf 1006706695)) (node (lf 25841409253391) (lf 981897974504865836) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033618214931) (lf 1044957722250641476) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130803) (lf 8560199080687033729084) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892706443) (lf 927843788759089210) (lf 13892706443) (lf 13892706443)) (node (lf 11437512784544503578646) (lf 113263388508236) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510733439179) (lf 7453232278088559411208) (lf 121510733439179) (lf 121510733439179)) (lf 141304224719037)) (node (node (lf 14563942537) (lf 981863889644453904) (lf 14563942537) (lf 14563942537)) (node (lf 95509714816837451367415836) (lf 1004406080123928584) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7047258181) (lf 9002776801278559600660) (lf 7047258181) (lf 7047258181)) (lf 3391773)) (node (node (lf 532513) (lf 1135009369000722472) (lf 532513) (lf 532513)) (node (lf 1035945575865442498) (lf 860285396771553322) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175194347) (lf 9002956955159259398182) (lf 16175194347) (lf 16175194347)) (lf 3277139))) (node (node (node (lf 1122313) (lf 102265520603176) (lf 1122313) (lf 1122313)) (node (lf 16174817425) (lf 112161863598126) (lf 16174817425) (lf 16174817425)) (node (lf 51132995625029) (lf 1004423676739420234) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259515480) (lf 8560199085085080240196) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 10134659219) (lf 13826023502) (lf 10134659219) (lf 10134659219)) (node (lf 2039989) (lf 16912449620) (lf 2039989) (lf 2039989)) (node (lf 8389369947) (lf 801715507710803976) (lf 8389369947) (lf 8389369947)) (lf 2105567)) (node (node (lf 14698111115) (lf 1116978477548273692) (lf 14698111115) (lf 14698111115)) (node (lf 1135011022429913244) (lf 1004393986301149204) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7986798663) (lf 7969876226739257507860) (lf 7986798663) (lf 7986798663)) (lf 3162411)) (node (node (lf 1315106070263595012) (lf 981897974504865832) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 120410282221707) (lf 1044940128319766570) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194345) (lf 8117414162626811232298) (lf 16175194345) (lf 16175194345)) (lf 3195235)))) (node (node (node (node (lf 9518817189505810874372) (lf 3277173) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 7046766631) (lf 864791188308672556) (lf 7046766631) (lf 7046766631)) (node (lf 13758980293) (lf 1044957721042681906) (lf 13758980293) (lf 13758980293)) (node (lf 16309182643) (lf 7969840214434912895026) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624270987) (lf 117658683621420) (lf 13624270987) (lf 13624270987)) (node (lf 8929061901273753084066) (lf 8043699249423435006004) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12618104419557713690646) (lf 122610042896472) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8389615707) (lf 9003002015344788996178) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537312389) (lf 1080983768276009050) (lf 10537312389) (lf 10537312389)) (node (lf 7010609527555859234970) (lf 981897974504915022) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827035) (lf 8560181037701221892104) (lf 1827035) (lf 1827035)) (lf 8657969217)) (node (node (lf 12684861589) (lf 136349911810076) (lf 12684861589) (lf 12684861589)) (node (lf 2105537) (lf 1044957719029415956) (lf 2105537) (lf 2105537)) (node (lf 136905372803301) (lf 6567806593440074252326) (lf 136905372803301) (lf 136905372803301)) (lf 3522875))) (node (node (node (lf 73733) (lf 3383707) (lf 73733) (lf 73733)) (node (lf 102816082649227) (lf 13825065004) (lf 102816082649227) (lf 102816082649227)) (node (lf 925775) (lf 105015977803836) (lf 925775) (lf 925775)) (node (lf 139104933028021) (lf 9003056040948131495986) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 112160656195716) (lf 1135006073083625524) (lf 112160656195716) (lf 112160656195716)) (node (lf 16443154611) (lf 138550948364346) (lf 16443154611) (lf 16443154611)) (node (lf 8120901719) (lf 7305577260705321746440) (lf 8120901719) (lf 8120901719)) (lf 68727731888189)) (node (node (lf 1237141) (lf 837748701165731856) (lf 1237141) (lf 1237141)) (node (lf 35738221977645) (lf 122607492390962) (lf 35738221977645) (lf 35738221977645)) (node (lf 1876131) (lf 1098953083654602760) (lf 1876131) (lf 1876131)) (lf 3350935)) (node (node (lf 1564827) (lf 11677319208) (lf 1564827) (lf 1564827)) (node (lf 112163408068740) (lf 945860936248999974) (lf 112163408068740) (lf 112163408068740)) (node (lf 1126030764498567338) (lf 8560136018197622521894) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3211591))) (node (node (node (lf 4764917767) (lf 837759151358033948) (lf 4764917767) (lf 4764917767)) (node (lf 11142328850567594819598) (lf 1135026961187029036) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133605361377491) (lf 1099000917779185732) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880279) (lf 9002956967253887303740) (lf 16577880279) (lf 16577880279))) (node (node (lf 7600842263877932630150) (lf 1135009371618508858) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16577388723) (lf 136353133035596) (lf 16577388723) (lf 16577388723)) (node (lf 138003407855819) (lf 747672312182259720) (lf 138003407855819) (lf 138003407855819)) (lf 1153060609606975676)) (node (node (lf 1269787) (lf 9150666003643397701648) (lf 1269787) (lf 1269787)) (node (lf 139101174472891) (lf 1004413776705437704) (lf 139101174472891) (lf 139101174472891)) (node (lf 893029) (lf 8560090972305744085012) (lf 893029) (lf 893029)) (lf 3473695)) (node (node (lf 1319057) (lf 1135012667535654952) (lf 1319057) (lf 1319057)) (node (lf 8486466157489704943750) (lf 882810541734133802) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943823) (lf 8560280133385698639910) (lf 16040943823) (lf 16040943823)) (lf 3277145))) (node (node (node (lf 9740061023700435124228) (lf 112161125400616) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 131954281660560) (lf 819754093865517108) (lf 131954281660560) (lf 131954281660560)) (node (lf 46734814781461) (lf 1098989372571549770) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775554793) (lf 8560235113882099269700) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013723795) (lf 14362894422) (lf 12013723795) (lf 12013723795)) (node (lf 33539064487979) (lf 131956025983066) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241820749) (lf 7453331357280361742344) (lf 6241820749) (lf 6241820749)) (lf 2056415)) (node (node (lf 33537051025429) (lf 6715425576528734748700) (lf 33537051025429) (lf 33537051025429)) (node (lf 516155) (lf 1004400583371014164) (lf 516155) (lf 516155)) (node (lf 15638257863) (lf 9002893894868871446548) (lf 15638257863) (lf 15638257863)) (lf 3457327)) (node (node (lf 56628003282983) (lf 136347495596072) (lf 56628003282983) (lf 56628003282983)) (node (lf 8043708269824413548682) (lf 1098983323848310826) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986913395) (lf 7969876238833885413418) (lf 7986913395) (lf 7986913395)) (lf 3342691)))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 12482723884) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1099000916571226162) (lf 1695823) (lf 1695823)) (node (lf 68727597867093) (lf 9002857882564526833714) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537279627) (lf 138549404860460) (lf 10537279627) (lf 10537279627)) (node (lf 1482805) (lf 981883680853753908) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 1044957723861254236) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599027) (lf 9003056061838852423768) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691175955) (lf 810727101253877776) (lf 3691175955) (lf 3691175955)) (node (lf 9224227823600260169882) (lf 8855401038958056620110) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761889) (lf 909801898767892488) (lf 761889) (lf 761889)) (lf 17249050817)) (node (node (lf 8117414157133615939732) (lf 8043708243428550230044) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 680003) (lf 1098983322371915796) (lf 680003) (lf 680003)) (node (lf 136355080093924) (lf 7453250308979743342630) (lf 136355080093924) (lf 136355080093924)) (lf 3408193))) (node (node (node (lf 565253) (lf 89619861667856) (lf 565253) (lf 565253)) (node (lf 1053944578863022218) (lf 16107044908) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 630801) (lf 1004411581708681284) (lf 630801) (lf 630801)) (node (lf 1135043461982863540) (lf 8117450201319434911804) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 5301723147) (lf 13087719478) (lf 5301723147) (lf 5301723147)) (node (lf 16443220149) (lf 113262583201856) (lf 16443220149) (lf 16443220149)) (node (lf 16644776150) (lf 8117233999950018412552) (lf 16644776150) (lf 16644776150)) (lf 68726792364093)) (node (node (lf 1777815) (lf 9664364560) (lf 1777815) (lf 1777815)) (node (lf 68723839311917) (lf 860278797419986952) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990891) (lf 7748380189865518874644) (lf 1990891) (lf 1990891)) (lf 3293449)) (node (node (lf 1826967) (lf 12080021544) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 990896932522786854) (lf 1630279) (lf 1630279)) (node (lf 68726792233005) (lf 7969876236634862157862) (lf 68726792233005) (lf 68726792233005)) (lf 3162443))) (node (node (node (lf 11208302727) (lf 927831143905607708) (lf 11208302727) (lf 11208302727)) (node (lf 11745419407) (lf 6862999539014284247086) (lf 11745419407) (lf 11745419407)) (node (lf 981902380672499858) (lf 1004423676470984774) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577650871) (lf 9002983988851651575868) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805715081) (lf 927847087293972544) (lf 10805715081) (lf 10805715081)) (node (lf 9076653868811560468630) (lf 119860592590926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 7305676339897124077576) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1153060609204125884)) (node (node (lf 6107389979) (lf 10469310492) (lf 6107389979) (lf 6107389979)) (node (lf 106115557138589) (lf 1004423672310235144) (lf 106115557138589) (lf 106115557138589)) (node (lf 16443580645) (lf 7453331363877431509012) (lf 16443580645) (lf 16443580645)) (lf 3227941)) (node (node (lf 1400995) (lf 14630469672) (lf 1400995) (lf 1400995)) (node (lf 50033081278475) (lf 909832139498405930) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040714415) (lf 1098969576329019430) (lf 16040714415) (lf 16040714415)) (lf 3318163))) (node (node (node (lf 9731907719) (lf 138549404860456) (lf 9731907719) (lf 9731907719)) (node (lf 32439284441139) (lf 9297996781644673400884) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133264076821) (lf 990907379560972370) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130777) (lf 972885278900027460) (lf 16712130777) (lf 16712130777))) (node (node (lf 14161436819) (lf 16107724912) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550665754) (lf 138555109113976) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241755165) (lf 8560136001704948105224) (lf 6241755165) (lf 6241755165)) (lf 2023615)) (node (node (lf 85837127663781805736280084) (lf 102265050841116) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564859) (lf 1004410478975811604) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 7969939277134040809492) (lf 16577781959) (lf 16577781959)) (lf 3309875)) (node (node (lf 56628540203047) (lf 837765192095219756) (lf 56628540203047) (lf 56628540203047)) (node (lf 1679437) (lf 882810542271004722) (lf 1679437) (lf 1679437)) (node (lf 7986896947) (lf 9002893906963499352106) (lf 7986896947) (lf 7986896947)) (lf 3309929)))) (node (node (node (node (lf 1335431) (lf 3539321) (lf 1335431) (lf 1335431)) (node (lf 32438613270539) (lf 1116994970222805036) (lf 32438613270539) (lf 32438613270539)) (node (lf 5302181903) (lf 1004413780195098684) (lf 5302181903) (lf 5302181903)) (node (lf 112434676557187077582389332) (lf 891810590002561074) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13758505093) (lf 819754099167117364) (lf 13758505093) (lf 13758505093)) (node (lf 64324987412501) (lf 864791189650931766) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002144061571270) (lf 127558314983528) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846315739) (lf 1099005860212736104) (lf 16846315739) (lf 16846315739))) (node (node (lf 1499287) (lf 1080943082922639376) (lf 1499287) (lf 1499287)) (node (lf 35738222026781) (lf 9298239990318203011150) (lf 35738222026781) (lf 35738222026781)) (node (lf 876647) (lf 8560262102494514708488) (lf 876647) (lf 876647)) (lf 1157563659344281792)) (node (node (lf 221199) (lf 95660598984744) (lf 221199) (lf 221199)) (node (lf 1728707) (lf 1004400584578973734) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 9002776811174164250662) (lf 7315742795) (lf 7315742795)) (lf 3547567))) (node (node (node (lf 1220741) (lf 927831143100301328) (lf 1220741) (lf 1220741)) (node (lf 59927477723179) (lf 981896874993221676) (lf 59927477723179) (lf 59927477723179)) (node (lf 1728595) (lf 972885284470063172) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 7969885255928744820796) (lf 2023543) (lf 2023543))) (node (node (lf 9731956871) (lf 1135007172595253302) (lf 9731956871) (lf 9731956871)) (node (lf 1499191) (lf 136352327729216) (lf 1499191) (lf 1499191)) (node (lf 51133398212635) (lf 6272640657369000624136) (lf 51133398212635) (lf 51133398212635)) (lf 139105067245789)) (node (node (lf 1220745) (lf 138548129792016) (lf 1220745) (lf 1220745)) (node (lf 68723570810909) (lf 860285394489851912) (lf 68723570810909) (lf 68723570810909)) (node (lf 8929278100447367282850) (lf 6936741465019331723284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227925)) (node (node (lf 4362346525) (lf 12214255656) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504384708614) (lf 105014501408806) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 110016824868412175078228012) (lf 8560181054193896308774) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3211601))) (node (node (node (lf 11208417415) (lf 1134996726765027356) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 819750795330633774) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133264076883) (lf 1099000917913403462) (lf 51133264076883) (lf 51133264076883)) (node (lf 66528306077785) (lf 1044938474891575356) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3422724115) (lf 1135012670153392192) (lf 3422724115) (lf 3422724115)) (node (lf 1581239) (lf 14362001492) (lf 1581239) (lf 1581239)) (node (lf 9224371956382669815962) (lf 765686710691774472) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 14093889000144529899582)) (node (node (lf 14698127515) (lf 10469343260) (lf 14698127515) (lf 14698127515)) (node (lf 864795044787683484) (lf 122604674187272) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1892455) (lf 8560136008302017871892) (lf 1892455) (lf 1892455)) (lf 3162407)) (node (node (lf 6778363945) (lf 927853678659469352) (lf 6778363945) (lf 6778363945)) (node (lf 99740291233316286277107722) (lf 972882534281707562) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584211053) (lf 7231970447087142141994) (lf 7584211053) (lf 7584211053)) (lf 3490145))) (node (node (node (lf 2885902347) (lf 102265520603180) (lf 2885902347) (lf 2885902347)) (node (lf 11289920815357227335731) (lf 12080283700) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 64327672045637) (lf 122609640243282) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712114393) (lf 9003056050843736145988) (lf 16712114393) (lf 16712114393))) (node (node (lf 10182836931262867980292) (lf 112161125466188) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 138001394393267) (lf 981896874993287244) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733389981) (lf 7453367386077380771848) (lf 121510733389981) (lf 121510733389981)) (lf 2105473)) (node (node (lf 10537361557) (lf 8043645193033766928412) (lf 10537361557) (lf 10537361557)) (node (lf 1441187619047702560) (lf 1004413777510744084) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 66528037642281) (lf 8117540251321749930004) (lf 66528037642281) (lf 66528037642281)) (lf 3424567)) (node (node (lf 10847144912192706764806) (lf 837768490630152236) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 51132458688581) (lf 1004413779524010034) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577896691) (lf 8560199070791429079082) (lf 16577896691) (lf 16577896691)) (lf 3244397))))))
set_option maxRecDepth 524288 in
private def p28441 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1292251c51109450a560ec8294851f0764147429383b20a4a11cc1d704710f3e1cd83ce87970e6c1e543c787360f1a1e4c39b07910fc61ce83f087e70e741f9445b873e116a24fc511093d128628884a09f8f172c75844df8a1e137a26dc50f09b5136628784d889bb143c26e4eab873a3aaa6dbc39b1b6d3e8e1cf8fa29f17075c7c54ee78a223b9a792c1d91e493b660ea8ed89b9b010c75f42078af6081a69bcd371a7a373423d8dbc9eeb041c7ba83a89f8b03844c04e6f8aae164c3e6c5330c691d8e40d87628f031e043f087cc8eff206c3bf4dc781be26023f1c7e31b8d39b6129808d046939ae3a188109b6f018c2bd83ce8193076434e86970529031606480c500550ea61c883a89b6b1c4428c4d399a72118c23e84791ac935de18f87d09a7334e4238846d1acd34e66bb84851cd511661cf84589a6f34dc6db84851a7134de23e84791a691f8e3f18d37090a36d23f1c47108da34d23e9c3350fa313cc7d647c988e239b2246c48508e239ba0cdc7091f8a11043e887d3105e20a43ec87c91eda066c246474b8e1212c42798fb903821f8c0bb879f0e953eb60e38fac9f8b055c34a844109813f0e34e8310876700f41d94fc18a2212da7dfc5710b2d3ef62e485c70a7d3eee0ac802a8cc7070427987091eda198c3eec7dd1033206c40c4fb9838213cc28c4fb78ae2164a7dac7730f413ece6b78e7908ca39c2747cd871cf611bc7474a1f8dc61bac3664981872200d40828f7507511166307845892f3287c4c08979063a259a6e3cd3d1b8e11bc6de4fb19732320c2378c4e88b303dc22c4faf8e2a3ca47d0853e9f5b1c4428c8f331d5d2a9e1ce85ad0a7d287e5538a29063e287a7d5c03f1dbd0ed602083b486270ddc1894fa981da116a7d3c6e50da53e9602b82089f47143c28884549f4315e42ba86fc954f0ca419a8aa69f3f0e7c07684589f3b1a741894f298e2a3ca27cdc39f08b13e662b1804d0b0e3e5e0388f958fee1cde3eb87369f270e6c2b783ca9f2307542b882049f1f02cc127431586ee0c527c6c3770d3a0c527c5c5ad012a08da7c4c5470b0d3e1e2ea85d10a7d12ce24484b2874b0e441d24f858a8e0ea23b4c3950b461da47c04f83834606ac0a64f81810208b27bfc54d07551ea63eb87a89efb038401982a708e23ba47bdcee302091d0e3eb87429ef317a42f386fc9eef1b2c31b4f758f561d163c987449ee714c429986a89ee314a429586a89d6715ec7594f6f81fa05da7b6c4b10a313dae38b86d2900f209c4148806870b1c141b681c7066e0e121c1c70707053da61d385b10b093d9e1c884070a9a0e9a7b2c54b005e3c627b1cec90ea53d863b9873c9ebf02bc38986fc9ebb0e6c2898511079d3d6e33a86830df93d6623e81049eaf097c04780cd07e13d56040822a8ee720843b94f538aa6153c7404f5181ee1172163c371058d3d3e01883a700da3d3639987a29e5f0db47974f4b80620e9a103c1d500c609641034f4985963aca7a3c08b07dd3d160af815b07dd3d0e2888ebb005605640dd4f418f2a1db6417876c9e7f1f6c3a3c8290e8d02be34c86970a7d02ae0558013015d3cf60ea82069e77022c1f84eb383aa3aca79cc5570cfa164a79bc69b0a021b4a261c153098510a628980cd08513cd604583f29e671e6c3efc7e10fbd3cc61b88f2f838e0e1a796c69502ae0bda795c3770d4a3ca62e386fc9e4f143c1bb86a70df90ec602183b09e4b183c07b82909e4715240f24f218ad201441df4f1f841a3c760f1806f1e371d54399c8230e653c66151824103cd3c5e01f818f02293c5602680709e2717842dd4f118d3a1bf2787c7150d993c3677c87568fff084c0f147278f4a178439387ff0b793c2e39187a09e1314943fd88210fc93c1e35884830c493c162cf85bc9e0700e406c80a89e0302940bf818703753bfe18081ba9dfb0e9c2df8efb8f4a3be640987fe81af062406b80a49def1acc3124ef58ac63bce2f085848ecf3bcc3b347298e52203c31247b78f6e3bce41087a09de3006c009807a9ddf04e409681ba9ddb154401a8485075514ee29d852b076b104c1da4eeb88e203840834ee98aa60a9c0f34ee78cae04ac2514ee5820e3b8e3ac8741900a1d02770c66b0efa20bc40a4edf8112029276ec3fd1d853b6e33986810df93b2e1ce8eca9db315c4168805f04113b5e09781ba8837106c20f8e828807167c20185be9d9716b404a83f08ebf001476940e98112094411a40e781d2039c0dd46d79d961d7a214c5d708510ebe1cc83ae8dab1b5437086d69dab01840154ead83b20acc7564ec3800e000c7614ed38bea0a023b0c51308511cbe39787608f671f5c3d94ed184a209b2767c8210f6d1eb61cc83b48e471c8c3d64ecd8f5a3b2e41087f09d7f0e6475f4ec990421d9a3d7c7af0f713b1e09081ba8f8f1ca43e34ec5800e00043f9c56307791c9639287f28eeb1ca43ba47af8e4a1eba761c59f07b93b061cc83b28ed30f7439687689d7f156c1da47bb81d60452396c72d0f753af6410875e9d770494094802a9d73049c091802a9d6f047408d802a9d6b1a6c0af84da9d67018c1044eb18a1e0f8c2144eaf86da0e1231ec2ad01d60a4231bc63d0a5618da756c0eb0c0a0a42755c15b02be0fca754c43b12653a9e21b893a9d4b016c02f81ba9d4301047504ea3807e0452750c40f0769) (q (ReplayFast.packedGroup 6 0x26ec322811905921e0424750678ab20eca831c6031f51417e1bc837505d5271e82f905d173a0ddc1bc837505360a7414c8b6517862e84175867f027e2cdc83189c51766271c3658515176d271e1bb8375138e0d8c0c984f1176d41960a18688a0bb0ddc1bc905ca0c7084c14e9061977619f45e1505f86ee0de413b8b9d20bb0a3c815860516ca0a9c5e1505b80ae080a82cd05914f20c845395059864e0ccc552493b927624d621d842f126924ee49d843115b1415e01b83a320ab3f7c0f144538a660f2c22984a69feb18347fa50538d221af2828c1210299413e038904d9e360792825c04b006201c47a683a49dab06ec0788ed4a09305a435384da8fb71c143ed5047817a02fc015504582b6056403c80770055410e0a8869105ed410632a82d68593191408c82c89fd30d0410c8fe8a07f15541d44af595ea10bc56d503d885e263281dc1c102a613a479fcf3f0a3125964b28a4f09d225a24b2c4e709f22592529c12b094d03c607a80f1037516c62da85b114a5404e1bb815d03752c760ae8314929f08d42e790129287250c4a784311639250e21d842f12853f5e2eb80cd08551e1e18e82191fad055e0e38219063a1a540ab837f05f21e1c3cb50399e8209327fec3551ff940de0e3837e927b24f42188ada9fb310b421b89349edf05747ce459b82a613ac7b743e787ce05a47ec83148b331664293859aa06b00e4052502da05a058c1465033809607fa816cf25205a0a3a818c5ab046d40be34786bca05b183426d502b81d60a32814c12b0949409e09084a48fb714643ed86baa04b05740cb43e787ce059c26e5023807e0292260c1530981408639287e4a03f1c943d1501d8aae3b0280dce571ab6121471a501999ea08346d65017807a0eba80ac3352009404e2d68760a02315dc1e6500f99f208346d8500d8a5214dc31c4fd9846a08c42d68fd8a01707240cb50098aae18e2803cf8b0829401675781790e921e6a138c5db04e1400e7ef83a8a00304842534f43813a3d0a7ffc15902b600aa7fec15d1f193fee2ad86389ff31b8c37586d29fef193c37e4ff58c121bf27f9c5c504993fc639287548e5b1cb43a64fef82a20c7c0bc4fed86720e0a7f5c6f304bd3fa60a8869105f13f9e2ad8ec09d8f14447634fe59d5e1af47f1c8050f2d3f560878fd49fc301041d74fdf8eba1eaa7eec6a709bd3f6e01f80a69fb305a426e4fd782ae1a5417c4fd5821600aa7e9c1a5036605327e8c5711f9f015c79e4fcd8b9a17aa7d9c5711e793ebe0af84dc9f1f15ec1e64f859e1a16fa7bfc3e308513db60b486a709b93cfe79f81789ed303ec0a64f59823e0baa7abc0c31f8d3d562ab85969e9f022c056405580aa01ea7a5c38906d13cc62e2824e9e5315c47d24f1f8ab215bc2cb47c78f8e1e9a3edc8050fb51f663f487d880ab014c02a81ba801f003c3a64f0783421fb2780c5cb08553bf63f785249dd3172c2f5483581ee183c14948338a863da2418c1d51f5d20be01f8f00905b0e4477e419b8c82066a414c3911e9d209e1ce8f56904700bc78f46638962198a410cd391f65206e0168f5890271c247b6480f8a963c1a405c0311f091a6634c8f288ed302043b4480986e63e3a1c1c36d07051fce1c88f7e8fc30e447a547d78b463d523eac3930fe51e7e0198ee887c31c4479840d78072035a074c1d701d10e1e1b68386849b0dcc12643bf872a0f821ddc39307750dc61c983be85930dc4164424f86e6093a125c37304950f761ca83dc858b0dc416242f586de0bd21c0c36d07010dfe1b6837e874f0e441d343a387220e8a1d5c3910755112e1cb844a877b0e4c1de43c187260f023cec79f0f391e3e3cf878e8f071e7c3c147658f3e1d920d0c7e103411d263f087488f271f843ea475d8f261d7239cc7930e711de63c98778801f1f5c00740839012020a3b7c8090edd17f640d85fc8f97206c3e548059052209a3c3c8290f0d1dae414876a8fd320bc3f44785905e1e123bec82f0ef91fbe402880e8f9f20143e74791900a1e423e0c8130f811efe41187be8ea320843a8472190421c823e2c8210f891b7e41a86de8fdb20cc36f47eb90621b7a3f4c82d0dbd17f640585fc8a4b1fac29247e78fd214923f2c7e70a491d463f285248e9f1fbc292474d8fda14920d0c75103411cee3a781a08e571d340d040838e76020a007c72b001d1c86390800e9e33152c78c42f786de0bda17cc36f05f10f7e1ca83de87b70e541ed444d872e1132736c1d71cd936d60e38db49f870ddc7e143b387320eca7d3c6ed1f4d3e960ea8fa4876b0e641da4aa783ae2a9a7cec3771f393ea61cf8fa89e9315ec7a44fcb8e223cba7c0c5a31f013d161ce8f449e8f0e747a34f518c1e3d4279ac39d1e693bb61c88eec9e5b0dbc7964f3b873a3cea790c3931e4114ee020853a87630e641d84fc98ab23b0275ac5011d69097e1bd825e8463075c118423583ae08d2119c1d704653a861ce8ea089af143c26b43ad87320eb21fac39d07e90fbe1ce83ee87db0e741f6463d83b218f2213c513084d109628984248857144c21542d786f20b5a22ac39f08a90c5e1bb831686230ddc188430f86ee0c3a104c1d5041108160ea820484170754105423783ae08da146c1d905190a460ec829088bb0e7c22e4457873e115a101c1d504050f361cd83cc894f144425344a58a22) (ReplayFast.packedGroup 6 0xdec11941e186ee0de40f0821d855a40aa0f0c1e121060ddc1bc821d170209c42368dc7172d09c601b83910006083c1388b3300963c6c4054271806e000c2b2820f07521e8c39282b0843b078401b8003041e0874791875b0f5209c424283a884e300dc001820f1e46420c1bb837904e232046e3c605055e0a3a158d0a30b0909c63ad87a908de0ea210ec1e1006e0e440018565041e420c1bb837906f60a5c153828d051e00842f685370c0a08e45f78c8108de09c40f183a90f421d4410e822114c109c61c887530ea2168465141e184ea0ddc1bc81e1052e40ac5d582a716e907868418c3b072e000c2b2820f06ee0de41bd81e1051a40ac147802116ea17b429b803304723c8c5e787530ea2168462441e18006083c1388f2303c200cc5ba90770562371a138c271169241e61bd837520f1428e2ed837b06ea036413742718eaa1c943ad873700061594107837b06ea012c0178270a0d70784786cf0d0b79000e37d86e9000641aa84fc06f1dbb3e542c24ec5967608f45ae47af88323b743d78ec4a13b158c2c2509b8f5e0f7284ac0111d81422e358882c89f713ec0f250898a6e08e283dc03107523d3403750758f661d32839c0311e371eac39c80709b9b1d9c1d34dc7979e08ec60c4bc386ee0de40758294977f131c22a4bbb890a371a5dbc04d0426413a5d9c5370c692ebe80181e497570ddc1bc8c4d20ea2fda138c06f04e216125d2c37706f62e862d6809504712e6e017829d1e452d961fe85bc82333fc42c240038232000a59bc5a307b92c26390875303c90d262a2829f0691100e78d81e2869317d4845411986f20dec7c8400397862edc0018409177d000e1a48b6517662e9400180430f5a0d245b28bb3174a000c6e68bc30de21bec3748559177617ac5df86cd0bc22e84584400387ee2efc2a790731742000c76787fb173616fa001cbb3174a04645df9073035e2f0c378840f09ba2eac0178b3700060fdc5db834916ca0f7c25d8baf1f5214ac1d94119977e2ecc5d28bc3176e046414b840f17562e842018b9ba0ee08f45cd44038a9e079c786840297432f0c5db834916ca046435886b717413df61bd837504d12ece5e18bb721362eca5e1c119052e3df48448ba50aaa00dc0f3875b0f5241ec1d34ba197420aec5e1507ba1122e9483d834916ca0fe45d5803f03223d3a844d07b06922d9402183aea0f741ec2098ba4a0f70fdc5d9cf7d02320a5c322c555006e079c27dc75b0f520e9a1a4d09f06922f0c2428ba509f62efc839852909062edc7be8645211a2eec3ab8ef908e22ebc2a985e10b7a0fdc1fe8bab173b131c79a44fba13e0d245e18485174a120c84a4349a11200cc08c829706922edc83d875b0e8603fc0b9909c8693427c84480330692046414b8f7d0c8a1d4c3ad87730e8603fc5d990a3056e0abc33f8ba1173a0c7c19c82830a3a17b427d8632a147156c5d28bbf0c8a1d6c3d480331ecd428604085a307bd2ece84f8bb308f642145d2509fa11200cc08c82971ef619167be803302320a5c32281e6a0f700cc3228119052e079c83d909d856e2e8284dc40b177d42660ca837706ea42463658364a117197c23e8622a0fb05b483e50858ab60ed21a4c3490df61ba4835c37b06ea41aa1a4c3491efb41dc5cd823d177d0d261a486458a9e2efa1a4c6450066046414b837503ce1d6c3ac87911efa2f0c2ab90852116424427d834917420d744ae44fb82320a5c01981e70eae3be427d8ba102e62edc1da8bbf174a41cc84bc4070b7d13ee3658bbf176e41cc27d85bea1171d0c84550858d5642448425095876a2eda848c6451efa2f0c8488ba50aae424e0208ec0a123155c23d846f17662ebc33d908f8c0618ca842c37514493df608c82970c8a00cc0f3875b0e8642247be8bb7090642127bec119052e191401981e70eb61ea47be8eed174a42362ac83b4a1174214844c0e101be2ebc8418b9ca10f00cc0824f7d82320a5c322803303ce1d6c3a183f71efa2e7406f9085090a0eb45d250858066046414b81049efb19148418f7d175d420e1bb8379210303dc3078294a0ff00f43d6507d8d560d921d6c559075919165b28119056a19145ce82ad023141ce2d09073173519165d0864520f709045df464586ee0dd450a90770c8941e606c8268a0ef0ddc1bd905ea0eb1814147507386ee0dec2ce859f047202545d5507183223a8a837c65f150d41b60198ee3820a3b8c0f24f898ac63e227cfc4911f3d4176248856f079929562fd80e50895046652a8b9d20ba0462834c1e70c4641863f7875894ab0ddc1ba811905360a645b28ba113fb063c1af411986f20dec08c8a5506ee29a44fe82191736417e04482308c8b0bbc5cd41b58952053208cd05f02322ecc0da813f16ca41a432285490aa64182834c47b08fa2e945e189c78ab60eca322c1b5027e2d94322803320be196c4e381050e8620448348b9d20da2f0c2fa8622a0db417c37d86e906f60dd433e906b8bd609aa834c37706f20a3c2f686050c462f0a322c37706f2037406f828d173906d608c8bb320be271c0da81a7166e05343228bbb0cfa2f0c53f8479174a26ee2ac878180863b02322c02f06ea417c32d89c706f615241098f230eb61d5439b872500ea162c138c0d104e1046682f865b138e12a40a18687029612d45b28bbb166e00cc2a482131f32))) (q (q (ReplayFast.packedGroup 6 0x41dc2aa803706f60dd41348ec517d6079420390b30eb508e61bc8375056e19f417540b58aaa00dc00180b504722db460a82a720f22cfc1068bae847302d413c822d047202d41168249047a328a11cc0df0aaa00dc1c8800306ee0dec2fa82390f3e079412381f103e607ac530821f0442003a13cc22d06860926123800306ee0dec50d89fb04f2088c13e422d853a0a6c5cb40b58aaa00dc05a822d05820a5c1388b8907fe0eac3d5875d04920d0e11e8b9085830ddc1bd82b714ea296c158c219140908b6040800306f608b4608829b01be091c13e82b714b509f62aa8037072207ac0fa8b08848f0ddc1bc837b153a297c10c8a12845b155401b823d08020eac3d5875d03ce0a5c14d827104f902d605a8555006e2ff45be829b18d608f412340b5845a2e446088555006e0dec1ba829b016a08e606f8f7a845b155401b823d045a2db412487530eb61f143d483ab07ee102c5c481950d96142c25c84c71702039411c42498aaa00dc001837906ea079c0f18297041e0bac33e8b8c845b08f42aa803707220924138827d0536079c116875284fb155401b800306f20dd4604840b07561eac3ae81e3041e0bac33e8c0c84e30ddc1ba81950d960d8a124c23d0aaa00dc14b824783ce42b43ad42398bf6113203fc1e100fe2fcc60c8b71006e155414d816f0eb61ea46178239080e1fca11cc23920ee2f2a11ccb71090a30c42378c210c0611ec6128c2f006e15545f9829b02de1d5439287571df21d6c3d48391000608f42d090970d5619fc31985571856083c2b28832845b000c1bb837906f629bc53a8a5b04f60ac2113c4010b3e16fa041c00306ee0dec0fb81f50e9e1c842ce807d047101fe0f0808300fe07845fb829900060ddc1bc837b20ee295c5e7407f96ea00cc5fb82991892153c120816f0ea61d6c3ac87571d921dcc3a18ef902e21e4406f800305de168403f827d045207ac5324171a0ee2f3a03fc0df00060dac17785a1045208b41418345068e09f42dd8249048e01fc2fb85f90e1e05c41608f06810700dc2aa8271052e0af40b7875b0eae1ea477c808316da089c1a183d308de120423d8c0118123014301867f098a42fc31944c58a522e74608873b17f90f4e1d5840718210d0e01b8555052e05bc3ad87a9178e0f4c5d283ab17fa10046084227847631f2041c0370aaa0a5c0b787571df21d643c887530ee63b243ae8083138a089c11d90bc844f42f417783430452089c291800d05050d0e1778391172216841a1822d001a09f21a1c00303ee0b0c160824704920bbc1b585a1045a1d3c03f85f9068616ec1a283470e1e06fc7834343800607ac17789c106861c1c00181f7058609241778f8116fa0ddc1b585a10d6e1ab4116874f17121fb403f85fb0f262e0426284c7143927061bb83751381271601b8555052e05bc3a987731d92037c1e9823b05de09f41418523138a08a2532c29706ee0dd44e080fe938b000c0f5837713490f4e01b8555052e05bc3ab8ef90eb61ea41e9907708f61204237855517b62f8c5ef86030cfe271431986ab17d6425c2ce859f173a2f5a4e2c555006e14a45ce8beb17ae1cee20083a687a7090483b8bea82df0dec1ba80b481070a5c2aa803706f60dd486290c3010602d60f281e71d8a09a2041c0df052e0e44001836b06f20dec1ba87530eb61d0c3d48107075605c40b789c5063e2a7c53282c104f607dc0fa87510e420f4c05a80830e752716001837706f20dec4e250c380060ddc1bc837b21854316001837706f20dec83b8b6921870bbc4e2ca9d14c207ac4e2427186ee09c48618b6d053229d417790bca1870ddc1ba82a114ea29ec18e8a0484e30de41ba827116da121423d8c15180a430633f82eaa17f1aac60890bb8b42425a63ed077178d09c614c90bb217a11bc242848108f6155401b837706ea430413882410b3e10040f387571df216fc4ff8321140109c66518c7d191a2fac301867f217e09c2860d0c1174a09c46378c630a5214dc33f8638a1832fbc5ed8be317be2f5c3018b9d0cfe42fe2948638a17b41dc5b450bb8532000c1bb837906f6295a534c79d103d295e1778a5714d207ac4da4b9d88222e723bcc2830ef21d3a85cc70b070d42de50689f793ee07ac4d250b585760d8a535c5290a6e18ca4b7c37706f20dd45348a6b063e25ba397c72f0f5542ce3d48eeca1631eac3a28104a15f0fdc05650ad8f52101c1d550ab8de21ba43674e6b8c4639ac08341e183c215547bec54f189107860f08f7ca1530054853c021015142962d085bc9757006c0544b518a6614ac2cb49c186722702411c04b104507865d5821d03c22d4401b90a72152429424282a7175d42966e380d12106000c6408b6108de4292854d0a72106371c01b814b2156324463982a721520792855c47b13a9429e8418b811b8e2e5c23680d10006036459990a5809641ea5a8c003041a2d4406c8b329b8f0ddc1bc8dc696a3000c10690a5054e2d42852c0d906f20dd45b08b590cfa0abc1754b518006083401b90831d8a079c06c90a916a13b1683b8003041a03647624bab843a420c13a800318762dd401990a51efa2eac85481e5041a429a854c47101c23dea5d5c27517560abc62650a781b22d22852c297054e2eaa851c5a10b7e0cb47c04ef788e217cc77b421d86ee0de410e42b183ee08943a8427186ee) (ReplayFast.packedGroup 6 0x3b3c1ee841918b236dc5de804b0e410f5e53082bb18d2144c1eb8ad294c3297c5308c4694bf297c5928b898dde1b9c28784130a0a141c5bcc1950d9d2c86289850f161e1be437385eb16412c965bc8c7b14be328464f82bb18d21bbc373850f192e1b3423484bb0d622c925bcc9fb171e0aec63485110a1e115c7d1801d0a6614ac7ae8c590832297c6508c9f0dde1b9c28983b5192e1b3424186b11625297e52f8b7919162e0633f8fc096fb156c3c04b798ab6296c0db81a90952122462c899f0f0205324cfc5110a26267a394c7290f4d2c862178b2096eb14cc1484b71848a03441344b6987563f7c0fa4a9f8a22143c28983ef07da008429b845c8577144428782bb18f6144c54f83f50042115a54fc2bb18f614dc7d142bb96ca2fa452d850f0a263d1c0458c9f07ee104420783f50b42325c62385310a5214dc2a68467153e0aec5c780e1006a0eac3d587a50e8a3be40828297047a0a9c2df8ca10cfe1aac31a42bb94b6144c2878f47081e022c1fa8531153e104464b8c4708ce327c2a685370a522d945f485a107ee05045ad80311ece1e9477c82bb0d5608f42df4a9f8a22144c64583c7153d0aee64f8b6916da1adc3588c2d19420aec31d4b6d8a1e266c2748b2496d3327c088818f0c7630b411f8c2d193e1bbc3738ca10d9e0a8c3598a0a96cb143c2898b61812a16b41fa4b598c0a0a4a05cc40d01712d263658508967f1aac2844b338036029205cc50f0a260fbc1f680130a521eb205bc0b701721c82594c5110a1e271258ac20d20952c2636982b70d992bae302863a953f122462c4a6581763fca530ca6514c22e3a532c14313f629946454a5b94de296a54ec7111e5e29d605d85c5207129be37c86e70bd529962308c7a94c312142378ca114bf287463d4a5b8a22144c52d842f15a9296e2888aea94af14442878513165210bc58a4a539fc61aea4fdc5110a1e27ea50ec6031f4527ee0768456938b0e7c7a849c1854e07924cfc05907912276273899891071a9c0b4831490f31c1c3478fe49093018c7c7483389e2185c40987dd0ccd1d3e81e89868e771c54788470f81be17d414f81051ec20a0a356d01f0b0917e617682368bef01440fe45bb8b2a165c2e58f5a8a1715c412344d7853a0a9c65444c58a6e08da1ffc7190d120f4e37985ea877f1a6c26b43458a623cf2178c5ad07e50b062a18ef51fe2078a158c2511e7905260a48137037509f6005807084f7167c2f08b6484f3158c02683bc848f0b2c10442398d3a1b3a112c5652065088e10989d4844318c4367421f8cae294a0fac03703cd07c607282990506087c0f341b980060de41ba820f041a0bac09f867d16b102d601080ac80ff180c2638fa8801f078403f80b517ee2dd4019829b01be07c461f800f03ea06e43a98f7d03c906e600181b906f60dd475e8773050214842f685fb03fe30ec022804b00a22d2461a803901b2124413784551f360f247e390a6843f1dcc3a941f5800608340a58b48801f003c61f81e117ee0de41ba81f50442087c6264221a0ee2f3c2fa855300060dec624823d0b421e7c43c87530ea207cc4cf41f583c22fdc0019077179e037c14d803306320ddc1ba81eb03ea088462685530bea120c0f28c430ea61d5c0ca87731df20d9414186ab05e2088c10c822518921c842dd884904fa220a110c37906ea087e15b90c0801f07845fb80df05360ddc123800f056217d413d8c4d056e29d2007c1e117ee091c83b8bcf01be0a6c1bb837b14b6298415b827b001d07c683b8bcf03c22fdc5ba80df05360dec0f88239048e0ac452d82b7001f31342a9837b113a0ddc5308033000627ec13c8221043e003a158c24720ee2f3c001837703d609e462682b7056229d213cc0330aa609e40f24247a0ee091c5e7423996ea0ddc1ba847d08ee08e462641f196ea0ddc1ba85f5189a07c423b82398472310a0f8c5f5189a0ddc1bc82b714de09ec53a40b580fe078405a400f83e207cc0074249856e08b633f8f76816b0ddc1ba80b5045a2db42408485181208e460a422d816a0924160822d090211fc2338473171a2e5c5c083bf170908b605a8249058208b4237847b090a0d1464d8c9518ee32141dfc5570c0619ec1b5c2b70c710d16242847b08de037c14d82490aaa00dc1c880030df606e41a281e50ea642646408c9102962d840258721010231bc20884c7173a3d1c29b8455092210aa1a2c19500060ddc1ba820d212241e45b0422d80062e2484c822d172e0d14106907916650d1623c8b8508da2e042aa8037000607941b587530a3e157c2b48ecf16f212441e383cd082e007422b84b9098e2df404083be8583000c107856505820d145c4836b21322e5a1b5c555006e0e442fa829d08da07945c087530ea216742d18b9d16f90d1623f8473172e2e142aa8037056e19fc31b86ab172208f42d0840b10590b06001820f0aaa00dc14d80df090a07943ad8743058205b407f42c18006083c2aa803703ca1d5c77c837706ea0d7c15b82c0868706fc80242c186ea0ddc1b286ab194608f42d08f1284fb06fc3879004849341dc1bb837516d212042428be317de08e60ca9090816b41dc2aa8037000602d45e38b69053608e41078bae847341dc5e380df0536155401b8be704722fbc2fa827904921e7a13cc37706ea1d6c3ac87430fde041c83e86248493)) (q (ReplayFast.packedGroup 6 0x11c1d08c4d17ce31746288a6f0976167c52b8ef308864082650cb5b08d211b462b8b89186d2cc62be874d13f6328c6508b5b08c62cc2650c57d0e9a27ec651803f1fce2e9c5c7c4611663050c5c7453b8a22144c598853b194611c4237846b16b62f9c6db8ba70ab6325684a83c897cf30dc8428c568a7714442878a1d08ae3e8c5ad801d0a66120c2428f5d18ae14ec61b4b3196620f5c64d802f042615245f38ee29663038406f8b311946183c0244be797ce2e3c1538b8116b5300616582ea97cf0f5c07d81b5835206dc0da43d7933e2ea41eb853101d22f545f386f90dce15f462e85eb047a28da5f3c99f0bc231725e3c1e701ff1d6c3a180fe9663144428780dd01c211746514b2d831e408a592c5a301d22f522fcc7730ea20a0c2ce85f887af0f5c5d4878180ae123e01c844581b201ea023c57d0abe15942b1804719360f5c79985650ac6011c64d87810abe2ea414d8f110091011e10987810ac6159422280490536157c2b28563008e2ea47ae801d088a01243c082970afa1d3414c8c94808f15942b184450092011c76287810a361444289857d1b6e0a6c14e82990e9a2d6c60e8c01031e2d245928b7d178e00bc1d4840b0f56415c39c823d00ea2f540688faa888b011c2548067036e06a47b48444889b0b2c148801d048d11162b185650afa1d342228b5b1d5a0b2c5d4855f193d11162be85650ac61e041518c76808f158c2b2857d171e325c2b18565008e2cc45ad40498a22144c65440478ac615945c7814317ce32845e38031165a158428d8521143a328c23780e107521e843d587c50e8a1ce4225844d0202054c109807500e206f40248047088a123a650c57d192e157c64f8781052e158c2b28b3116b619fc2ad86390c0a0a6c5fd4b31854e1e062b185650afa1e045c7814b1936325c2b185651ec22d6c2af8c9f1752146c29085110a1e00b47bd87530eb61dcc3a18b311efa328c65084569efb038423881049ef7084c0f24f618ac615943c08b81171d328600e820896630afc1658bfb01be0a02596c5110a262cc46db8b2c992f050c3a647818ac615943c08b5b0cbe12a437a857d0dce1a247628c970e9a04fc4f782131935325e2b185650f022d6c2548c970abe03ec0db81a9029a0b6c6504f1180ae091a3c0c5630aca1e0450e8ca28f033c447628f610aca158c64d855b1d8a146c2be802f042607943ad87430e6e01c400590870f021d327b0c5630aca14842af857d133e2ea47d28057048e0afc5fd80e505021ddc3a190871e6704fc3a64f11978e3b1428d857d1e213cbe3d28f139df216e2788cfc50e9a0ae453f4ec58ac615947628b5b143a3c446518461178d3b162b185650afa118c23e8ec519453c462b18565143a328c22f908516493c1e0c885069d8b27ec3a64ca997f636dc5cf4ca38a22144c5d88db718a532864cf8fa51751327e2888513078d326e2888513169a36dc59c4c978c26158c2b286e70dea15f4344906f171d31de3a680eb0c261b9c37a8297192a2ea460e82cb071231da64ac5110a2636dc78b8ba29917084c5cd4c8193f62ec263ecebd0e6131ee107821316712ebe01b8bae98ef41941754c6f811208d2623c18f17f930d639c87b496372c3c2788b1a97230fe463347e78096413a3a6c74d17251f96165828e8e9b0aec2a4850f0a2630d45c88b990e9a2dfc5b28f47189a2dac1fb841116ee08f45c5803721151d365c882bb0a9230d45f38b99188e0e543f38ef90fca1c941fe85e10b0216e43a686b116ee2e245c54b91986a2e42634c50f0a26022c1fa4c358b3e16845bf8b6516d52e465c88c3498b30e24128826897230aec37c86e70a1e2e445bb9085171631345bf84bb0bd617845774c4d8a1e144c2078f46972315242878513006e2e445bf8b651e8e2dac1fb823d0e4f1c9c1d34b918a922f9c1cb803708020e9c3d087510bf62dbc3d28ef90f461c942f0827b0b0a08f45b5820f04262d9c5c88b348e9b1f9c3a68ef90f5216e430b83a2988f144428785f30bea2e0c4e28b6e9887106456c4c3f98da12ec63f4c3b81ca17ec3bc4c35943a2e0a600c5110a2615942b18c00985b3bec1d34c2b88321f2a610c54304263bca59fc16d167d07f62b2804b042207f23ffc5490ffd303e2a481e2981b151c1d34c098a22144c026804b180331746db8bc09693064c2878b4897fb0e2415a836897df071c38883871e6636d25f4c38904e5112639084490ea12f9e28885130aca158c5b38db716f52f8e274898e97b710645874bc78a22144c2b28563173b2e9c6db8c369723015c1658251040512fe4fd8c3c897b12fc25e8f06971f14442898bb51b6e31525c6c2131e292d6e2888513178a36dc62f4b258a22144c2b2856316432ee46db8c568567181407582b3052529867568c1283eb15540fa4a5f90321faa4cbc4111e8d1f2e028856907791cae2878513083212ec4cb44478a22143c22b8fa3003a14cc7ae44458f961caa1ebc0591eb90aee64f8a5f188e1534288850f14c22c841eb82bb18f60e7c7a88a1d13f6115c6078ca1171e037414f89808577327c52f8c470a9a0aec634840114b6111c2228b2516b62e343d083a2971b327c52f8c470a9a0aec63484010b3e0e5476783dd0832316402c8f5d0abe1d42592cc9f14be311c2a682bb18d210042cf83950a22144c01887e10f42) (ReplayFast.packedGroup 6 0x12ec5378c8f0bc2106458c404f87320f5c1c980470a1e144c2be83b50a8e013c3a689fb0776110c6478c75180e00dc2fd844b0ea21e841d383f7080212ce7a38c64889716742cf8c6918c9110e1dd857d009e1d344fd83b50afa1d341eb813f0afa1d342a3803708861e843d587a30f8a1ce4392844b09662e345a98b410cbb122452a44b3895a296a221c50f074e0ea41fb8f070885112e2a380471f1216042f08b5a888711842398c78877715f4027874d06920b2c75641a189562b92027c3b50692110c0278605034203741658279855e0a420d0c22d0a8e00d41d487a30e4a0d241eb804713020a5c5ce8f890b02076c28980b7885e28ba027c279076a08b42a3803507521e9c3e787ab0e8a1e8405b8981016e08b41eb829b009d02de06e8b891735013e59787c50e460e4c02385110a1e2874601848909660eec1b88ae90896197405b804f0d26068213cc22d076a151c1cc8279171e301a13cc3490886015c1da822d07320f5c2a3803507521e8c39287a11d92143c2898b290c0a31d40708981052e0a8461382790596091c32d820305220a3c2988f89048a008417d83f503b62f843eb8c64973b196c13c4b9b81c2037c6014b8f81be0a6c4c04b898a22143c301845c9663167c2dc444381f60e6422143b5876a2c4650e8c3c876b0ed41eb839918821224116872b8a222b7a1dac39918820f5c2be874d13f630f4244854918820f5c288813f1696084c0178adf09623e621ccc399076a1cac62549498c0a18d23bac0331dca0792395c57d192e0e641da854907ae1cac77a87f90eba0d240198f23053619fc4a48bf8876b1cac1eb86f90dce144c2be8775009a2cc4116802d076a150c2f58ef50bc21fdc5888737086201ba1dacb310ab6287411683d70a1e144c1da8c4d193231b461f8bda966315f4592cb7d0e991dd62ad89c7143a0f5c28785130afa2d4c1da8c4d14de2d7c5ab8b4f0bc2106425d8b188e570e64395821302962d2a395cb250e5628741a48c4d210a271c33f82b70eea0f5c287851304262cc45ab8b4f168212ec20c829b15252d6e1098b5e8e5703ec1cc8a1d07ae06a40d882131662052c5a58b47189a42145a78b57032e05cc3954775856e19821ccc775164a00d42a3822d07521eac3ae8349143a19fc5988f7b052e0a6c1cc8c029663052c5a94b258afa325a3f6c70920751dd62be81430e9a00d42a3822d07521eac3a283490fda1dd24a4c2af07311fb61eb80350a8e08b41d487ab0e722e321ccc6ef036218141658c0105220a3c1c4801d07311dd60a581430e9a038433f9087052e0a8414d8b47168219861c48c008a772c44218894887b3094411843498afa0f641a48c9717690f661a48bb507ae08b41ec8ba70a8e00dc1d487ab0e72052c59c8c7b1e290f6611683d70a2631345d6841915a50e7e288850f1f46115c29580151d810d261eb81b7035215f42548349174e0e7c07d83d902990e7e28885130e9a27ec6268bb1175a122420c8ad486930f5c023857d0a8e00dc1a4874d1902122423083a90f421c8c1b8804d027e2ce21a4c0370a8e0f5c288822d07521e9c3f783491762122456f41a1820212cc33081530382068420e87ec86931444287839f1ea228745cf8349178914968428b8887b300f411684a90dce1bd42be8fe70d122b945e2865f176909e637781b100ae0b2c12382eb040614cc147838904f10ece1c482ea8733080c13cc251062908b61eb839904f228741ec8297054208b461e83b30a4908b650e847b090211bc63a8c79045a308a292ca1d0066152461e8b4b183611ac1098f99188a196c7bb43d984f200cc2a4839907ae0f642928bb71695149650e80330a9211bc5db8b5287b309e450e83d908f611bc0a58c7487b309e450e8399187a0ece232814b188109e6019854907320f5c1c980470a22143c28983b3174e313c1538471187a0e7c7a884571f462fe406e8021003a14cc2f6853707ea30e413c8b4b1f4a0afc79e82810eea149412885a317a10ece2a4839901f60f5c1c980470a22143c28984851f622f141cf8f5108ae3e8c60b80dd0042007429985ed0a6e0a6c1fa8c7107660a0415f820884f315241c9804d1ef61d4c39187210ea20f6413c43b38eea14942cf8ca487330e642958fa30ab62e24592439987660f5c1da83990a7611ac5a98549042600bc02680710e721fe477a8c7e8a772d5c2a482130a761ce43fc8ef519312c965928c9d08e231e2592c48308d6320a1ccc3990a22143c2898f51143a115c7d180210a6e0fd4598848316c6305c6388549042600bc14d8419164a0792598cc9d16ae319c605821308322e6c592c2790f661d6a405c48308ee324a29dcb57005a3c52221c1b7035205321ebc57d0a761d341eb89fb19450f5e2be853b07ae326c0178549008e0e5c2218b5b0be6202c5d48b250ea21d4c7bd8c8b054631dc0244b258b3a31a45928c50901714442898db708862d6c2f983970a92011c5e0880b0ea21fc4598480b8b3a167c6348bac88870e5c29d857d0e9a00fc2218fe714ad110e29d844307ae326c1098549008e1444289880b0f461c945988db71de63172598c3d71936084c2a480471de62f0252bc5110a262e72221c57d0e9a144428989fb19462cc46db8443171e30da221c57d0e9a27ec65185130a2215245988db719420e5c1eb8c9b0426)))) (q (q (q (ReplayFast.packedGroup 6 0x1c2c5348386a2631bec37c912f81e2115a6e5c6411b9544b600b8023015944ae379857321c22b6a856c6fb0df242b26bccd7908da35a255bcab7157943d637686f321e944a62aa9028a24f10bc5634ab7885e2ada860ca37131a39163e98ae29c672b5c2178aee8f1f1e3c20283fb1c651e3e72283f91c6d1e0e376816121820c5a36fc01d02d50dbe1b7864304ee1b7c3c1878f224b2e740cec19d05ed1f6e30b84b109e21f6a891c431156d29a6534866883ff01440ff51218c560af288fc7450ff1447607b845aa237441425349339fb224ca88cc6431b95445e1e280648807100c03843478d6e0d1a471c8e311cd137e37686f309bd410e37d86f90de60b5c0dd904321831bec37c80ef21811a561b78694a22b0c844bb51138ae60f3a82bc60505213c7606184269b971c2c82b40bf817e0192411ce770aaa208a690c02f1e39208e69088231b95444654484e7150536d627484f315c12b6e2b983c695ab02fc093806486db2b2c1b68adb085a2b3a477c8fb095e23ba357c4af15950db638881c706da1bb437285c10c8219ac40e8815103e1f7c3f4879d1b6a3abc27083190d5e1b4c8694acb959610b456a48e3885a238a887c54d1f8944362d283f0a217021c04281baa21301040524eff8df61be487d90d71dfd441e07982fd0519441602e83caa207169c11a5101812206ea874c17f0159413e0e0904ea19b004400d80ac9d77433455a4b8f8b961bec37c86f31f7a3aec5c790e8a1ff006c1e546958d2a2bea87ec1c5209d43ee2d38232a1f318ac87bc6ed0dca1b3a87ac62b0c21166e198859aa1e7221c442853ea1e315ac2ca438381d641c2012c1bf06720e0c53480248bb314cc29b85d8a1df140c3e748318df61bb437c86f31f7a20c40eb81d921dd3d861888f6106250a2e37686f3051643be16b81ab062d43b62d38c6e8fbb1f7433450eb8dda1b941ae86cea1d3411c0dd45cf8ba6173a012c7010c2e199a00cc019004a02b2873c33f12b943960b48364a1c70e6c25350e18946127c09483ca8db3004400d866d830602b2334c66d0db219a286fc0cf0375244e0e08912a1bb186c30c89f0a1b707ac3f150d989de13c452150c3894a430c24f50d7811a08d286acaf715ce186c54450d395a210b456e44df89be06ac25350d18c3a2a1a867c6190c2e26e2866c42d156d432e517842d14594326010801d019d04ae09582d6a18f1c142788518a18b13e419c8faca187049422d4fbb83560b5a296c0870a5e14b404e8fba9dfb3bf4312504d8252082a035d04d00d51f6602687d92139430607981baa17f05a40b0845aa17b00dc0f250b386aa1b4a814c03720513b86017803719a917de2b485f685933b841644c7d81e6410a0fecc7d03f942b6078845aa053415476249e58d0e40a226bc42d13c90666343859882fb135c65e829b19d105ee0bd819902f91d2e01981e284431bb4372822081fb03f43a5491f854e121452d491b923e10bc48d503b8e1a40ea853c05f041142661748598a12f104c1d75021810e408284ac1950829424620a80a8a11729541a68edea0ff13f43664b03960e12bc581507d82d20c5a83cc0631e7941be7a68074a02b017c80a506b80963f12832c56503fa1b5e36b8584a0af3abc534866aa09f190c419504b80c2125c1e6504385fa0a4a81ec0fd02a61d2a81cc7010c32199a814c67f0ab92cce0088b32a0430604052501f88021f8280ac2d104114016043818101593fce3d0872306e13fc618082369fdf03ac1484f95832a02aa3eccf9500dd1a5634a87d89fdb00840524fe58c8619aa7e2c0311f893f8e02c8f929f8b01bc7a687e094bf104479d4a2194be19aa50aca1506660c6c5104a15942a0c9c5154fc1811202a27d2c2cd01de0a427c7cc7d00dd3e2601c80a89efb17d406f82828d5b1ab41d349cf939e0d044aa4f7b81be3b4a7b4c01b04693d8604882349ebb14ac29382cb048e007414a4f5182b203e261dc39718753c562a7906a83e317ec0f8482d8a9a20b2779c5431de53bde1528ef690671c044194453803a114a1f3c6a707cd066e257819a904f0dec4134b1981e62c6257dc1c115f5296e2aa8a5a877713a41dd4f118a923dea783c0d920691cee1bb873a83730ae40dc4ef58a863bd2113c54d044d09ee2a1827a9d8b155476247ff805e1ffa112c21104493b9619690429dc706fc7f64eb581863c025dec50f1d690d261a48bbc9d8b00dc1d34ca983b2075c651c36119430da40ae8316992f151c3f04c8b8082103c7a74c818aa20ea263bc4c707e531460738114987f195c8144be78aae19ec7df4bdb8ad615b437e4bb78c0a0abc31c42b18ae20ac25cfc55920fd20ce2588832973b190c1634939927210c456b4b8f803a04942294b8d8b4a0fd25c4c57307952da637d86f30a2204a42528b5b80ba06ea5a9c2a105323532597c1cb017e06ea58cc1b1035e2c5e7fa82929623144c06181ba95f713a428c42a984ee0aa22e7c5cf0a7d2ba60e08711202929be04984cd07e5296e01b8b6894ab022411b47cf8dca1bb436646938e261a22221c46508fa11ec5888c4e8777054c0e08178876b06fc7f7439987fa106457d404f809e28741cc83d7210a313437c86e70a22144c2be85eb0a2a31e46338c990bc210642448b168733013c8428c4d143a0e641eb850f0a2615f46328c8718ea) (ReplayFast.packedGroup 6 0x1bf430584a69e6315c410446018f821e922ffc6010bfe1bf20dec2b70cfa3dda0bcc1bd068205e2755c69d062d322679a86a50b5a0c525dec31301f21a9c350845496f302ec798417b88ea11f40bd466f8e8e1e5c1bf46498c92191c29f457780460fca03ac0c30b961d8475a85130396028403a85130b96449c38a85eb0e2a0eb464440758dee15dc3378eab1e6a06ec03a8bbc8cdf1bac38a85290bd6165c3378b790d99449e38a86990dfa1a6c79a4c898de2003c0c8818f0da51a4e31486928937000c1078c8880eb126c03083cc80e701d40008072a1f30d4458e50f580823f22875c5770df927d686e89f48637416418d50e3821e042c1bd80c50376056c7ea49f5950e27bc30e89f4a1c3075412f4feb9fd60b5a02ec05d07913abe0e18eae86372b0418d8aae81ff00cc07f81e4a1b7070c53450c18c0611525c7cb8f1cfd42b68568a79066e2a22856c32f067a2b02851c07b00a6016421542c780b201ea0cec7990f2a1dfc3c2819d058d41e637686e10bd504262c7858d015d040e53a9036809f013c15d400582120014081497f89e6138c4bf4ef7890a23c22a5c54b1ded3dbe34e91329e2300bc7884ed58af641e26e7c3551edd11261cb844895db0e6c76a45bb8a2616ea2b5c23f2145088637686e50ad608843674adf95be373c2558aec844318c41104aef8afe2bbc274898ca0071c2428c50019df60e8a7a7c5b90f7e1ff2749c23d1bf5373e2588adf95ca12bc56f4dab88223d3a3b1c7630f3134966d8820f1cbd347e4ec843513a13476079816a9a0301645c44ccb826606ea664c8211a7211ec2308d7c9967015c42a44d1812613440b544fb8aaa00dc27d4b8f9d2611bc6c54ae39cc2083c6d944d789ae10d4571401981b2006247cc8f9042608346e745758aea08125b4cdab041a33ca05bc0b7146d2cde2a4804d00d52c2668f820f1991135e26b89e895c710bc4ef4acb9596374c1068d2a9597084c1078cce945b274c21789d892ef27244d3833512ad25560e381c112a90eae23f83aa92eb449c566496d81022cda47dc47d195923e6665820f1a4923ce10687e291e307d42aa8037200523be070846f130123b636790850da5238e1fc84071a2d23862a4854f0aaa39f2468c3f91b8921562ba8f3c90a7013441447ed8fda32b4659846d19791fb63f6848508de34723f6cd0b08e234023dbc73900d91b66106914e8d5f17d4312462f880e443a315c23d105917563d08ecf07bd02d600a80b48ba333741078cbe89bf17cc312445388a633dc1078cc088a708341098dae889f1edc1ee4359841a4532110c62f0b2d066e571842f15a500a6109806a80330b9c58480d301b6006405080290dda1bcc37d86f91ef2099c13290ed04420d4c18c85c90b8e027c04c84e109fa104c365855d06b228b422782db204e0814898819b06320ad4155896d21ea14fc47d88ef0fda23ca227c6fb0df21bcc25b836d1d8e03c40b543598b960e6c56d8b89003e00740b58b8e8443172c2e485c70dda1b9437986cf0da6088487c862f09fa42b41ac90f306da438422782af1f85113e37286ed0da61384367862f089e23bc47a819b91d223e446188f1033623b2227c6e50dda1b4c270885311ea234c4bb8fac86db400425b43598b960e6c5c4801f11e900a601481a185ce1662014c1a101b6006404c80a101a60db41ac826b05ce0adc1a986ed0dca1b3427e84130aba00a422785d106b21bcc1559027226243d442a40298df61bcc25b8ec7024205ac014802708a63e1a1b6c1a10032028406d80d30dda1b9437986cf0da6088487c862f09fa42b486082610ba217541b690e110a90db62e886f3095212dc468812121c506862eb90c080330db4470835d225a00640d086310c5506861b686ed0de61bec37c8f790b96171c79d85c901b6034c0d084df0d25068637686e50d9a13841b682670b963aec37988e106323eb41ae90cd1712171c79d85c90db2409c56586af034123862e588e311ea239421688e092db26244b690db12e928b64ed89c912ae44e44e148f58dda1b9436782210c5718ac7de4823863e44da1b6c2e72182175c12c826104aa2da406886e50de63f84516835d21d63cdc110862b2292430c47a9155104617841b6913c945b175c37990cd1712409c8aa8a2c96d30b9413585d10baa175c79d86d981b6034c26fc6fb0df22c2436c82e7026e12dc0dd84df0306141a56cc02703b23f0c0b548f591ea23dc7c348eb885a2b6242ac85511de3e1c47c84b111d121562ea90f311a2234c47587d310a9113e2eb85d507360f1c5c4912b003e00745b48f8721f2113c1a9816a91a317548798f8710a723a446887d310a545563578af4a2a7276c8a8c4b113a94306172826a945b43045168ab515921f4c4c250c1886a430489e46d98df61be48258b890db206ea6cdc213041a366a8a7c04b00d54536025854f00d700bc035514b9bea08ec71d506f8fc200c483748239c06208c72ac23b1ca945265c4912b003a116a8a3c04d0096370288ec60f223945160198caca287153c0f25141847a366a7efccf91cbe38ec0188c971fbe3c4289fc97712f6288c1948aa496131bb43728b08a27b2af421a8ab4a27713a457f497792ee0cd418f8a1692ef257c18e8976a2731c2c89bc151068544d60df911889bf1bec76384cb09bd44ce1a9831494d3)) (q (ReplayFast.packedGroup 6 0x153401b823d0372079a03fd07717be15341d08037047a003c0dc81e70eb21e4403f816d031e06446128c8505de0d1a03fd07717be08f42a680370372079c3ab8ef90742003c0fb8c91217608f43558227184a0bbc35b81f11f023214639807f18c5089e1bb8375216906e61d0800f20ee2f7c11e803703ee32442a6837706ea0a5c14c8c25031e09c41b181b9190a1aac0f1840b22d507de0fb8c2514b612145c2847f190a11b463980ed056a41c20fbc03714b611b46399083180a0a742fa86130a9a0e4400186f106ee1ba41bd83190d66090478c86cf0ea61d5c3b98ef9044e318c5d28bdf0b420bbc13f875103ee298a52dca5b164341dc5ef41f98ee617d406f87510e4207e47694a5b880e0ddc1bc823d14b60a5c153829d170a40ac6024b198a223fda558cff50529294612b8f3c94870bf414a434584a20d140744a198e0e054c2768342941b149c299863a93fb081410185311ed10406193810093ef08c4046910084ff17d4177827e9037132422a45fba19e26f2072c0e50bf51ebe3d78a43064228623d7c337063a2ac23c4cd4b1c360a6c6b745b18b6229442db8b2a8eff10640aa477b8a6a14bc2c9473f8a6214a42c846bb83ae43820b8c1710d760ddc1ba81e1001e41dc5fb8bcf05de27f460c417183c22fdc0b88c19056a003a0b8c6bb05de05c235dc00f0e7e000c1bb837b13ee0ddc1ba86bb1832063c15a835e8e7f003c1bc8377141a1aec60c82b506f20ddc50686bb18320dd44fe46bb84823122275c5650b090bde33d8f548583047c1bc82c085eb047c1bc865705831bf416b82db06162c62154c5a10b7d09ee33d84b6822f0bd415d811705ee31141548c57133e2d5c3ff87571df23134633827b19310aa617a82a905760bdc6228c4d18ce045c64c87af0581059e288851302cd113e2b8859485eb0bdc87a8c448553045c15d82f5042600cc1548b5685ef045c2aa844f16ae0bdc2ed84eb0fc240a43d2820d1df22ee464c90a50b7a2f942eec59d01d10bde275844f16ae0bdc2aa8037022e1f8481487ab05ea08343ae8bb903ea15c479c8c9d054630a45f480d1105113ae287851309d5113e2aa8037022e143c289844f05ea078c3ad87a9074e13ae1fb8f471721113e06c85130aaa00dc08b850f089e319c5b28f4717ca0fdc64c83a70f4a3be449a90a4889f144c7f185dd18ad0bde2888513009601345904117822e13ac5ab82f719321dec1208c290d76319c2278c450802144428984150e7e076c1068bb91b6e0adc62b841915151dee022804b009e0ac45dc473f889e311435d8c67193215542758b5720e6407a35dcb6505ed13ae2758c988bbb0fe420c8ec50f421c8c76787cb177215c402b8f3d12da09445f244eb8072113c11e8be516ca022406c9090889f045c1ecc0411fcd0dbe3fc8ef2822f045c17bc2f717c905561fc844f1d89045e64e85dd054e045c1b78b6518ce0e540aa855301121aec2758c0b0ef61dcc2fc82830abe1cfc17683d917711dee15380330aa61d4c0f2877f0ef603a45dc477f8aa60a9c019875303ca1cf408b85310a521dec5dc82511f9e2d5c40d8213190e0aec3438fbe8ef7083c10682bb20ce2d5a275c089054e00cc5b28c67072a05542a98b2905f631e411b82310b3a14c41288bb90e7e1d4439e87531dd607940b6820d09d51cfe28885130ad20f1c62b46bb993a17741538033022e2d946338c45090a326420087f30f561d1484345dd993a0dbc2ee82bb17162d94044803f031e02b44dd84148bbb2e2c5b28c67072a05542a980470112063c64c859f0ea23c1c3f88c2116ad13ae7838b5686df30a41208c9885ef08f464c411781c2037c08b42f58576084c1078b57009e32740aa82a9045a0a9c834865f0296321a154c13f171505562fa85f3022f302c5948c78814f103c02080a6820309dc32186910e021864275877b102a209415490390cca1aec35c803308ee150c08b87891dca0bdc17a81550b4208f41b785dd02021cfc77c84f50b79045e30c86910e0209dc27588250d721aec32188150cca150c3bd82a9207200cc3bf82c5173a083c2b2811706de177423b84f90202447c2c251258e3a17aa275c77d0f0a4492260c4eb0981462e1a78f9c9e7f070479f41678ade0f1a0b1c16702c546260909187839205328c2c1690d4e0c4a8c1c5570c6546062e983c30855058e0b1802a9fbb172c87845778aee14fa351c1691fb91a7e34f86a30a7d45fe2e587608d6b154c23486b50546137a8bec0c3085545ee2b6864f0a7d45e61288ed48f631f043d85177881e3f828bac19519151ee63df87b8a2e71c642f550a38b96428a8b8c041212d45be01e82c6a2db1084882516b8b423e128b4c16d0009459e04580a8a2cb064481151638bea0a7413f516180ae0ac28afc0d9058d4576044802aa2b70fdc7f05159810a022c3b0515780de1ce43e15155807a01ea8a7c5551e3700c478d83a68bf717ec140514d8996116c22b864f204d0f7e2cf83de926724cc7ec8431158d45261bc864d0df90bc604a82f0a26f018c89b51398b1e163429f4ea5802e008c054420b9d4a082a6a5c2a7053a352a89bc57b079544ce51d8a030c3228e2898c653094940c61819030a25714c42948596a24f3fd414750d5a1aa434453f861915c941a62a99068a1a3185c86846078c16181c37e4f778c9e) (ReplayFast.packedGroup 6 0x8c0eb801716433114052490f877622641a081eb109924260ea81d7041a3642483c1db1141225e1dd853d03b214bc0ea889705d20b9444a863510f60b7c30c887d03d6369414c8db292030eec0eb832b0432334a457c0170046029244cc1d903ae21841a0832b10ce3114422483f8a5e14d441f884b85c2164a41fc1d518490c9641f832510fe0cec427432586460c94423483f90f62284194884a864f0c9c43d88a1065622ba193c83f064e0cf443f483f912e0c8c46743bb91320eec480883f086220da480cc8504ca21c42178874907f3214438483b89e622321ddc8990776099441f883a91cb0d74590483f9132321441f48419d560d7a41fc43111c91aee38a85ea87770eec44c8c850d7623f421789008d7722646428435085a24221ddc3bb107e2264642843b0d7520fe44c83bb190a210421889088d7710bc41f43bb913209841dd88870d76241c050890b91ba1c4448888cd10ba13e4411490791323214483890b085e222a485c899190a16cc217890a920f098448789070142321a487c88701420d92483c1d51b62083406c8cf88d770eec27e889901821aec00c88870dda1b9413086d301420d7a1ddc89904c232140508c8710b20eec64c4859920e216c2718858920f13a4279890c87770eec42e890f02a62ba444943bb9132321481b879b085e1d2442b83bb120d326646b842f11b9321e18c8c87192222044288329118132466488847063e21fa648c31d066a213a646c88111be0cac4604c8783b2075c1878311035a1bb435d4c85819a175c35d4b918e062e4263ccdb3041a33ea443c169110d31ce144831698930e6c04e8ffe9767175c8864baf8aaa1b625d0c4911091294e189830f13e316ac63748f784a209aa473c19101163f6a469c51f1e5d22de2b28549041e161a410cd3910422ebc5d9489b8e0e294c1c046a587361a843529138910f07640eb86a7062d20f6066883c90db0334174883d818609a21cec959139a43144f8439b87360e7462443e191e61fb21cdc8f7174221b444388d3073622dc41e8eb504ca239c44d80bb0b8a07ac127876d0f2a0f82469c8d304ce20f2633c2e904e51cb639683da8da31bb4368471b8e361c641374c6389e22fba333c6430ccd315e371836c989b0cd41a14c49907a2e86218843b11ce2e8447b4afb8e122bea622c34d17c930a61c48d62984b0e242294c2186a240921cec39b073a10bc78e88e698330ce450c4c0b83621bf2602c2970c712fde2aa90bc97cb05741874bdf85460a846c24bcf805e153c78681e2914f08346e4488785b6229c43681db110d2f0e2a6901e977315540f141ff8ad207fa2eac0810b4617525d9cd8508de3a325d7c4a919912e861cd839d16ad05ce0b9816e973b0b4c1044b918b66414a5c5cb851cb608f46f34b85847609047044b578b961092590c1c90222065a54dc1c9202529de37e84cf03f11806300843c94e343144ab4a63885e274a4ccc4e509ee13bc4cc4a5d8b96340252dd10b21bd22c62aa88b093eb361414e8d4c93e714a45d949e9886227a24b7c60308b525ae314862d0a7d22c601b90550751201e80d88071aa611e46b1480788f611f471e4791896212ac4f942398e2e08e2378cd6f08ea35a235ac6b51b0611e46c646b588f6121474c4649846a08c42d583128bcb075c02c839b007245722dfc40707fa399a2c8cd6b08fa39fa05ec0c3017a0fc2141c5f50505152e2aa8bae89b7172c889449b818645fa1d8c8070bc904ae32b812a86c7131c88e43478d4a0c5a152c38d04e509fe2c7864884e302542d6823483f3181c22d41b98a6614ac2c841a7898e116a0b9c29d05460a9c6a4416f82de0a6c1508e1682df358c14c8d5081070a5c4fa407f80fe126c0b78c85191a020c612907717be08f42a7817303720ddc1ba835f06c2063c3558b850066078c3ab8ef9081216fa03fc07f21ea05c20b7c083184a06540b7417386ee0dec2d0859f17be2e84631416f83720dd41bb808306be3092041c07f02e2069c0d7831903f22e14041822702de05cc1384227a10a065a0b7c1b902de25bc001837b12d607ac4a9416f83f20a845c2408383f22e140dc837706f20dec64882a50066154c113816f0ea61d643ae87ef191a1acc2a58a77116229c452e8c732106301406f85f505de020a113c319215507e603f817103f2089c138d0851909089e03f817103f2156c1bb81b906f240ac60282990de206bc2708271044e1adc646427186321bc437486d2844f138431d8a990c06138c26d8a9a8107020c5ef41f999220ddc0dc83792056301414c83190de21ba464686cf0d66090450541b9837230140fc82ad170907e60dc8c05210631cc0fc8c8508d6089c612817301c20a5c01981070e86204435a8dc71921089e0dc82ab180907e60dc8c0503f20aac61241f9844e32440dc8c05210631cc14b807f02e23234359827103f22e12138cbc30a5607da0fcc5f308e207e2113c07f210a05c20fcc55300661894830816e83ef104c1d841f19d7e0af20dccb21037230940f8800306ee0de41bd82ef216d07c61208c8c83730ad45c28033052e06e415b8c910f3e154c3a987590fde32342fa907717be01fc0b880410006203c2d08c85032a104c6d580ad18c601f41ca81f8837341dc5ef823d191901fe64683a100fe0784602407f80fe3b243a9907717be))) (q (q (ReplayFast.packedGroup 6 0x2c40bb8ad91122000c29e802703aa223422d8da908823b1c447417782f213f489641518f261d243ef870d038207640eb81791f8621fc0a881d5086a36b40bb8519111213f4446889108ca1302193c8470776220481b879b0f2a1e4c3b68b791116030c1b9849b07a20c9c4488fc722590c9e27484c283e30eec0f881d903aa04ac447832705be0dca193c2671102218410783b1112a12bc6e541f1864e21f20cfc1570046005c0cf823d014a07640eb81791f8621720cfc1d903ae05e47e183bb0432213c19a832505ca23020abc1f102ae067c2db42c385be21f20cfc86104ce0b0c0ec81d702f23f0c0cf45b782ae21840f8815703b2075c0bc8fc30776075417283251b22212c0f5887c8587075c00f8017121201ec66941f182ae07640eb81791f860eec12281d511022184134826b19221c446c8838103d61e5443e876d0256299447f8eb51115055e0ec81d702f23f0c0ab81f11182324445781d703b205e47e185bb10cd07c60118017014a07640eb81791f86099c433819f077607540eb8d9103d616da0abc1f1065222bc1dd8245058609ac2dd8869206e055c3ca88730eda29944388f57225916ee0eb8d00858707c419488af04ce0b0c2dbc1d703aa36442978535199213661078de905d2164a161c1d7065207646ec81d51b220eec126c1eb193107c645781d903ae05e47e181f1063a0c94172885083e30eec0f8824503aa075c6c8826b108a07ac425884c83e307640eb81791f860eec29781d50a6a099c4288c91206e055c5e58d910f2a216c3b6869b108a299410788570b7637a20cfc2e5064905e61dd8245058609a40cf81790d16210c48882c3077613642db821903e209322dbc4f9109d136627c885083e3210c0cf81790d7a1364345885f03e2244226cc19f225909360cf868b10be210c48882c303ae37ac2d9890a83e30eec38383810f2a1db43c28a651eae231c7f48856833f16dc16183bb048a075c488885f014207c410c826f02f21384421853d033e20e427385150862236c6f288d702be172c26c419f877624440f8821903ae217c2db82c3048a0284137884302f21a44270853d206e1e543b6878514ca1e1c17c819f029e09342e084f10a2a3794482890d09b33f1c1f18425034a13647cf81968b6f0eec48881f10432217c0eb8deb0ede3a920f8c68b108605e427888c882f31a2c421891105860eec12281790f1607c42db88c5014209a20f8c68b0f1605e442f81d90046075400b878d1c2a36c472d81911d4a3c0c6b080d119f20a6c5d788a103e238ea3c6c2c30d161e2c460817910be210c72d84ff1196071c43c478b82f2217c48883bb03ae08646f583bb05860914134876f9222217c1dd8219108616dc06c80a11202242443741798d16217c42189110776008c00b8179109e086405280d91202242442241798d16217c421891105860eec0eb88df118208640a88fe91bce1e343c587850e921dbc4128179172220e446e88cf1055237e421891107763b8c3ca876d0f0a3fa446f823d0046005c05289110d16217c42e48cf802e233a46fc68b10be0eec0eb8de714ca231c6f5868b1086244401180170b66233405288cf9b56126a43bc707104520ae53288d68d17217c42181d903ae221c1878b2102ba21dc34588b914322132345c1d903ae0c3c0ae888710861a2c35ec4f9119d1a2e0ec81d7061e057448883bb10ee210c383814f06221a2c42f81d506861af442281eb121d1af638386bd10561e741c048cf89ce216a43bc2c303ae2c8445a885f1222075461282c3077607ac434485f9086244416181d903ae0cdc1a08c8d17ca2142421c911058607640eb88df10860c7419a88cf17ca217a421cb71108624441dd81d710ee32740f588bf1642233c10c8d01921203646694c9d922207540eb8c2496e30eec1618b70990f0eec622c24504d1244629e852f0a7214d487948ff803e14d41e64899823e0b5a44bc4f5107f13c447f43b1877607ac171887c86e70eec122826a864f07ac43042c3912e0ec441f8327077607540eb82c3122216cc42e889903d60dca488c2c307620eec0ea81d710ee233c0f582191b221fa61208d9c85870ec441f83bb03aa075c161887703d61fa4612490f847a36423f4c3bb07620c9c133883f058621dc0f581d703aa03641748c850ef62b2c276c23f1b350b0e0ec81d706221a2c6228887057e0eec2e181d50e0616cc161890f06e708ec6ce42c387760dcc0ec81d51b6238540f582c310e621143f484ed104a40ba1d8c3bb107e170c0ec81d503ae24444438c45164222e44268865117e21f427683410e0616cc6d8820f0761244641f832705be22fc43e8c870b662172425c52f03aa14d40eb8d91041e212c6f4485d877607540eb8db11bd6036410c8cf9041a219a41fc32704ce0eec43a8911112621740f588bb1642233419580d9107d2c860ec81d503ae0c4418786eb1f7521760ec81d503ae2c844668c4510ba0d04612cd91047a36c2590c3bb03aa075c10c832b1b210ec61d8902e864f0c9c44bc89710c10c9e0ec802303ae005c1938c2505ca32745908906993b0eec0ea81d7043236440f581db113f0b9416f889e984b30944338c9d19930b7c4324c9d877607640eb82191bb2326613b886385ca218a193cc2505ca0c9a643c8bf065622ca642c1d503ae08ec65f4c2583b2) (ReplayFast.packedGroup 6 0x211242bc1431925171642b84e30a1e28d205dc0bb0b8a054242bc7e90a262914050843112452146601848917f5211e27884e3149d211642287e90142144c42384e309ce213e58984311295211e2878513108e10c458d4847928e13c44a6484589c21bbc37386d29087320c14e8c02906f1d343438b868fd31fa427081b10a1e20dc42188e50a1e1fa4423884509c628fc0ed89e2908b211451e484d81b2212e01c8bab00f5211e54784e3151921160ed89e09087210c27884e31609210e58084e715fd20fe1538c82907720e45cc829d16dd20e6153829b182d20de3f4850f106320c4279913a90632654271899290571cdc0164825809601341eb481b80222eaa406c5f30bea30f45948bf88fd31fa420483fb18d91fa628785131e8d1f6e2588fb88f2744544bd478d81220514665478b83123b7a394c55108fe102c35887290fe5175620085d51d89049614a82910556220a005c00b024a12823c3c4111f291dee0b486a711060c4c1388f250d451de634d907e8047008c435477182fa053231dc5570c7512ae54084ab14fd1dbe0308b5a8ed71b8437686a50bd51c3e6ec823d1c291af6065802a8d3f07143ed4693812e02740be468b9daa10a489b464f8ab23a82005c49f187e193c14840018002002c0824647a0ea0ef22e8c58f0d4a173c0b542f583620bd22c5c08721d116268248a5f0d45146e2c5851b0b1100b601680708ae715cc875439b873625aa13fc39b04fd173e1cd869e8b870e6c8bd41638736058a2ddc39b1e8516de1cd8ffe82130e6c084459b8736438a2bbc39b227114fe1cd88f48a7b0e6c2e744d787364112261c39b208d11761cd8fd486a70e6c7c3434b87363ef2121c39b1ebd02be1cd80ae83b30e6c75c417d87363ada015c39b0055055e1cd853e8047221400bc0b106320eec1228023002e05f414b845d05ce0e2415a82b705b609ac0ab80d9015a07640f5834b117a22d438583810f2e1dac121820d09ad07660118017015a0eec297853503b208642cb84c283b307640ea81d703ba0d4c11e8d8f1a62367c3878483090a36642098d9286a707640ea8d3b1b46375c3878483090a37442098dba869702c41dd821911660d4c1a888870696213445c8c19116911760be83bb048a0b94134417d914a075c0ec80b107120eec122826904d6055c1af83691d5606c434e83770a5e14d40be85e71eb6165a0cfc54d105105f61cd81d703b202c41c483bb048a09a4135815706be0da475581b1035a06ac38a888706ee073c29e80270a5e075400b80d90bd620c417585770952050c25a867f08ba05f4760885911e6067a2bbcc51029914662748ae886a702c44598353117d136606f85f50ef1135e1fb83bb03b207540eb823d197e33446538ce103d6037c2fa8ed30eee1dcc3d4880d1dda203c66a841319b5130e0ea81d70983366c2e8444180321aea1b9c7bf0879067e05883191f5a23620abc0d902ad05e60d78c0a82af099c0ab819f0e3205e42f586ed05ce0dca0cfc157014202c40ca81d5076223e45658409033d0ec629785350b2d05e60ab817886e732a4058432782c231ca192c03717710c8e305881a85e703cc52140a78116029a161c6470d25093e0449030818b0e6c12283bb018909362d38efe83e3084c59b41d3837e166a0e0c70b1fc905e6058852f002e070405087ad031e46240bc853d004e3e6c41088e88383099c00f8535095212d41e68eb5014202c418c8ebb21a6225c7d6419f907e240a0bcc0b10a7a14bc15b867d0c69055e1dd815702f201d40cf8219111610b40508888833f05e40ec8dcf00ea0284161417981620d6c64341778a9a16e20abc0b106b60eec122826901620d6c18c83bb00ea055c44081031115055e058835b00ea0d740ed80b106320eec4518103115502c61dd824503aa075c0ab82f3122208646c880b10b7607ac0ed889f04d102c60e080b1033e20da058c1c110de10b441b8177016205e403a8870838310dc43783bb05e6244410c81d702ae10dc0bc81770e2a02c429e852f002e140c6f386d50da614543768de50d76407433d8ddf180a13ea0cfc0a1016105de1b982f302ae0eec0ec81d503ae05dc0cf82191b2209346ec419f82ee0bcc0ab83bb03b2075443081eb1b4209dc172887a82ef0b7c1798157077614bc0ea853503ae21f4432821909b236420abc0b103b2075c0bc8fc302ae22140508177063a070403a82c282ef067c0ab80b1014205e40bb88d500ea10b446b419f8736055c05880a1110a05e40ec81d71f860eec29e852f004614e40ea853504ce1c5c0e08f031e6e08641918577033e006417481d30ef6135c0f88d9b049e3212179c17903b2075c7e188c28587231c21688c4849f05e444281d903ae3f0c1dd88cd10ea0c8c0f588ad05b222ea0f8c435085e23f20e9c0c30ec1070646684351189067e4568435115105de46e843511a9055e1dd8c4502ae05dc430832310c505de0ab83bb03aa075c174817703d6067c10c87e8833f0eec0f5853d03b214bc0ea82e510f609dc15186391b4905de1618323113d055e643817903b2075c7e182e510fe241c4334151a06e3d0412740b1833e02c40ec81d702f23f0c1928c9105ca2202058c19f108e07040ec81d702f23f0c43f81570776008c0ea88af03e23684179832704ce074c44985c3107636b40a88771049e)) (q (ReplayFast.packedGroup 6 0x12fc5bb41b78092144456f82e7095506d6024851114fe0b9c56f41a9805e08343f341938aa2211208ac5330c7102e65948bc8809301240a180b900920a9c0c9874c817302e41db8049087e213c37a8b990066064c15d854906da196c0a5811504263e620c9c5110d0e12da05cc43f109e144428981931b6e059c4cf83490e9a045415381a901723ec41cb41a98a22144c64f85271929064e427879116f504564278b63054e2cd205cc84f189e0a9c5bb4049836a001408b81b7035209ec0a68193052e143c28383f70172210c1c183d504f610fc42781bd182e300c4058bf90092118c58a40b9836a001408b81b7035209ec0a6819307aa10fc42781bd052e144428983b7091202e4021811501d6305c60188510b8a118c5864489836a001408b81b7035205340c98489076e143c00281170a0e0fdc42781bd0a22144c60b8c0310162fe442884630aa601344148431161912260028117036e06a40a6829707050f560de8297000a045c603866107062e1a1cbc02f10ae40fa13dc27b072e04fc5c34397891209ec4278513027e20ec1ea8b990e9a0e5c2f984630aa63f8c4318b7b16ce01442b4872b16ee00dc7f9903e8e57144c3a68fe316f6001408b8b9f081a2e4c5bf859f0832191a244c13f04f62e1c427851307aa1d342448fe316f509ee21f884f0a2620fc330827b1fc61cac2448791854e317a395c84f087e20fc232872a84f7198442786e70dea1a2413d87908cc3213c1538c9284f71b9c42786f50d1220e40da829704f619841a448579e9a01c2427c005022e143c0da86cb109d06d60da885b10ae0a84799485790ae216c02782bb041e15240da814b087e308c4308c270066119442e8c1b07521e8c3929151116d21760029085022d161e2f08580836b06f414b8005022e06d45a38b4105420e0c59a41b590b606d40de8297000a045c2c3874d02860e0c603458790ae0a845c08c26836b216c15d8857009e084402381bd0a9206d407d885f10ba161c3f887f91d7a1d7411287ff057e0904530485d8422454242dc85d10af215c61982a1037a305c42d8b9890c7015c28548578546215a038c02f009608340384857837a2fd4153885b16e5210e0028525022d10fe21f8a1d13f60f52394cb29182d1abe0108236837b0a6414d8275000a045c35787290e9a06f441d47298e520a74002811716920a5c13a89fb108604fc4058005022e2d240c9814319261bbc0d8803f07120d7c18b8089015a0fdc2099071189e00742308b1505622f12394c005022e2d2414e88570dce001408b8b490dea12a434487288d5f1abc430c85d10bf2dcc0a18c27000a045c4fd8c230a1e013c84281911836141c23083f7027e2c545a3485d852e19f45a890088f2314442f6c7910bd9216e0758297000a41c408b484f832a1422422c29f177520de27c84e712e50aa611e82a89023271462946af8d5e30cc14c8c1690172d8c14e8b408fd307a402785570cfa3efa3c9cbe315e11d0e2448f208d5f0a741518bf48c4728242738a0a87ab143c288883b138a20fc5c143b98aa60a74357439f8a22143c5ff89c518c10dae7838b4c86af14442878c13138a31fa083c793132100160028357020e013c13dc20f0575041e08384e10dde1b9c36983570aae19f41b5839f0fd213841ea400584f6001428783b88bdb45444f7445f83d231ea223c41918c90ee64ac84e913d909ee1ab8511077211ac22f84470bda09ec4dd8b868bdb0d5c22383b908d62c922e2cbff08322fea223c3b908ce117c2358b77028631021eac53718d210521dcc357143a0e7c61e848108e62e0c0a18c74873f0f641abc10709c21bbc37386cc820f00141ab810716d90d5e271850f09e613c44ce4107800a143c27c889c800b041c00287e90142171428784e306ae24a40ed891c86af138c00285c50a1e144c2188a9303b6279a083c7e901420e7c1ab8107000a1fa405085c5108a144c1dc83d506b6213a1eaca7b03b627321dcc3b9152210c449343b986320a6c81b87950f0a3cb41dc843112960d5449743b996260d545594357800a171428784e707a9041e002885b0b8a143c083835717060ee45bf84bb07ab2a5c0ed89ec87732d945b5823d17250e7e287851310ba2c3a1abc107000a216c288850f0a262ca48608455088e2e642f6853716f631a41c98b7f10762a5454b8a910aa6139c1dc83d51df9041e3f4885b0146144428783571706430408343578e9a11a42338b99203a2dda002c005056e2112002c0050a220b9c25b4107973211a423f8b83073e2dda002c85b000a202c5cc8475170d00163f481a910b6028401180a301360a5c42282ab020e1dc41ab835d0b8a05b42878623000a1d043d387431926217c1fb86f90dce45440ef83a304e6313c83385ea8e8705b414b80050e862044431880f191e1ca62888ade8c47216c3a68b9920ce218c5bb80370e522e4a083c7e910b6028c1fb86e70dea196c3448107106e2e642a9847510c6188c40887a907463f245bb41078cb605b43f483f710c211dc43288670066041c3a087a710d20e9462748698dce1bd434487e901463f22433c86508ee05b443188670066041a433c7431022154c31148658a22143c06e84571735218e2f685f30bea3e8c60148619926301c24185530066037c2fa8e6a90bf2c8c2738b2690bb10c44a3485b831e) (ReplayFast.packedGroup 6 0x3ca2027c1b1080e0fe40348ca5143a3182023c1b1008e013c1fc806901720e7a027c04f01720d5a027c1b10aa200d424283a90f423b3c289802900023f8c023804f017201a4288850f073e25b42e284191021013e0d88193008e06c42a88035090a0ea43d387ef0f423b3c3918513005200047f18049009e2d941cf859f045a189429081bd083209ee1ee8009077908b602381b10aa200d424283a9000a045c359827b032a013c3d187bf0f561d740d8804903ea16cc289802900023f8c0338b65073e00e40448edf06d603441cc40b9832606c2023c1b10aa2011a027c0b917b900060348000808f01244774001836200d415d8349181a1e8c3928547008e00a40008c6d0bc21604116804f18e2197c0a58c64845b0aec107838280030aec1c18001041e0f5a000c1b1006a0aec1a48c0d0f561d143d08723008e0124615822d083200041de43498362101c1a443959926287463a41bd836215443d387ef0f561d140de8c531652064c5fd4383809206c45fb875b0f5200d47b384fb06930fe40348c6c837b06c424280350092001408b850f1dd62cfc26f416783620e840de846102cd06c60d88005022e104c0d89017005106c60d88c41029600a2124c5330a5616520dac4af150106c60d881bd036906c650e885d187a00a4024814b027e31045bb80e1088600cc84387410eb206c442e80290296310409f8b770886012450e8c3d01c2421c39e87c50a263f8c2ab867d186e19745db8bf8836f3b3461541b18576013c1078f2282cf2874629407d9f5a2802014c1b7005201a45a78005022e149461c807d080e31b203ec07d000a045c2928069187215540188049074e13ec3d5820d0eba2eb40fa8c6d048208f460f846317b101f600281170a4a01a461c8555006201241fb83a709f631b43d087ab042608343b9875d05762eb40fa8241047a307c5ec8249011209441188c711f220bb417d82bf22c62ffa034c005022e143c28989968053001408b852500520aec02380490a9201a41fc8037074e13ec3d0821308be31ec3918ecf193610641de896d008a0d1459e4069808e01245a582131e221d543928ef3189500a60148005022e1494024816700d22d2c61b802f08320e0c5d3834918960ff42cf854f03ce1d4c767896d07ba2f4403e81b0870700bc024820d18561ed43ae914318950d26625823d06922f42034c16700520fe40348b4d0aaa00dc20c83a70f421c8c7678c2b12da2ce459e8349811206c2034c3f9036e00a402480311d8a13ec3d5820d0eba07d4034859f048208f402483f91d8a1eac3a28167000a045c1a4841902aa003403e9165070606c45b38ba3020a09242428bc4870701240028117179a2dac1248105090a2fc20d8c6ef03620e0a1a4cba9183a31645ea406982ce31740db8029069201241fc8ec50f423b3c39184fb00d2083420c83bd12da147c0aa807d0dde06c45e08bed070709447c8826904620b2c1c4831286930fe40248baf1d8a1e843d18ecf0f7e0d24223804907f23b143d5875d03ea08f40b3848917aa02241db434982ce0d2420c8c5c869325b421e8bed0bb63b445e04029800a045c29280d106920fdc0148b5f07aa312a014c349000a045c05083f701a206dc29284a9009200a40b3868707062d2c61b802f0a9e013436c8ba7072a1edc3e143958ae210642a7859f072a143c289843d0bb6178c2ef873f1e7203a46278bd1101a08f43b4864712c2291c2b38694870706dc00281170a4a03441a483f700521a1c0b3859f013215341c183b797861eac3ae87a10ee6059c0248005022e2ebc0fa8241047a0edc5d48c1d17aa09441248f910462317c15f82cb05da458c5fd43b787ee10fa1c1cb4d006e10641d381550f421e8c04087230f7e2cf4615843d1672176c39f80e88053012415d88e10bc200a41c18ec509f61e8c22f87bf19360e6620c843c805301245a5882500510d260688005022e149402486f90dce144c1a484ab05760edc2f588e10bc22d2c1cc86d914ad12ae1a483fd01a206dc00281170a4a12a4024851302ce12ac5a58c370a9e106436c8a8b174e2fbc56182d904c23e42255c1b70d0e059c2be834907fa034425480490a22144c2a684ab169a00dc20c83a709f62be457e87a10c821c243358723103e30ac3b2821489572f0c3d5875d088e12260248005022e2ebc0fa8241047a2ea460e8bd508c706548668344888f0ff421fc04d033d0d26068834907f22d7c1eacc090aaa20a21dbc3f90092144c15d838309f6117c64d8419158d0e0e2a383f9104a084c7e24349800a045c2928c4a836f06dc5aa83490576001408b83b70eb60f541c1804917ee07d41068bb50fd2323c6498f65047a309c62c8be087ab0edc3ad8b5506920aec0b38c55005e012400281170a1e144c068908d188215545d78bb50fd2324c1ea83a70f461efc21f80a10822323c6328f6508322b5c4c3903b087910fe28785131e8e111c56343d58a1e144c1fb83f909650ede5aa8349057600bc00281170e6e1ea41db820d176a1fa4649908d188240fc762846d07ee0fe463a8a9f18c90ede1a482bb02ce3154026802f0092001408b851300de03447ec84fb0707423462043498092144c023882504263c442a4806b0eaa034439289350b0909ee6118b2917e906f622181bd189e2e6423089fb190506f6221847908c6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x134c22d428b8516410a474c20100550cae11982310a6243fa18ec31d15820cac55248df8e2a1b3a18ec337063a2aba46ec32f06760cf44c1477f8102168c3bf48db832a216a46ccedd00e506de0db909c91af3b640a648d581223fc2462c2fb051e14dc52a485b86d223141b241cb8396060404e836b10b5233e7d9802b119b22b419343679f7e41020d8c58d0b1e44b437781b106cd232e2c686ef03620d9231ac557073e18d2464c8911b0d198e30d86628b1700fc2c548c78ade44c2328c6eb0ca121ee43d844a918b0aac18b45bb812e16ea181c5ab060519462d786509187045c07785d091831a9c83e48bf876e02b2143c099014200ac1b28161050d22f608b82d585aa0502181c303046522ee1d28f9a91730f943b048b7958229e430c8abe916b12742108116916700041e648af8ace080a456c6eb05fe0b5a012c6430049227e361889e91570d9400c835e9153454c4e48a7113b921d612283bb0302027443a48a585a60502005cf25001520ce24084668db7119c2428e8e850f0a1c18b46539632194c0ab469f838a1a7c36d8832914710bc4a048a181e23e6a44fc6c9028122760ca8ede912f3f5c5b04895860206041b24893890a120c739489188f611f423b8e7a8cab12fc1e546518caa19440ab488f848a0eec1bd822f060222360be8116911708f466e488982c61372443c2370a6e0a52442c5a90281220635a8e768ce319c433c814090ff0a0431e487d86020d7a43dc301022d21e633b8685028121d61bd817d0b891276030849c90e736d44c44871826204f408b486f81121922434c0870149219e2428fb5190121962bc8b9c90c3022c1f880ad0a623d14105466d810e19b2105c1e90006045c0ec820a90bf1c4c367485d8e261b4a42dc2090b6e076408b4857a25608da428c54d080e213e30087e0908b06b40d28196904b2114412897a908b0cdc19a89909087062c0c1811686830d0419b833513350d06562834112f920fe21e87bd037b1c8c76781bd0ea1162604485ad1f1616241fa483b939e0cd419b895a8f631ec421e483983923b1a1b9c7a308320dca417c17d08c520961a08ac08793125c1e446ad8a8e1ab2408c14502660eda406c145101704cc08b47e9a02a3cf413d90cc828f012c2b2909e826b04d40a3811681530edc05447e781b6034c08b47c5835a06cc07c47b7815e1b323c8c5cf0eb11e363c689208c231bb41a9c61106a51e362188a2e8aa7154c01989c08edf153c2a98d8c836b06d454342c98c860b223b4c2a71cad1d961ab85968ba30a04148401f803a007c00d858d0ba11d8e2f390f08eb316a41fa474d89a605e23a0c2e30c0e165c2b682c08e7b19f415b83b28e7724b42188aa88e5713541fa47298862274a37ec92b08622a8210ac1eb04291be689189308deb1a6c0b546ef86ee1a940a046e782ca00aa359c9f5054e0a6c7144699950a10bc53e4695947212be2578a328cdf13e4273898a8cd70594330c1610055127624e90108c8f196c86884b109e23a52320c9b921fa26ca164c1eb059118ae0e586258d260532303c379023e045a2ffcca1062117ce441911c8b8b073c0608116842b08543b18fca8b37276448c917d14c50e8e2aa83a28b03031412f457384a209c22b3c05f00b6045a292c29f1ef5144e1ca817f022d11a6618829d17e5119e28984671afa11fc6b2446788ce11a46b745139af2361a288c091022d143e1538ef689bf279c27389ea800300043b744bf800215ca259c0010f1912ae00091268913000452d446f800229da0fcc00103f1118e0008a9a88bf000476d414980020522225c00113ed111e0008ab0858300041604443800244ba1eec0011eed0f5e0008b1687ab00042cd43b78002442a1d2c0010c0d0e7e00085fe841700041054055800201521ccc00122910e560008c5087070004777436b80022cba1abc00117b50d260008f788577000439d428180023fd213dc001202503c600080f084870004417422d80021a620e9c0011f4106ee0008f5a83630004121416780023caa0aac0011dad039e00080e68283000437e4117800206ea05ec1bf066219bc0e940b989622fba04ac429129d01a620c804d22ae10f2027c0010ede0f2a024c0011f1609c42d6809503ae01042078f3519163f0476580bd209205a40e58aed1fad00a61388f6c800b147c1ee4001809200040d880290a2601a40278fe3000a2dfc5bd83f908323b143d087231d9e30ac4b68b6716d6015c1a240058052050400281170a1e064428383f70a121aac0d8803701b23eac05c8c8f089618ac5f040b9800a045c0c8802901b23eac4fd8513009e3f8c03481b108c2059c63f8c6117ba10642cf808102a9013e000804f0e9901260348049009f04fc01440498362155400080290a261d345bf8fe307f22dec1d184190f421c8c7678c2b12da2d9c8b08b6a800301a40d88001080e0fe46364001809206c401a800101c211bc023d0b1074900060238513005200047f181b1006a0e84024804f045a15347b387a10e463b3c03480b9143a314c63084191856167c1ee8bb1001a2f9c1ca8443130102e603481b1006a08b47b387a1008e013c6388c8301721ca2116c047045a329205cc0df008e144c01480011fc6317c20c80490e461dcc7678c2b037a2f1405c8280845b287463f41bd8a46148413d40b9857e) (ReplayFast.packedGroup 6 0x34411e8741121e193c13880d91212193c11e827101b23b8406d85e704ce3b54120854f0b1a1c642ed80d1117a105c3008d931bbe2404106804b0db2009c03782971bde1cd43e08515087a37c41fb81950362192c0ff4601880e18047b340278116163c2c687190ce6117c8258b11060a060426a88cb004e05aa487c741047a0194132858f0e32034424d8fe31f26004402285e7065622f40018bd7167608341fe910f1d8205c245ec7190bce0cac06d82670b1a0f1c3258f931fc63b54120823d01a200041a4801f0302334c0818d908e831d04327823d01b203441328271117a24260018b3b120a05c245ec0651d6a1d04045858f0b1a179c3dfc0170f2206ea3a0c23d01b20904032858f0b1a1c642ed80d101a6099413385e701b622f43df81d51f223ecc32683990022006c02f85670dde007c82f80a10f5a1d0245ec00320ee2f4c39e8bd68f7f1efc2f3826704ca08f406c8eb5048201942c785db01a222f408190931b2624246d348bd81a2424c67f8cc30e7a33f23dfc5e704ce099406c8eb500ca176c0688407047a3b143d187bf087a22f4487820d121a365420c8d96921f3b143d187bf087a242c486cc6f0b5606ea485ccd90832335a484c24f037522f645e829709f505560aa8d08920f241c11d83b3120638ea483cdf51b3a240e2aa820d20d5234672a8e028f1f1e3c11d8b85080a37d2435c8d11b7521864718d08905337046e287b9883210f43dc896c81bb037471d41939a2234240c98d1683bf1dfc017914703be01bc39c87ab1d8a399473485411b75077e0ef820d1b7637046e28419109d1dfe6678d110a82345a3b2c1d5081e21823a0c1d501a219440bc885319a6377c6f088f51bc50f6e21e87b907b51cf61fe8540899b3364669917519b50fbe0458411099a0fba395c09f00551c8610d8508865f027c19745a381b232fa2a0cc2b08321ec21b9ccc3198a331c01b83731ecd0ec60178d9d1bfa3804106806880cb43d4032432f813205f2081c23d06b20834081406d87f2168c03642f39e9e10f216ad12b1e76022c1fa80a104361de436085570ec9086e1b48365055623020ffc3cd12120f1a036c0810832426c615406590d609941d8912b0bb60344032806d03d215c47c88ed51f66000c75a80110036017c02d82670bce1f9c16983490e56214c8a580dd81ba08ec6fe8e0107f2064e20c81558c023b1206ecdeb1c861dfc724406d85e601944358b5101a2034c06d80dd0ade165c2a0855700da05c46fa8dbb1d0208ec36c829d054e38ec14b8e1902aa35b2036c56f0b2e155c2a0826710d6034403683b3009608345d7907b13b62724197861b1cc501b6068886b01a6099c2f385e901b601b424d856f0b2e155c0c9860705b60bd40c0835f05aa0f3420890cc80db3e4c022806c81bb0344435806505e6036c2f485e704ce034c017826522562d4475a914700da39946fa8dbb072608344d7806f13a6086c10c873108321c844e18ebd1cd203740ff808b07ea0afc09288c080db44ac2aa806d076608345d789c91f8a0cbc1fb83f91e7639221d9cd9d047636c2036c555005e44ac5a88193057e181c16d8741105201b40c08c7d06be155c1fb83f90e620bb479d87731d16458c71141938aaa0ecc39e829705560ad40d48da31a76064c6eb42f380ca21ac13283b12256176c06888510476240c0f485711fa23efc76a8fb30006342467c85571d6a3444008801b00be016c13380db022e072c80283f71d8a1e8c3df843d08320bcc68b490390d60194428823b04ca03646848cf901a6099c2f385e901b6241c2b785970aae240c30382db03020bd41af83cd078e0b54484d0cd0822126a483c0db01a60ec45a8890315aa181c08f82db0e82021c6248c7d06be155c67388cf1a5e064c01f8cba92070ecc39e82ab056a34bc67381931975214606c8cde80cb21ac13283b1225608f4120885103d215c47c88ed51f66000c0938eb50022006c02d82670bce1f9c0328ddf05a60d24395885280cb214443582651f6608f406c82411dc20194022854f01a2101c414485383d2000c0e589032009214611e82410bb621ac06c8ee100ca2d4406888530ade165c2ab80d301b621440b88d931bbe37dc1ac8297053a0a9c6ed8d4102ab31f40aa485181a221447b384170f563e4c39c804500d9214e11e824110d6099406c8ee100ca3ad413388531b2608344ed89c9135e274c3858a750701214e2a7823d01a2101c48288531b292416025820d0c5d01964358265076244ac2ed80d119aa2cec66980d304ce179c2f480db1ece101c3d087a30e461efc21e841700ca15c47df8f911daa3ecc2ab812719ae006c2b381cb08323364179ca5f07ea1cac78790e480cb036c59d83b122562d44032856f009e0f1c2cb855719c20bd41d982f3056a33440c98ca680cb32fc0698b3b19ae30ac66c8f3b01160fd404f817d0fce01940b14903860a105444f8364920308f466a48fd847a335a435d12b04ca31ba00bc01710d50cae0eb858d06560f1c32586ee8f8722d40a047bd883210f43de87c31d9e1ce4761806c91eb106442848f39396277c54e89b091df16ac0a048c39f5a29e245ec9b7020727244e989af065e040a1e4c377060e230a181c0010792045a16ac3050d9a3d2a119c23306f20c0c18088bc84670de4119844b0b560b52269c1ab094e)) (q (ReplayFast.packedGroup 6 0x36403285eb04ca43b406d80d30b92171c37d8eb504ce176c06882830aea2154093801b0ace01a42a1856302a2075437d80d106e6072c4558169171a107a034c5db004e09941338eb500ca17ac2e380d905061bec06d88550ace006c0088575024e075487680d30b920344445823d0a9e00bc1cc83db0396401414388ab07ee104c6ff816903ba381c2cf841900d20bcc0ed82b7106d0f6e0ea86fb01a208f401783991be618040e58419115637fc0b48b8c850743b406882830a86158c1ed828702a2034420fc23d08590f6e141856307b603440a843dba1da240420383d1015b00dc05643d1847a168a141d0ed01a245041418287047a1cf46ff4287881e3cea141d0ed2282222c0688155847a24146f940dd806e1594056c20f0d59019675a802704ce09942ed86e10dd21c5406c8065015a344474380d1005e152410981470362274c4d789c9047602ea056c0d1015a03740aa815100820344705823b1cbe0f4474487b907ee0fec80288db1d35055600b80d102a239f470580310476397c62383591b121f9c0c0815506d20d947168297056e0bb406f8e9f10ce0a0a0ffcf3b1d11037605680d119be0374020823b19f20f4468b87b907ee0fec80288db1a4d03766958563015a0e4c68480170a8e337c068823b032633e40458c4706b232ec3f3818102aa086c1b4836519ce0fd414b82b705da167426c8d2e815b036c06980d103ae02241388c6f20be167429b80dd03fe01040be87e704f602b4209815107ee3a2474d841907b612ec85f8e9083ff31bc298905f042e06c456581ff0fd221ec13d83f7104a076c7ef41518a92040a06ed05f05da31bc29b859d04e202240eb80db01a603440c98d2b0082158c2a4817d0fce21ec13d830719f223746738c3b217e346a032c02701b21c543748eb504ce09942ed80dd00ca0542035c0d1030240141b48287052e0114035415191fa08f40d882131bf503762ed802704ca099c75a86e10dd21c5406c806501b6034c0688151083e0f4406e804d047a153c0818dff07fa1ef206ec41f0632037444543d18082103c8028f3b0fce14e41ac40dd8ac6150c020823d085a0f442078765099a32fc20480dc885b0e4c66c890b0b3e0ff441f441f86e60e6611e854f0482040c6f44373847a090466941dd847a153c6ff8e0d1c0e167c20c86b105e505462ed802704ca099c75a871501b21ba4032815101a223840ee435983561a4c42d41ff83560b441cc41dd809a08f408181ff1be5054648088e1080e034411e82411dc23b1466e8cd30c021e940a8890b1df2028404c84110436336c1fa866f0b3a16e20ecc82502ba0c720aac18105fa0d92032c065042e036c06980d1048205540ec821303610766637853120be390443d82fb188e405470e8d711b7e0a6c1ac415598de14c41388089042e075c6868d0f19da0ff443d901502fa331404f80dd841e23ca032cc6f0a62167482f82710112075c06d80d301a2153c120806501ba01040be887b04f602b41fb84130206391c72c841907b6139c1794103805e055206ec24104e2085c08181b10426037480a887b1c7223d472340dd9b8623d46dc4065848231bc298905f04e202240eb80db01a60344032804103b205f43f3887b02c233bc01583fd083201143d887d480cb0904138821701ba06c40ee820f06e6405443d8cef00ca33aa1b9ccc3080e0dca1d8c02f028d06c64e989af139206c44ee41d984e2075c67b8d1510f60ff42a081d9214e333206ecd0701ba34520a3c211028d0e660e788ae8657075c03b8133022e112c048866084ef01dc26b866b06c907fe203819e83bf149c2998632836329947a0838482ab084c3ec4151958e299c55a89d1083e1074107815081bb00dc032c4190c01009e2f381ff01160374327806504ca009c2c7858d0bb6034413380d9002e06c420b815503be0de41bb800302e207841068baf182226fc13b89c283bf03442ed80650b1a163c013826501ba3b540ff864f01161c6406c801704ce06c420b815504e206ec37585a90b9e3cd41fb80a11196241a0aac1df02aa16a42e783f707e506c600b82710116193c2c7858d0e320f1c3c8864b0362077c1a486ef0476000c0b8800f185e2ebc0c7829706bd09fe11d8cf883ff0374032858f09363e4c0088ec10bce019413280dd093607fc76a802701a2036c13f832b000631ac0b883f912050cae2c683c70c963e4c0278349003e060c0c0878f120d09fe03280db04ca037424d81ff1f263f8c013858d16ba21440ef804f0476007c0c08cf883ff3e4c00d871922060caa06ec02700ca163c2c680d11d6a07fc06c85e701ba022c32780170f2206c411d81df04fe000c6178171001e240c01f818f215d09fe03285e701ba16340458eb50b1e1efa0efcb5d037506c65f581ba81bb036c2f380d3004e07fc06c806504ca1c642ed80d1002e037402083ad07ee028404c81df0efe0ec4414820d135e08644e186ef0d4a06c20efc58d0e3209fa06ec065002e036c2f3826701a6009c0ff80d904ca163438c85db01a21b6411d81df1f223ecc32683990022006c02f80dd10a6082a0efc5db004e036406881931d6a077c435820d085a274a0c9c86103251b666fe8df519be38042aa841907f2213a13fcf911f66082c00f839883ff019413290770112440c48641b18b5e09fa013c06504ca) (ReplayFast.packedGroup 6 0x1fc2be85e7069218fc32b8077029a01e406a8a1f01a608cc2ab82d50ca1035627084fd01aa01f405e8fad144a198c4ae40d581aa12bc05eca2912ce292405e8a4c81ab281c54384ad140901e6061806080ef047c1bb81cf01aa01dc03c832b022e0594467407f823e099c1af869d039e1c5413285eb049a0c9c03f8ea30299086e13380171222003c0aa822d00da0bac1af869d06ee1c5410d834906ae195c2cb86950aae07fc366421b802e003c38a8ee9219501fe06a8cb3051501b600b8911039e0ad403680d9065e0532036c06d002e432a036c267002e24440078155045a09dc15a82b72256073c24d807f1e1e1a6c79a806d01b2027c3b8407f84ce005c488800f02aa08b413b8eb50936030c00c912b039e1c54361841114de086c03f87c284371a540908ec70dee086c25142778882003a116c71505ce0d7c0e582c30bd60ffc316834a8437131c2834155801e099c1ae815505d60de408f820a82ab055433f8687001e01d400b90cb21de1aea0aac017122203640c7862a805344ac2f5400f845a12a4133800f06d20b6c173836504ca005c0aa84e112ca00a410d422d839e003c5fe8267002e24441b28377045a053419781cf001e2ff4133801712220d941bb822d06d20b9c828826505b61a541b2850d02aa02ec865821b1eda0fa4637422d839e035403c82771015089630c868f1135003e050800e83ff13840ec400f83fe050c09b820b1fc2003a105c1810fcd07fe00b891101b2311c31541dd897e22ca0eccbef1445072e38c85e70cea1bba0dbca5d0bd505565f78a0f145228ac512904f12b905460c98126828f277427c8956824f33d41098e5882070c2c079829481c70c540b085d10621036e27c898881772664418406d87ca126a032c1eb0175009e1bb8116802f009c13280170e3217ac87680d900ca3b542ed80d101b6072c2ed802704ce01941328ed501b2005c38c85eb0b9243b406d86ed0b8e038c0688acb00da20ec58e831c80db01b42a4812681c702c41cd86ce81b7009c00b87190bd61724774814701b6034c06c806900ca038c3f3818102a20534081806082a312d456d4103856e1a2200bc027028e036413280651daa099c2ed80d1002e02c40a8804102aa040c56581b71076025c0be81d90fcd06de5658cf91cbe36c42a481b68207005c01380d904ca019476a85db01a2040c0e5c06f06e606c42a183b08363090411e8de882ab1c542f586ed11d9054600b80b1004e036c06980d904ca019476a85db01a223840a88097013a05f413d905f036201bc1b983b102a9054601388e1002e036413280651daa099c2ed80d102a2072c565883b19f2397c0db8db08397054401388e1002e036413280651daa099c2ed80d1020601bc1b981cb09da114a0e5c83b036e241471c41b78aca23620a8c02711c2005c0a380d900d209940328ed504ce176c06886ab0e2a08b477485eb18de1bb400c86d305d6297c15f815103632b2c03683b30aca2364035415180de0dcc10680730e621cd475e8ef92066089428f85bf0b71049e03683b3076233e2030c03f0729005e013814700c2025c04e81810fce005c0be4061804e019406c806104ca3b54565812702a10186013814700c21f9c0c081270206036413280651daa05440d8823d1b3506c61e8820f1115054613388a8824f009c0a380610fce0604081812680c30544081802700ca099c03084db0bd61b8438a801706b105460818027028e036c06980d904ca019476a826702423b1c0c081270242311c10d814d095214240a888f9032719bc6da899082a3255c4e487d30739051e37486fb0bd5049e01380db01a609940328ed504ce1aec22088ab05160baa081c02701b6034c06c806904ca019476a8267042e41dc0448c6f129e14c411680e310f61f9c0d881d908a5038e0308121079d02b610885650dae0892037c23d04823642036ce0b0476397a035c27f19bd01a637183d280cb009c13382650bb63ad403285eb0b92036406980db00d201ac7438d1121da37f462d86fb0b8203440178549042608ec0a38e431b8207542ba8855057e0044022801b00be159c03781cb117e1cc439a873911560fdc3b98ecf0f821fe4176816905fa3f1421e85850a362e3470f8e650836255438485210ac23a0c209828521423a1407184bc80d7009c06c806900ca17ac13290ed0b8e3ad42ed80d100d60a1c03680ad02a202b40268e89005e08ec3dc83fb1cbe0fdc74d8195219a21545658dd300de30d461540ad9a56345c2a4823b0f720fec67c83f71a4e06548668855159606dc667406d81a221440a88e0a80d7009c06c806900ca17ac13280db01a617242e38eb504ce176c0688017015a054487688e100d61bec0688e7d0476397c036857510aa049c008801b0ace072c80288ab07ee05a43dc8b8d1d1101b60268acb1ba63f1403683f703fd02b687688e100d603446958d090ac6064c11d808b1e762e3467c83f70142027c05688ab199e05a4105406b81a221440818e0a80d3009c03285eb04ca43b406d80d301b2172437d86ed04ce176c03488fd1d2607742ba8855024e0044022801b0ace07542a180d1047a090401782131bc201bc317806b0396401439a8ded0d56322c1fb8ef9166237e20eec02700ca17ac13290ed00d23a4c06c88fd0bb603442a1823d005e051c6ca4069804e))) (q (q (ReplayFast.packedGroup 6 0x1aa2314c0ef0521189e4de8641122d18962e289a68c43063c1b3461b8ade22ca2e7c5cf03f1183e21580cb1f6518061ab81568baf276421d89188b83175c2e045c993a210dc48c45c591a2090411e8de48b83033412f45af8e5224622d4c2510ac2169616c82688b47097c134459581161d622b0c25113f9151e13482730182097a2a0c425085215d214ac0ef05291476313851d0c4114fe1318ed48a7b022429cc255220514b62b38fb28a3f0dd4424449f801e24921bacee71d66127c2508579214d09ae1ba826a86f703bc14943138a7a1092117c311062608bc330426b86f609a61358268850b0a1415d45179f1610a2283cabf0afe2af227ccbef15710c6e82c831b151113d627184f115e510be2f58ee9221909fe13f842f08762512279c20f1cb113b61348fcd04e509ae007826a89b70bbc4da43418682292c512833912c506361788428830b06340c2811689af06240c0811688cf149c3e6427f92a210c458f4267806a3dd2077c0ef04cd086e10d8467090609fa266c69d06ad12fe4d38a390afe28da0d3cc770a6e069a25ec74d03fd12ee82b8605004f03cc0778027051d12ce54389b70afe2a12257c5a50b5206ec39f44ad87ce3b1224dc5a5110911a62d285a910f111062d585a70ce1107e20f8270809f013c511443d860e422414a442d8a6214a42ca441f9fae3b2a20dce751b02121474b43fb89e613c44c843e98dd61b8434443e79e161f2a1f2c33915490f6e48d89e90876246a1eac53d08550f4e4e88acf0afe2b321e8ce571ab6120c72843cf879e0a8414c8d4e879f384c14d8d5e8763248c2188a4487371c643774049974a01221ccc1c907a9007e46e801e872b11f44494381812e21d2154c54f05510de6385866686cf02c4349416f8c1a05ba13cc60504f10d661bd85c4869700dc81f43318822239a081c60d02050cae263840d0a520fcc010852b08b501e60f48078863f003c13442ff82c22ef217ac0f522990bce108906485ab02c429f428588e60a1215dc2bb11221bc2023c035008d01de20380768583350c2428e04857739cc73c84831acd0a2e44189c4850f0234259428588f22322141c3670b2d09fe23588331ce109de30790bf1069099e079811684cb02c4261424d92ae277419c89c884672d4c6ad829b1c1d07c67298cf303e238fa0f0c5af03c108b618f8aae84373a3c36d87c908cd08564b88a7906722a220ffc0f103f10786329814083b304240dd401f803e439c51541718b9a15d20b7c2ff051d059e1fe8cfe81ab132428240178e12186c3ee87da801f099c00b800f144501d61cf9008801f078406a85e90afa0764007801704ce059c03a81c717de13840b840d5801e0c640b381e101a901d603a816e83c3076400b81d3946212c451c4167801e005c0e9804f001e099c132801703c2073c007801702222fbc2708167184202843d741d3801e005c02784a9001e005c48881d3039e0364088862483b3005c00781d905ce280c198895e83b3076403a801702dd0766007801703b1078618c81e11496282c5f790d9142a13841f3884683c30ccc6318a0483b30b9c0e9ca3b0666280a0dbc69d11bd05c618c86d30daa1a743098a6912f105be05090ca82cf13d451d40d581aa2fba089c6290c5a0d2c2f540d589c201b638a90790da501965848213114d013e51d833912bd007e199833112d1003e00b89a7003e099c132801700da007c0b38b510bd2179c06c800f002e01941bc811f05b6013c0a1900901aa0b043f340d58dd60b3c46f8a0321aa05ba027c11f06f2073c00b8b690d2a30fc17a88c71622013a032c01f04ce0bac0b385e701b2003c132801701aa01940a1813702260d240b88b51039e15bc2cb82f7057a06dc00e800106160a520dbc1cf1f26126c588915909aa14b41858d1c82272d4400b826704ca15b432c849502e1019600780d5039e005c488826704ca2da434a812120a2044c08683b7005602fc1e2806482cf007c1338265002e01b406c800f08a501b60f48ed51d6a01b20aaccab041a34ca061c70b070101b651c8a2313f228bc3858b791e820e0200fc00f04ce099400b82e3003e1a1c0a58166803f0b8c00780171222099c132806d036e179c06a8171037616340e780c3078e0f2c027801f20a10356001820d1689007e0bf801e818719f4068849b0c9e030c0aa81e108d1030e8ac849b018616342c782e7039e06ec06a80a1013e0e543b841b7801e099c132801702cf114c76a817080db0b8c00b826704ca019c0b3857d00d9059e132801704ce059c0b8ceb500c9059e38c81b680cb288c4fc8a1100ca28ba0aac003168a2ebc0b840d58b9e16a479a40bd90820da203ec8550bd501de2a690010b7901b651189a713f20854508400f82aa003c133807703a601f42f3806d06be0bac32b82ba80db01f42be806d00ee12a4133801705b603540ec407d80da074c03b8137095205540078715002e099c13b835f05d6195c2f58ee902ce01f43e790cb017a021c0b4809f07ea3f9c20a40bd86ee1f9a03ec4e10d9601f48658779017a3eb4512895d207a289a0e9c077096e01b206ac517144628e488c8a1080ff07a410280798006074a03bc06d095205540078267002e0b9c33b867f06be0aec0ff87ce80db073c0aa800f0e2a005c488826704ca08b4036835f05d60ddc34e811f0436) (ReplayFast.packedGroup 6 0x58c19483ef0e42006436186c903c10ca618c84a9065a1d3c57a8ab7082a030c3cd87df06de0d942688a1f06d9058e12283bb092244dc24a861104bd05862ff8389063209ac3f380d30952003c0b0835f0022005404f816901763eb489e4151826e09ac3f381cf076e12dc0a180d3001e322c020909322e2149c295852f0ab6054417282df0712098410280270daa05cc259869902521d840b1802b22221e0c72c88f906510546849855b0a5645c40208c8b026e09ac3f3814301a612a40e7800f04d210a438686d5009e1bc416d82bd004a03bc09281508de31cf437880ef02d20a4a386c2690852003c068831902c20b6c55b874f15ea02dc0df80c30f361f7c1b783651156151c89b859b087a44643e98aa2887b15fc722436f82d210f2039c06b184a01cc83785650e720dbc71d40bb90b21cac05d46e792e2280c53c87d314fd039e09881d701ce21c4373844a8da313541f940fd936e27544ed80fd12ad151e00782e50032151a08ac5270229058612283bb02c1141e1b4835f060a1b32236c87309f107f623687ed07c207f43f14091812203bc1838886802f005c51844c584b22292221c091060e13141bd4359887e09141dd8359039e097c05f86d102c6007c2218453043627521cec12b04be09dc368821b003e114c1ce435388860d4a079c60501e513de1e7870c87a7347c1e985071f5a13dc4c6843513090b2654384b314da2a044db8a59036a0b22405c453025228b23e2c7c513411fa689f8f9d009d0b2638482c88d7b1664229895721ee1af479f433b934e0cec4ab448d94f22a0c501851912e1119e21a89d882c30584175443f9092097c2e08ada85fb397c7208e39087e33da0b2c205091a119a0b0c35f060205840b282fd11d23faa0d7c1af035a03bc13c461f8e9e0cec05b45ff871209a21f4c36105d6223c1f485fe87ab018c1e38adb0a6208dc1ea45458a8a187a071c1cf001e0b7c130838f01c510f657d8e3281c710f408180e28c1b183437d41fd83fa01ca30fc65f0c3d1f6e74f823d1c1910f608b80ef087913a64eb84e912ad1f6679382cf2309126e2f4849a898308f46ef423f9596130411f845282cf059c684400b987e002a3c8c04b03f50a8e151821a81f3008c01580f9014917463c885d0830f02ac01f81868fab0b941394101942629245258a050202286a3e7c085019d1f164d289ad134604044d547759956084c6af44f389e636b2238ce571c9611c46ad43d584be1f142c0408f811e0f52235c0e108d61dd23e6c7cd1ab90466791854902311f3614d8e1084fb1cdc13e40f98b6e03e2142c4a9050910f6048843c84730d3c11c425d8b4e0972269c6eb09a5144e01f851289b30a7c26c40178962005a37bc6f711691f2629c83088a7714ec21d88a2867f0cec19f8a4a8f8714e40a047c181d63fbc398828c86130c240a0418d831a1702194c95313420ca44da40f385220a3c0798f8c84bb097486b44ef84b609ba272c4ef09c91efe0e289128f7b03bc146476997be1da46ad43cd8ec2109c2e983cc8e831d0454247b980ae45522a0ceb30a81032e2148ed501951196232847d1c9d1ec6148817281eb03d401547af818e10aa3c8c37705191dfe01580c71171170e2e190268e53186463c460d851a183418a445d8efe10d475343e588aa2082100c20105d50f763948ae6800707a40018533209a0f72196c975086a23aa185c1c908ba1dc2065c427084a032c42a422d859a0b3c1858179022d041e083822d07ca0bb419681068f1f34b41068dd48e1b23c471c470584fe18644a146bd8e121c143868b2a818f031c35e477f9d522b32368c6e50da10a2e14588348ecb03bc223474d91320baa3a0c43b12491cf60b986988e6b083466a470b857a17cc410447388e61c2a398c60d16390c2e08b830b06f508b61168ac089cb2a5c2728a8c89df13bc2718a8e8e53139c57044738e5211cc23a8e3c8e53395c23f8e348623220c88e83108e17394472e84791c6d0c46188830f0c1642fa2bccd0b041a36f225eced5040a22bc2ba8579035606b425e84a68df718f4148811b029918a6441902c89a303d426840e381c60a3c2ec84aa81c70c5407181ad0bb218a2151cf2502e50a6615182991c51009e01382908deb3f5c75985c08de3435431b801f0326142472e45f38be64202377c1e90006062c0c185670911061e0c380a88913062c0c184888d5f30b42de448d840a01e434e81e90006081410188af00f2006c00e86f488db2e3c2468d7b08da35aa184c5ab06121abc22346e98bce0e6a2fdc0830bf62a1a36dc0c504d11b6621889868c7f012c2b2863e8daf1c547e642f3848a0bca057c0af0d9d1b4e2b782f6804b27244ed89bf13ba255c01289d48d4b28c453f81db13a9144604685108d273c4c3ab4689802a3fb2337c21b14fd19ae051809b02f9199e0988663876e408a330c0eb07ad0c8646082710d450c7618e8a23142e0c8451d404f904a013a0bbc47f0d6205da32cc4071ac1194e249846e8ca31c64327c00f09d9044e38c8023022518ae56e8431127d0856184862a80d70dcc035412982520852319c5a10c65193665a84851a4505de0bb87f2842b032c88b401f803e0852325d07711de2952320c3a711a61ab20bbcefb02ed18fe7cb85848c67153c78681e68c5f0e9422a462d926e10c4569462b8b56)) (q (ReplayFast.packedGroup 6 0x27e437815d20bd02763588ae68133263c55f8af118322bda04bc0410cda1f9a039c2cb004d01861668443022d00662d88b0b0b662c1a00bc281042a0502001c26b01b2003c001801702220b6c172809d0142025c0e78019013209a409b87e702be3acc0c6832c8033000c1728017014209a47eb800f0659000e00b81cf0006043c00c400380c202c40e78017013a000c04b8099026e034c3f3846302b2057c2db8073096a0ba4171845704d21ef401283d480e7005c04e8097016216dc0e780990142003c25b83c5065901860e78017013a000c04b80bb0131006608580188007005c04b80a1013a000c08586210b163c5c0a1836b01620c2a001c061002e073c09b80030cfe12dc04f80b101a616ec03980be800704dc00b81cf001e030400182e905c609a40698fd708c61ef439e4003818202c400b8137013a1f9c0ac85b7017e032416f8261071e000c25b40c9840209a2060c017017704dc105409f8416005a04cc77120a223fa039c11500e60984100407384d20b7c1024061802e073c0a68367070217fa00cc6210a263c5c132401784d6036403982450776030400c8017039e003c1248599034219f4030814d065e0eb409440738032003c84c82688033036400b81cf001e0324172809f016201cc0208fe12126322c2098099065e156c36a877101f60434261811704d2053c214804f003101ce04f80b1039e032417282db05ce0a5c092812f007e0ae408682ad076e130c015811704d2005c00780d1017601cc47b8eb30dea066c07181f108e62b7c17a837480e7003c05f807300ca0f1456f40bb92ae27548a989770175049600b809f0162073c06482e505b60b9c0079051029a3e0c1978adf1a3e058c032913f009e23dc7b7409f839e032417282db05ce005c0078319056a0adc828814d04d209141dd832f1fc22b7c1e9809e8193058400b81cf001e032416f82e904c204ac09240c9839e04ac0b080b1002e073c007814d1f06046c08f832f1a3e058c3f4801f019205420b1c26908a623dc37a832c82c30e240e7835f06d21a740958151802e073c0079051029a3e0c08f82eb04d2008c389832f03ba3f5c196412b81a60182094d0511fa6228441086a4824b41440a682c915be046c3b48279046503f616186fa813f106c04f40f18372402205dc7d11391024e86e86171379024604986d102f1005e06c8016804b145c37a40178286005c044853920ee034c0e7800f012245f409284b51d8e03f40cc814f01760b9416f83890ac204a401240bb811214e48be907701a6003c05d826911ee066c12280f100e701cc22940f1839e003c068830110fa235415b8f8b0a6e07f419680f108b6132c20a40b598de21bc29b80268123005c044853920ee034c0e7800f01fa049425a8ec7092a12440cc817522f202d404890cd02c6347c229913f065a05a40c6409181a641dc0e78ec702ea003c044853902061c7c05a917902560b6c04881608257034c83b81cf1d8e110c095815082c3058415e415182ea0baa05ad077011222540a880b502c9049600b80890a72034c83b8149024a12da081c10302f105d6044853904c20e3c0b5c9f102f10596180889f1f160efc0b54163811231bc4a7853107950586890863102c210542c49181154d058636286bf02f10546180889f200d049683b86770d0a21e4081c30d0c9503f600b80890a7241dc0eb80d319160104849876102fa149c294855b0292295463780e911aa0c34183822f04c221e415e80bf05d61d3432b83c6813f2ae45518989226a2b9203fc5551ea5005e00b800f033101ce05b8ab7066a1d3a012c45301f9000e76a857500fe000c2694019956e1d3c0df81750e8e1e5c81b401781a6073c0078143026e005c25a868505c619fc17482e704d609a43f386f500321cf4077802702060a3419685d10a56217c0b4809f04b23b042848358803309141dd867f0d0a19dc283910706d20d7c8b8889f0d8605a44f28352802f12a40a88019002e0b6c1728025055e01cc071c04f1f8644fa039c2690dea003c068807304b23acc05d8ab7065a1d3c57a80b707ee10f417e40bb801e03442cd40258032005c17282db026e09ac3f38143057a17cc0818025009e151c3678eb318ad009600b82db026e09ac3f3801902860af408185f301a6073c07784a905ca01cc759836d0dc618243678125004a064c284812680e7151c2298024802f00640a8813704d61f9c25b81430952073c00780bb0c6e038c16f8261071e05940d78073002e26dc11f8a02802f0cec11f84bf1472005c4af41298c3e1a62039c8e1001e03442298467136e269c03983ce81c709ac3f380d3001e09a437380e3085217046008fc3227e0f3c1e98f7f08221f342748aef0f25038e17586570dce09a400780e3059609dc12f861f043e202c5c440e38dce09a400780d105ae096489b83cf156e1d3c57a80b7087a166a05dc0190162054409b826b0fce053c0e783b7096e050c06984a9001e15740b082df04c20e3c25e80e3230204a405790d502c605cc07785d1005602ec04f850c817705cc00782a30c52262419f80bb0d79058e25987db1405038e135800f01c61cf20b0c14f096e12a413482eb0dce05cc16585c104be0e7430f84e10d7900660a8813704d61f9c0e783b7096e034c00783890bfe09141dd816105b60adc15586f50aba) (ReplayFast.packedGroup 6 0x90c2828003096a0354351815d06ee0984171802684c30a042118148804f0ddc071818d039204340ee82430a0a1a9c00184b501aa1a8c20f90f9004e108c43c424382ba0d542808ffd191208aa0eec18d01c612d40ae83770392090c28287130d3a0772121c10d096a05740e483771166174c3538878831b000c0e484b501c6043406a815d06ee30840cb90a920920d341aa818d048622cc1718b748487000c25a824308d23cd2121c81b079a10945ab84ee831b41240c6824305e208aa121cca3068e1bb479a8424831b41241bb8023109222cc0c6853118de328c3b5826c81ab05741bb84591b9e035485484571f361a9c4608faf0a6622cc20f40d588b20ddc06a8505098e0c5c214822b1166000429890d7079908ae212825d084d043607180e7800624ca071c1c90046038c335827a81c7000c07380e3019a0ba413740e781c60ba4066831e81c7039c0ae81c901c6065c1a6810d0d0e1942086c0030392039c0ae80e3032e0d3413940e381c60d3401181750e32193c33986e881c7038c12b80e70146038c06281b3096a0bfc22c917105d21384254800302960432071c0e702ba026c8b882e909c206cc25a84a900061bbc52980e308b2043633f810c81cf043c0ae837710e2042c062818f0222294c17187c11fde14dc07341a18e6a364a0c3c281034105fe2d08f09214901162d0872680130024022822b048a3cf203cc6eb0dc601e4069413d8dc60b3c2e8405f84a20d14134805b00be0e2c43d40ff832204aa07cc7191f9902460d98187015200e47e9402d805a38bc0488da5041e159407c8ce900e21ce43fc8ef31c6103e607c8033027e354207cc003012236940168e2f0aca083c2a480391c6217842c287f90eba303c791823d04820a5c6ee8e170f1622741278389204217fc5f48f0f0296094c30383e8805b000c0488da501fe33a4025820d005a04f470d855501f23c6a09ec9bb005903fe09f802c81f310141fc8e2b06623892016cd51005a03e467490671c3611ec0a58e2881f302446d2820d009603e41fb90f5229e386a07cc0ff01223694025820d229e101c718402d805a33a407c90f51c3503fe1d68e1a81f302441cb8da4805b00b406bc00300ef00e4163402d8122369471080511aa200b403b8ce9041a03fc70d80d710561d6a06bce310a9e003c0118d51006630540f2874b02e608f42ff8ddd0082408412980890f16223203bcd51005a38c4710854f0046179c2f485db006602446d28c1520ce052c70d8e29075203fc3d087230e8630ac7908e271c4a121c1d280d703b601dc2ce85770d29035e478823d0482377470b80390116035c2d68c6f1cda223c11b402d9c4203e470d813d1c42419c67480911b4a01446a8802d0e661d540bf854f1c6105fe0488da500a2354401981e502e617fc1c4824504e617dc0688f8e827b02446d2820d20ce33a207ccd51006602446d2855507521e843918c2b1c4a03fc1068ce9000603e471840ff806615541d487a11d7a17dc2a582450bfe05ca07cc0f9047a09041398ddd1c2e00e42d6908a81f323c407acbe902e5024607f8257182a024407a8ce8812303e471780910b32024407f80f91c5e15c4718802f04a237742d0823d0bb608bc70d85590b2d024607f82511bba38c411e8091001e0b8c37a878c812303e4717842d01fe095c07c8e2f1db2305412c8e3102fe06ec3418675005e09446ee85a1047a091409e85591c36024471287d70ece2f0a048c09109aa0fdc2088a35105a139c715417f982a1f9c1528116827b03e42278e2e825704f413040f981fe09446ee80f9047a38c207cc0f919d2084c07f82511bba09143ff87531d92152471885a10456002409540f981fe095c60a80f580ae075401c80d9027e04cc0a2881101f203d408b40ff8bfe090c717817f1aa205cc132816d01fe33a482d82df04d103fe019854904263c4407f827784fa1d6a132c5ff02fe05cc0018e17048638bc60a80ab07ee09946748f110eb61d5c3d48ef9192e386c02084131dbe38c47158ddd0d6e0aa2132c003102240d20bfc0030bfe385c1218e2f182a00fc0bf8869204602ac7d5808b010a0fdc6ee8e250476257c132838319d1099611d85490ffe1d4c3ab8ec91df215ac718417f84ca00fc0ea8c15039205fc2b3802b025e0eda132c00302161a22130c0030ccd090e2b882050b4a090c124c00304d9090e7188fb300b6017c00e801b00223b540ea8c15001e09241348b330486073437784d702e614b471586d51c2e057c12086228493179c3d7422f8a9a101c357422d8072408477880d700a9087e371871d0e9908562b38f308417155c33d81ff230508060858f5083ff1b1435f839f0c0107f686183e483e30f0402680511985078634e90b2839f418c7d486970d9906be11d89fe834308b4013419b8a56149c226417d804619d40ec839b06c105e626481fe82eb000c139416b88960c340b585a71ec1059605d814082c740c43e1416186fa09a20a8c6170fba431a098c141059e12aa095c02f0805039e098810f021607240eb812b003602341cc80e6825708dc11a80c508c504a60ab84cd14a9049614f8f7c821b13e41f085ae81f728dc21d892080f7005400e807a81c7014c06740d385a60812064c5a900c9030628186d4817f1f2432440bb8b5608d2050c7bd004e057435080b50629)))) (q (q (q (ReplayFast.packedGroup 6 0xb2072c0e51ac10ca61d0880702e623c2191cd331aaa45e469f432180063b4218fc2591f65017e135805e812f09ac04b425d84d609740b24265854e09920d4c54f0351069e20681a6862b16840ea428b80160a2a188c2410476351213dc27b22950c3e69a814b041a32b2185c0c7084d0c1e87b86ba86033acc13482090dea4412178c02504d10bbe19188208593000c16382f500a906fe0df90b885870aec1ca828509023a52152c3d108fa11dc72e426781be099a151c371090e2efa14fcf8b04e2461444b427f85e246147c5427d85a222ba13dc241098109de32f85450a42160a0d3c32b0f5a004c00a81a684cb00cc2a9827720d908be1fb8fe10b7d08ae00180aa843b09ac2894201843a21fa095c26b025503fe13580fe827b1bcc09e411b8236080202dc05b14a1071e0e380030f7d08a62a186408423194c45d41d58a9a1aba0bbc26b0cc503d62058176815f02c405740d39dd2172c03a40d1886e10d4492800f1509032e53e86990862127a04bc5110469023e1f9808f07d901de3848711157d011629d84f104fd00b66c680d31ade01dc01680f5197a025c022912904820a946b18d3d17d20344481404581a609946b7402d9b16034c6b781d51b1a153403b8211197a036401c8be91ac60904016820f1a7a3b44022402d9b1a358c12080cb1b0a034c6b7912911620fdc2008821050a3f046ba831106c6351c0168173057a136a108cd8d01a635bc109827b054a03962039128819736341088d8b0bc203946ba80d31ade101c03b829f197a06f469e868b0196310c6b9421180ee06620eac0d3006e35ba072c07701ca06646c540e59b1a034c6b7840703aa039465e41d581a635bc03b829e837b012c2a682111e3506be39787e081cb36340698d6f042609ec894823d0ae6351a069d0f50006034c65e81bd01a632f46c5820f0f7234f2069c0d304fa362a069cd8b01a609ec1528d8c81a7362c03b8213135101de03b8cbd01ca35bc0188d8d1ece1eac3ae84070a9a034c0f182a50591039600780e51a8e01047e08413011236341fb80d3081e35d42cf8077197a176c5e782411ac640c478780a51f5e361c5cb82a504f6362c1a481af1ae608ac20c84de835f19d478f40e581a6363411e89a681a7034c6c58077197a025e04b820d1a79034e03b8213197901de00780f51b1601dc02c80571ae634f4069820f037901de03b8d730586034a03bc00f00ed034e6b7803701ea362c00785db0ac6034c35683f71095034e07a8d8b041e0a8a04bc0f5197a075406982510452351c2ed8d8d0b4200bc1528097045e06bc6b781cb0ab23efa069cd8d05de17fc6b18571040a0b2c01682bf1f66007406981d501ea32f45cb85e70bd20d240b9802f0a9e09040f387530eb61dcc3d480e51ece35f46b785590b9d08a611480f5197a09446a38d8d005e025a114cd8d04520bbe2b8820505c61662114c0f5197a09141288d470b4200bc3b7823d04523b243a981e7052e113c0cd82fd02e506be1288d4704ae096476c8245172e0c2c1778d63057a05cc0d742ef81ea32f40178b970712135c1af8d8d0ede0a5c2d0823d03ce3d8c1144097847a168476c8571172e0bb4180825904ae0c2c01682ef1ac60c1c26b83f70812101c0558d87012e35ba185c2cb0a163d7400e84470d0617a47db43078a9e2e5c6b18c2909ae0d7c1b282970d563e140f34301840a0b2c01682ef0bfe358a17fc49b095d0bf60018be88593153465e87e10f561ce40388d3c854b2e5c11e82411a8e017c6b1429f854a03d46c58003053e09f456642c3807a1112152c3f71b1a0a8c07a8d8b0bc2083c06e8d6f01b206f607a8d8b0a92405c1fb916f1ae60e4c2b1840f1b1a35d42cf8ef5083206f43f84045880e01146a340f5a0ce35bc00180f5053f0fdc1fc829f1ae903d606b80f5082e419c6b78555006e35cc7eb8fd1074e0f9c69e40f5a0ce35bc2aa80371fc635cc07a8d7507f210641d387a10e463b3c615896d1a7a45846a340f5a0ce35bc13280031b1a00e404580f5047a09040528d471ac606242d68f8b1cda223c13840f5a0ce35bc7f18d730c8a000c0a58d85006e15541d387a10e46363407a8d3d1e42122c3e5841d0e8615a43d28ef9072200e41528d471f82104414283b0854b2e542d082a9214a1d4438185db0d1a1fac5f485fd04ea05ca07ad0671ade00dc2aa83a70f4a3be400180570562218c6a3823d214a19142ed80f485471e0469e429f8072459a13ec5e11b1909ee69e82110aca363477987f70e6e01c2132c4071b1904662b2811884c319ec31a40059d9e1c8c0268419000a0ef202ec8490b82017421f424383221b52104c27304d2173412f41dd89724472013c0270046072c0c6411d84a617fa013c027000607240ae837700720152086c25304d103f628190a8804f0b9c01381c905c6043407e8dce821b009c0869187023604747e982e905ce0b8c0ae81dd04f2090c18b86ed141a08242d14243831a077433c82e904d209542f541dd85d2000c139802707fd06361748174821b042c08782e9025e1b6c23140e3811a097405d81ba81ab05743e0830e804f038c0018023004e042c0ae837710e2043c0638932804f038c25a83770392000c08680d5031a009c6e785050d4e1a8c19083eb176621e2013c003021a07747eb871b01c606340e4810d03ba) (ReplayFast.packedGroup 6 0xd2a1d9c9dd000624644ed869f13a90ec61c78272875b2a1c3238a0a87571704882411b88a2046a12acf7304a90ea61468731052109c614b8270872b346420c8d1286a708f43194073808201ca18ac0d902510bee2038314852707341ca412385f6295404488c50a6e06341498c7d06a6005409183230f1505462588150851f0a3c28643a784360e9414242c181ba0b021d2d05d092200741ab8681096d0e0e08482e086cf115c4e28367003a048c42a82d6867f2a0c246815312e10b3e19f8820810b021410e42ad855a0af2159c54f0aa61ac434942af80461dfa154c02f22890a3e7e3850884b715441d54231811240d2098c2af00c212ea07ecefb055101be03783b2819f1b6448a402181fa18141ae835505260a3c00e80210d8e1b041ad87e5059e04c40b1820904b6033c277418d84a608c207ec605031a18c41c1829302b20acc0e480fd032d033e2e580ce870705747fe818d0c6214a40e48e6d0c0e12ea161c01d055906365db81138cfa044c0c642bb81c20e0a0f0c1e10c95090e79488d6831f063c1214285850a0aec16181bb1afd02de3c6800f016d036e1fd80db15cd01960328624843b04bc09d821c866f0cdc37c439f86760d92138c18702e5055e2ab827102ad0e760e89050873709542cb4221a2562d4405891830aae402411081fe81c7300412c80e2873300c42328470854b0a940184397a0f23c3a1cac15d069a065a1c5cf59230d0e0e0198bc684d7038c89540f18072060c02a407581e21c5403a4135810a021c09a40d384d6034a164c26b059109f6135827c870309ac406429584d60a52130c26b04c10bfe13582fe86f709ac408416b84d605aa1bbc26b0a210246135809082f309ac0bc41ff84d607fa105c26b041505f6135817c842b09ac10a416384d6058a05fc26b017d04c6135813080c309ac030418784d6061a050c26b01410dd6135844286e309ac262436f84d61ef21b5c26b0ec90846135821086cf09ac317436384d612221acc26b108502a613580a886af09ac45d435384d60dea1a4c26b0c3503be13580ee830b09ac0c2434784d6110219fc26b11410cee13584d683b309ac0ec430384d60c0a09ac26b02690cc61358654865f09ac338432d84d622ba195c26b10710ca61358566864709ac3f3400184d60002143c26b050d0c2613584aa85e709ac23741f984d607e2170c26b08bd05261358148859b09ac22542ad84d6111a14fc26b07ad0a0613583b684ef09ac1d2427184d60e7a02ac26b00a909761358ec684ab09ac1ab422d84d60d220a0c26b0281045e13581168453054c28c420184d61c5434d835683af2d448c141bd8006175a0ddc481065506ce7cd826b0bb20e920b2c26b02ca129c08b86df079505960d9911a81d7009c1b040e384d606ea00bc26b01d60ab409e81bd0d06038c0b283090376198400b82cd1159038e0de825501c5005e1358683055a06ec330869d04d60ab4075813d040219843ec8016837b0ab4075813d0276075c15681bd071e0baa0ebc26b059a01842888e6d04a609742f4873e81c709ac15681d704d2038c170838d00061ef40e5826c837b18f410085e703710556210853a825309ac11640e5807a457a06ec47908f600b2041c485197101262e58fd70c1d00c60188d53009243d46af4073881e459a024c0831aba01cc6558d610a9e00c46a985e10812010407287ff047a34fc0248d570b3e03743fa8ef90b721ac47f3802c81bb01cc65580e50ffe15f43ba8d61047a34fc2f0854f1dea13ac06e40e58afa01cc3ba8d610106357420485e10a9e1d5c3aa8ef90e4a0ac477a84eb064503766aa91791a65020e04180dd1aae00c46a980030082459a06ecd610bc215f40398775195600c46a980030b3e0ff45e7823d1a7e01047e040838062104c6a940738062354c03984130062354c001808300e60fdc6b0854f0062354c6ae840f1aae167c2f080dd005a1ac42dc87fd0e4a20043f780e50296356a072c47504ed037601889c71aa5020e10787b91a6501ce01890171aa5019e2a684011b9a1f5a018c03119561e046998d6100ce357c038c40700e1019e69980671aaa15a402880730f421c8c1b884871856355c0418031029632aa041cd5b0e8635646b0840708b2020c3228329052e180c860863b20122efc267885c8107358411e829f1a7d01ce01b8f671ac101c62f080dc80cf00c406b8caa806301c46af8083192e1e8c39280670eea13ec14b8d6100e608f469f8031000606f4699825101d209b42ed82290a361aac32d861913e600b2041cd6100e608f469f80711abe153420085b51aae15cc13882f31a6501ce03880670eea0392038c26b00ce0e840018d61010601c4094826d04e634fc1c6838f047a03940aa857100b6096479c8807065223c4140829700e504a6038808300ce000c6b0826d04e6094c1288255071a0e3c699815502520a5c0d4412984d60e8405881870252201c0b9854a825309ac2ab867d1cde0e7c39f812880e300c46b0854d0bb6179c2f484071ece1eac3d287391df20ac469f816500e1020e01880671ac2153432c8f670f4a3be40cc85db0bce17a4041815502ca34fc158c23d2149059613582b104a2006c03c8164810717a42f386591ac213ec8948297047a34fc044868700ea00b404181b710ad01d6135807480e301c4699432b88fe)) (q (ReplayFast.packedGroup 6 0x4cc163809115be1712048c069094901ee2be82e903a2048409981b7047e17b2037c055005a00a4008826307121c7416f81d1029604dc7f3857d0bb623842f585c702e2025c037823f00d609ec01b863e80cb000c13c84bb00f63f4a02ac055005a076c01482e505d2000c48c871d0862034c4e9405585ca26dc17482e5150e00b4014861304c60e2416f8003124a29b452c8643016607ac02a8665102a205c3b6877d100a202412582c50dba085c11d8219047a09d453986b91f862a2202ac2e505d21c24543402d80060ba41728029005a172c3c6402d822a3d54892402985ca0044131838905be0ba40e88003005200b442680ab01223f0482880a102e6280c0da85c4805b00a4172801104c60e2416f82e903a2000c01681110d122ccc4348edf054a18340e7402d8006008c335810f00aa06b40ae80a1059a05cc50180650b8900a6172801104c60e2438e82df05d20744001814b026e0a0405480a507ee02d40d68845065a104c2818029018244cc50189a7005a0a8463c40c180fe01bc13d806b0096083478d40b580060a0405280a9004620bc08b835901420b340af8173140603048888b8a802300e400840138a7217aa008c0b5007e0e7402080150022098c1c4871d05ca0b7c17480030052004c07180ab082a03545a885e702024024108866e81ab098c101871d20f217ac7b581c50c6e051c06a410196a240243d840e3802a1c7405183a90202038c0b980d301cd038e2728b8b1405004e174871d04c600a405a803f073a048402082df0022080c00a838905ca0744001801301460d8c1d485cb01a63ba407189b714fe0f8482e82110849004e38e82630052010401f80ab0822004a014cc6f21da00a2009c2630022080c00a871d0046004c4db81c50ba217ac8958b51041606440e98b57074a05920c8c4fd03f205961f08a7e80270054009871d032213f40f08221022a09e4069896f00d23f0c0b241e18e3a05cc11c812e832318dc28481730ef604ba05ac03f04c60b7c00a838905ca0ba40e884b715be3e0c7e980b50c1a17140c841d38bd609840e7c173019507162f385cb047e1e320c8c6950466280a0c7c2410c8905be001845c82d30004149412f825e0c2209fc0011f5504f655f8339131d04e66268a3a825f0a340b4836e825b3b54024411186f640d2087c001230d042e00090228077000409c812d0076000c14080a48213000461040e39f2a05ca05ec25901c6017c05e835f04e60c142f4817d06e20baa071c2cb02de038c7c840198b620062081c001201504060e6815f0002065a06ac9db0bf6189c01682a11cb9031e001813b017f04bc0bb40af815e06543db408d82263c3c0848396810b16bc06581db0f1901d6000800306ba078438a82d511ca3fe442281030411019654384b114fd000617f82df010a00040ae81c48003044410e82ff05be04440018389071e07240428f3705d204fc0a1812f0216043c01181ad018a031c046832d0322063c3e78fa7039e3fe40008075094e2b7c032408585fe0e3c16f82e9071204fc0a181110216043c0e482f320e203140d6832d010a040406a8a53027a02fa080d05f205604045c5905f0a2a1712080c63722661f140808c79075a074c14c42ff8216043c13480c505e7044410e42b195e6138c57342af8b9a1602154c46106950a962e582ae84fb153c15841b7835609f2048c003012105e63708178831b0d540db408d811a063214ac03705510a460d6829082d3003c0b441a587920daa048c1a5012105e6376817883ff155c0ff429183460dd200cc019148106de6e7800f004206da05fc163017d08a6044910883c309cc38b835b1ff23e9c42281e104bd071611c8ead231505ae44086b51ada11f4740415790da45fa094c5e702ad027623a809c80bb003c094805d02d60e2400782b709da1c5438c863682d719f47aa405d801e1e1c039808b165a0c64142805d0dfe1c7438a871914622b9c49b8ae51572071475784370f362b243ef843115a60f8c57084e70452400c4c4918915bd0176007807301162cb43c3828500ba3ba4316405d8116003c596878700e605ac14285e7071217fc14a805d143e0a4202ed16d0bfe0e24045816304be017418082d109460cec34482f2852b3f5c316429180e6022c5968787050a45b424e833b16663e4c1f1826b95ce2ae44c48c1915c105ae007808b215202ac40d842f030206242f385ff02d61bac432826b104e0fc437b841e82d717fc17f816305e60fc42e0851f1fad01f67d9807c82d317342e590c881cb1584128826905a20b4c165838f071a0ddc0b5864880a7003c851403d800624ea005c003052204fc01e8ec10a560ebc4e38133028a052c072844500aa014c00582bd05b60a5485f84a1082605a40ae86d515be064c728400b8f7203940a58291027e271c8338399054a0eec0b9800b06150eee36a89b915322b8c27986b11a490e6601e80e5029605140998291027e271c16484a1073229fc185cadf0ed10a46072813f138e0b9c171803d1d8214ac03d829102e60ebc05883bb081a0c2c06543bb807a3b04171813f138e0b9c295807b052205cc173814b054a29fa07dc00301f50816102826305d50ede33d82f703ae25bc100859885c315bc248905d078e00747cd852b0c162d447ee82e086db19ec17b856f0ada0db21a5c65d0f8e) (ReplayFast.packedGroup 6 0x3cc575404da2ee391c3eb8419048a3b54720401d8a9e33dc71c84070fc2044c3d087ab0f4a02742298ec90e461d7477c81f5013e37a42d0827d00120074219819e803b38e4229804d1c820ef42af803f079e00d416582471cc2007413c404d88a63d2408b4009809a00242bd8e40813f38e4203811308a60c84002ccf7005e176c72f854f000a38e420387e102261e9404e84531df20754852859d01d237a2002ce5f000600142cf8100800b000c72f8115023a33dc00285db01ca012c04f8251035236ba072ccf7179e0394229411d800a397c2ed8cf7005e37a40d885a106a62f3c08bc03f079d027e001809f0451001672f8003000a02740d8808900e6004c13484290b5d00160018e5f022a0014080c0731c8d001672f854f0bb633dc2cf8f05179e1fec22981011e9237a4720808100090456039822e806b00c408a8eed0f561d742a88035054e247c04e81e4822b00c477687ab0e8a12140018e5f054e247c0d891690461044e894811309f503fe07f8030822706c4025c0a1052e00c41e782a705223984302804b1f4a0c8a025c2a71cc2076c14b804a82030b2c2b0404b809639b41a3900c809714f40448131071a012c4f8823504de0cbc35d89f2809704c405080310112153c12282511b5e0404842818b1c721a2481a840720ae2d6467b81af0095040609880891cb210240808e392212156c0108aea8203396404483a109020e8c3d08ebd020210547c5804b04f20724344404b8bee390415f828903f617940258cf6820342a47c4905719ee0afc3c840fd8c0a39b429483470c7103b61948344813b114c72f81b100f3094403c80b8808703f43f9403f88a6010c72f8e39080e027472080ed000200fa076c2970c8a16a40d8403f807e050c75187bb1ca603b470982a91c9902762038ed522f2095c0d88645052e0872021c043212e002c72f8043024e050c7298fe70daa027473040eb801e015407540e3846e082206ac38f05ca0b7c2e8405f80be048c10f40d3807202240118253070220bc0c190068167008c4448faf1665020e000812a80ff18ac19b878c80eb0ba4328406383920cac1a44051816601441428d3701a6084c03f80630ae23b6402d807501063e4479882510e16061405ec0031665020e03a828505a630fc16e82ef045a166203ac57100b62084142807501aa02f41698c3f0106096418f8367003a131c21381b2817b01d406a88211f223cc412c801d01060d5c33a839d05d501d62b885e90bce020c16986750409018e069821300fe05ac142857b1daa3d24759901500ea016c031800f0a7e0b6c05e88070482280a05ec1850179018e06a857b00b6081c031886510420a140a0817901bb0e340ba40d381a6342c656847d1a05035600183b08167052c059408390420a1413b8141099207f203fc41b01ba1642028c1e9041a014403f808301672084142814500720b22041cd0311f615e203fc07f041e08340f4814b061e0f8414a8d070af21a1c2418d05033208341078d0705c233f42b483931a12179c2f482770106116422a8bbf19ca12e467f80b30bea167c20c872c810708341078d070bd20b8467e856903d2121c249822d09924474672808305da03547b882550b2d03563618f2119d61ed43ae8f1881070e4c26c81250b42167c3bb81a119fe1ecc5b0841703e1014606e820f041a07a40418051033205ac203800317d203740714051806e037410685db0bce17a4028882102d6034c13b84071ece1e9477c827d05820a1c06a80e3900e1da40c740d590420a1408e8163028a0e04167849905e9014601b81bb041a07a40a583e104ee0b8406a8485197632dc65784071ece15a402884ad0f42106439182a31961035601b8d131a5e34a42b48051080e3d9c25687a1072a1c8c15140838836052c041878e81a7037432640c7803e057418d40c38052426205cc089017103061bd8f0681770b2c1618246817314f413480bb071e0502009c71d002502d6061879910320de2052c135206901d63c480dd0d65019633e8065000606e43ea900880cb00540118064802b02d416d82b9005219f400a80b90392090c13480a500e902e638a80290006008c33e80150aae184c2be912b0b2e0e6c2b782010d3a170c56f846d01a6030406380b9126102d633e8557176e155c014867d05d6047c14140658cfa0192047c2d904c63e42032c55703be29ac032859281170c440184015802a023c33d81d7014a105404580b481a72afc5568d77131d031e33490db103a2aec4bd87df15f503063c98669103e1e744bf90db037e245205ac08f0cf6155c2cc8763005202d4134408f85ee19ec0ef80e705ee14d4299867b22561b4c2ab85990626080404740159fce0db400a83b6817f0cec1ac86d4816b008c1c1912b0e2a155c03281ff0da60e6c10084151fae1d62059c8e302cd02be15682ea815315bc007826907560822052c6cb0441028600080c6812f255c4eb89c918322772048c01104d101ee014826880df17240078d1e80cb17a4094405598ce008c02a81130e2616342c780ae80ab044c8b985cd0bfe0c1a016d111118500a6008800103a2000c05f401184c60e2438e82e505be074401480550afa01bc03280110bd641e42e38f6121f500460378055005a098c1c481d10022053403d85c4802301bc02a857d005a00441c482e90006))) (q (q (ReplayFast.packedGroup 6 0x4254173912b05560b6c000801104d20bc4157802507e9008e0068001002200541b0400d800200440e4802702ba30840cb808d0136028c01d802305d609a40868257119a0312005c001002200b40a58137002e0aac0e4810905ce023400680a30db60094005826904ae033447c8036804b046c25b40178002004401681c902120b9c16d8103108a053c18e80010c9e09a4372802501ce01b405b805900f601f404283850146190c3488795002e06743c2827505f20af410b861304be02d402b84a91f0500b60008011005a0c640638102805b00b4046803b0676028c000801106c203ac17590790c9e09a402f8327018900b6016803900a601ca016c0010206057c422801103923e0c254802d0c9e09a4372871905d6029403082cb04bd029600587cc813f0ba425b409d8dea00f204ac19309f1023617e85ff0b9a0e2404680f905ce05f2046c5ff109a0e2411581810002062404680cd01cd02360a4860707160d4401280e68007000c071402f800600ba010c0030041022600180ce810b000c39d407f800601fa040c003016501f600186fc80f7000c315405580060152039c003010901c6001810a80db000c49e406b800608a2011c023105d019e00180f080b3000c37c404d80061d02025c0030e09011600186888087000c0bb403f800618b201dc0230cd500de00185ae806b008c0e54033800621a200ec0230ee1005e01185b68027000c49c400f80062452006c015073d001e5a180070afa003c675803719f2101c0328cfb001a33d423f825b0d621e9c02187ef19a60ee4671801700620a9c407851d0a4617bc2f880f50bc6177c28a8a20801b001c0078ceb19f2101c0328cfb0aaa00dc1c8801d082233bc01983730112004c01a87f319821e843d58ecf0e8a1d740508031054e154c01d8ce3020a003407083df03ba33c201dc77301be14942fa81f30bf100ce203891f014200c200ec007001e33ac67c840700ca33ec564801388f2121407f8cf2801f43d4003c0070076004c034800f000a33e42f0854900823f0429e8229002a01cc09f83f7082645cc0b68cef006233d42cf801d08a6094405c401d856633ec2ad908f19e211ac14b829b1292338a009c00f000a001c01d8cf90bc228dc02080891f8208a4039813f006a0fdc2098cef006221142298cc119ea167c01982b3012a33ec0098a550a6e0d1c08c82971ff5004e0098044801f003c0028cf90bc228dc007800519f2178401a801c807733e4675800500e2330401a8ceb006e00140388cc1080e178400385dd03a9001e0028cd3000e33ac01b8cf900d6178417d400799f20f64002854919a60dcc2f0915b000e16842de87fb0ffa1c9467d803f0096158c67687731d663d2415f8ce300761d7c1a9404b8b0e001201fc5490b4216f4401875d0f3e00c432f814319e5001e00285490b4216f43fe872510061d742298cc11e2a1d2c60785650062001c0bf85830c2a2df467d403b99f60a5c14e82a719c600c4165819b000240ac0fb888319ea1b540c9403580f20dca017cab5086e24c200ac02f0e2a003c59980151dd23f3435d878d0a7a123c2d7807d0bfe08fa00ac02f001e005405584fd08221384011807b0b9a098c214878d0df2033c49c833502a60d0c0ec8076805f00a438a8015032a3cdc281802304d217347e681d901ce44ac79a8428802b00547d3803f0da9005600a800f0156003c00a87150046063404685ff031206041ae90a90b9a012c14f8607023e095c16b8035143d005600a839721ea005436a8389014217fc787824f0e2a1de40178415019a3f5c37a85c10af60b4402e80bf09522e8410d846c802b005401d85ff00d9012e01482ea807f019435d403b80ca1b5a01ac715002a3f342ff4021804224fa017c595082900ae16d82f08043003c01580210c5600bc4368fc6805f00ac38c800f0c563ba42c6837d005e009c0b084291fae3e2c1718300805f002c0178af2805700ac01a837d001e18ac7bf8268806b070c1c3879b0fbe2bdc158881315cd00be4c88153027100ae0078021927e10dc568401d88a62762009cdcf06aa008436a400b89ea0f72004c0d9014900160098009000a002c71c85550006044442681751cbe09b401d816d07ee07340d8804b04a600c401a814b1cc2394c098847b04ce384a009c009000a00e400580031cbe06c40448fc11dbe004c06982688013001401c800b1c7200dc001801d0012176c0348e5f080e07542d08de91f823b7c06980b8803b00ec0024009800a002c71c80310a1e39840a58e5f1ca6101c23d864509ee0a5c00480fd01ba04c2004c005001638e401b8e5f1ece1e8439184070c8a0a5c018814b1ca611ec27b8de90012390414587811c9a1d0c6d740099cbe168400480050296002c71c80311ca611ec00184f7006e3d9c3d0837b0072155405880591e9200ac6d7814501ee03bc72681551c8e019c2ea808103da07bc2244009800a002c71c83250eb61ea401b8f671cbd001672f800908a60074002800304da01cc21483da801300742a7800519ee00bc001803f13b23b446f481b10b42078c3a98ec91d9e002469084390866039201fc03f0062027400e854f000a33dc01780031da237a404f81e70ea63b24767804d01ca08bc20480a71cb205b40d382bb1c990396001896d0201027e0188297079e0a9c165819b1cc2) (ReplayFast.packedGroup 5 0x142ff8fd7085215bc02e400f802a002c0098017003a007c015800e803f27244ab814710ee270a00ecac10e220082007c005002a002c0098107201e019463c8b69002e071c3589019001e00bc00f88b6801f0dfc3cd8749003a003c4b884370c3226144c7801f8822055a00ec3b502f62aaa00bc015020e0014032803700f60164044808518f2403c38386b11045004e002800b002e179c01a85e905d61f6400a801f000a01940098099012e1ca419f401781420054002800b00ca43d400b801d1fa6201c115803f1f8e09aa00ec00505ce002c0e3857d002a04f40a88340802f0b9c00a801380ee00845604011845e084c1078cc70802330a002c005000f000c1154005800a00a400a8003000e093417383b2800f0054014800320f2001c00880410826322c03580810066064c42d81268023001c00e802904d2028400a800505ce000c83c806905b60aac15b836500223e0c028831701922b7c813803f08520f0c02e40118952004437a80cd112a0522008c07b00b243140444007802a00a4001804e800b000c0148015003e00540148369002e0bac15f80110286004c2ed8031000e00142a480ad003a276c0128c0102e626da012cdb30126099200ec0050426001a00bc029002a1c6417180f922e63ba40b88003003e17fc00b401180260ffc01480110456028401480111f063f4c0099079002a007c00e8413081e45fc26e81930049007686a80db003a0a3c01b802380a200fa00ec2851a52088c74e4013802a01d431b401180020e2a005c1750007000c0ca80030392019c00582e70006015427080010022007407380cb00b201ec27f833300261a3c44d861d007d007638c800110da172c774842b0d0e3e0c031400b8392002c00180670306007407382db000200440378269019a1bd47eb806302920cac56f80c8803b000400184e10022072404d80a3001a019c00e84a904d203345f780588017000c00080110016008c27f850309c210445ab807f004b032c03680590026089403d40238006002c281800100220724208800d00ce1a2c134810d019a02a403f801788a600da006c03b06b1002e00080111eb2039c0018001002220f41ac400380020044006800b0206005401182e3002e056c0af8015108a44ac5a886a9045a0b4c00140238002002c4228103001a0724011871905ce04bc01280650d0e05cc7c180cb01ae3c02012c00b002a005a011c02300020044005810302b2005400685cd002e01942f480ae80470004048400b8046002c00a802c8017008c1ae800b011a0c5401d810e804700340e4802305b60b9c8958a55011a060418a90f50136028c01d8215021e)) (q (ReplayFast.packedGroup 4 0xe040328227046609fc1e7806f15960064008857f0029008e129800a802f0b941a68b1d0dc2002c3768be5000205a40e68187019a005c032803701ce104c011401785d20d3458e86e1039a1bb45f281870036002c0668257003a18dc01b8017016e01ec19e8ae2804b18dc00dc34f0d3a3dac005801b004310a4007401b8822006a001c003013900660018018803f000c07d401d8006013200dc00302dd005e001804a802b000c581401380060bf2007c0030079002e0018248800f000c0ba4005837a000e00280030181001600290f5000a001c00786870952005403d806d0e0215f4014800b038e01641c38a690f32186440c80cb03820b6c03e40078026003c01480050016001c2f380830952019400a917f08563ac420883a70129004e014883c801f004c002800f0ae2005c02e868a802f00140078065009200dc05090f50045004e007801304c617340028ed900ca01e400d801d057a05cc00b8a02803b00142b8805b0bd23b6412380bb08c602f200bc00500ca0af400b401b800204ec0214017800a019400a80a1215a05cc045870f136e037c87a805101a2011c13d4013801e00140328fb31f2204b400d82cb04d201c404781ce801f00a40078017002600da00bc00f002e00540018368802f0014032800f21ea0ad4028803f0027) (ReplayFast.packedGroup 3 0x580070006003c2e0842900023e2a001c003000a1504007400585be001a001c007001615cc16f800280030004041800b000200141498009019a3f5c1ac8497013d0026002829301ce10440104005800a08ac0068f7f0002002400980c3003610a42088193003e23e403c8b8a801b00dc000800d017a44dc0098f9300120e341c78331002208fc05b401180460c34181400d9fae003a000c00102ba068c0d58043010e3c1c7c140018002030402282e503a20b7c050801d001a004c0b9860d0a7a0352006c2e505d20092000c2e9003607341a681690002005c172801d05be0e3c076853d004609c40d2800d04ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28441 : (runProg 6 (evenMask 217) (s28441,get4 s28441 0) p28441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 53] [30] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h40 h48 h70 h76 h82 h84 h86 h88 h92 h100 h104 h106 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s28441 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3814,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z960,(R Z5329 u86 86),Z960,Z960⟩,⟨Z1930,Z6426,Z1930,Z1930⟩,⟨(R u113 Z2943 113),(R Z7466 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4270 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1259 u17 17),(R (R Z5545 u36 36) u100 100),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2154,Z6670,Z2154,Z2154⟩,⟨Z3114,(R Z7768 u118 118),Z3114,Z3114⟩⟩,⟨⟨(R Z481 u12 12),Z4610,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1481,(R Z5801 u106 106),Z1481,Z1481⟩,⟨Z2384,Z6842,Z2384,Z2384⟩,(R u63 Z3265 63)⟩,⟨⟨(R u70 Z705 70),Z5146,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R (R Z1628 u24 24) u28 28),Z6146,(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R Z2668 u36 36),Z7164,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1032,(R Z5362 u86 86),Z1032,Z1032⟩,⟨Z2016,Z6510,Z2016,Z2016⟩,⟨Z2988,Z7604,Z2988,Z2988⟩⟩,⟨⟨(R u70 Z288 70),Z4374,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u18 Z1305 18),(R (R Z5609 u36 36) u100 100),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2237,Z6708,Z2237,Z2237⟩,(R u127 Z3163 127)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R (R Z4789 u36 36) u86 86) u100 100),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1504,(R Z5844 u106 106),Z1504,Z1504⟩,⟨(R u49 Z2515 49),(R Z6876 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3317⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z5194 u84 84) u86 86),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1712,Z6250,Z1712,Z1712⟩,⟨(R u49 Z2707 49),Z7321,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4038,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u18 Z1094 18),(R Z5388 u86 86),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2084,Z6552,Z2084,Z2084⟩,⟨(R u63 Z3024 63),Z7702,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4470,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1355,(R (R Z5716 u36 36) u100 100),Z1355,Z1355⟩,⟨(R Z2318 u47 47),Z6768,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3210⟩,⟨⟨(R u76 Z606 76),(R Z4876 u106 106),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1520,Z5980,Z1520,Z1520⟩,⟨Z2541,Z7072,Z2541,Z2541⟩,Z3417⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5247 u84 84),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1791,(R Z6288 u118 118),Z1791,Z1791⟩,⟨Z2806,(R Z7368 u118 118),Z2806,Z2806⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4190 u84 84) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1216 88),(R Z5447 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2138,Z6608,Z2138,Z2138⟩,⟨Z3088,Z7731,Z3088,Z3088⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4554 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u92 Z1427 92),(R (R (R Z5769 u36 36) u100 100) u106 106),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2348,Z6792,Z2348,Z2348⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z656 79),(R Z5080 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1548 u86 86),Z6026,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u49 Z2596 49),(R Z7126 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3506⟩,⟨⟨(R u18 (R Z886 u17 17) 18),(R (R Z5278 u84 84) u106 106),(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨Z1897,Z6332,Z1897,Z1897⟩,⟨(R u40 Z2871 40),Z7435,(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z967 u84 84),(R Z5335 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z1938 40),Z6434,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u113 Z2953 113),(R Z7484 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4278 u86 86),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1273,(R (R Z5550 u36 36) u100 100),Z1273,Z1273⟩,⟨Z2191,Z6678,Z2191,Z2191⟩,⟨Z3118,(R Z7815 u118 118),Z3118,Z3118⟩⟩,⟨⟨(R Z485 u12 12),Z4638,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1491,Z5815,Z1491,Z1491⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6846 u118 118),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u70 Z711 70),(R (R (R Z5150 u36 36) u100 100) u106 106),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u92 (R u88 Z1643 88) 92),Z6154,(R u92 (R u88 Z1643 88) 92),(R u92 (R u88 Z1643 88) 92)⟩,⟨(R Z2672 u36 36),(R Z7170 u118 118),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1045 u17 17),(R Z5371 u86 86),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R Z2027 u104 104),Z6520,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2992,Z7626,Z2992,Z2992⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z4386,(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨(R Z1311 u28 28),(R (R Z5664 u36 36) u100 100),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2242,Z6735,Z2242,Z2242⟩,Z3175⟩,⟨⟨(R u79 Z556 79),Z4821,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1508,Z5854,Z1508,Z1508⟩,⟨(R u113 Z2526 113),Z6880,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3324⟩,⟨⟨(R u79 Z746 79),(R (R Z5205 u84 84) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1736 u36 36),Z6260,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2743 113),Z7347,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4127 u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1142,(R (R Z5401 u86 86) u106 106),Z1142,Z1142⟩,⟨Z2102,(R Z6562 u118 118),Z2102,Z2102⟩,⟨(R u127 Z3049 127),(R Z7710 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4486 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1366 u28 28),(R (R (R Z5754 u36 36) u100 100) u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2327,Z6774,Z2327,Z2327⟩,Z3219⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R Z4886 u106 106),(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨Z1526,Z5990,Z1526,Z1526⟩,⟨(R u49 (R u18 Z2545 18) 49),Z7096,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3456⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R (R Z5258 u36 36) u84 84) u100 100),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1813 u100 100),Z6300,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2837 127),Z7389,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3718⟩⟩,⟨⟨⟨Z147,(R Z4210 u84 84),Z147,Z147⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5509,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2142,Z6620,Z2142,Z2142⟩,⟨(R Z3095 u28 28),(R Z7746 u118 118),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4562 u36 36) u100 100) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 (R u76 Z1439 76) 92),(R (R Z5774 u36 36) u100 100),(R u92 (R u76 Z1439 76) 92),(R u92 (R u76 Z1439 76) 92)⟩,⟨(R u48 Z2352 48),Z6817,(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z660 79),(R Z5087 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1552 u86 86),Z6110,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u49 Z2610 49),Z7133,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3524⟩,⟨⟨Z917,(R Z5289 u84 84),Z917,Z917⟩,⟨Z1911,Z6340,Z1911,Z1911⟩,⟨(R u88 Z2903 88),Z7441,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3848,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z980,(R (R (R Z5342 u36 36) u86 86) u100 100),Z980,Z980⟩,⟨(R u70 Z1959 70),(R Z6442 u118 118),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2961,Z7584,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z237 65),(R Z4294 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1285,(R Z5559 u106 106),Z1285,Z1285⟩,⟨Z2217,Z6686,Z2217,Z2217⟩,⟨(R u63 Z3128 63),(R Z7840 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z497 76),Z4726,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1495,(R Z5820 u106 106),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6854 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u70 Z715 70),(R (R Z5156 u36 36) u100 100),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6162 u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2694 u100 100),Z7296,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1070 u86 86),(R (R (R (R Z5375 u36 36) u86 86) u100 100) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u48 (R u40 Z2039 40) 48),Z6530,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨Z3009,(R Z7632 u118 118),Z3009,Z3009⟩⟩,⟨⟨Z300,Z4419,Z300,Z300⟩,⟨Z1320,Z5679,Z1320,Z1320⟩,⟨(R u48 Z2254 48),Z6740,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3194⟩,⟨⟨(R u76 Z595 76),(R (R Z4849 u36 36) u100 100),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1512,Z5918,Z1512,Z1512⟩,⟨(R u113 Z2530 113),Z7053,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3351⟩,⟨⟨(R u79 Z750 79),(R Z5213 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1761 u100 100),Z6272,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2767,(R Z7351 u118 118),Z2767,Z2767⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4146,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1156 88),(R Z5415 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2122,Z6572,Z2122,Z2122⟩,⟨(R u127 Z3057 127),Z7723,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z353,(R (R Z4514 u36 36) u100 100),Z353,Z353⟩,⟨(R u92 Z1375 92),(R (R Z5760 u36 36) u100 100),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2339,Z6780,Z2339,Z2339⟩,Z3226⟩,⟨⟨(R u15 Z621 15),Z4902,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1532,Z6006,Z1532,Z1532⟩,⟨(R u49 Z2549 49),Z7106,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3465⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R (R Z5268 u36 36) u84 84) u100 100),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1871,Z6312,Z1871,Z1871⟩,⟨(R u127 Z2847 127),(R Z7393 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4222 u84 84),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5520,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2146,Z6628,Z2146,Z2146⟩,⟨(R u92 Z3101 92),Z7758,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4570 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1464,(R (R Z5781 u36 36) u100 100),Z1464,Z1464⟩,⟨(R u48 Z2360 48),Z6833,(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u127 Z3256 127)⟩,⟨⟨Z683,(R (R Z5105 u36 36) u100 100),Z683,Z683⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6126,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2624 113),Z7142,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3542⟩,⟨⟨Z925,(R (R Z5297 u84 84) u106 106),Z925,Z925⟩,⟨Z1920,Z6348,Z1920,Z1920⟩,⟨(R u49 Z2917 49),Z7449,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,(R Z5354 u86 86),Z1025,Z1025⟩,⟨(R u40 Z1978 40),Z6494,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2978,(R Z7595 u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z4330 u36 36) u100 100),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u18 Z1293 18),(R Z5571 u106 106),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2229,(R Z6696 u118 118),Z2229,Z2229⟩,⟨(R u127 Z3152 127),(R Z7848 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1500,Z5829,Z1500,Z1500⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6862,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z726 15),(R Z5173 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6168,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2698 u84 84) u100 100),Z7303,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3616⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4006,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1075,(R (R (R Z5380 u36 36) u86 86) u100 100),Z1075,Z1075⟩,⟨(R u40 Z2046 40),Z6540,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R Z3015 u106 106),Z7694,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 Z318 15),Z4450,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u92 Z1330 92),(R (R (R Z5710 u36 36) u100 100) u106 106),(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2295,Z6745,Z2295,Z2295⟩,Z3199⟩,⟨⟨(R u76 Z602 76),(R (R Z4863 u36 36) u100 100),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1516,Z5968,Z1516,Z1516⟩,⟨(R u113 Z2536 113),Z7063,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3359⟩,⟨⟨(R u79 Z754 79),(R (R Z5228 u84 84) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1782,Z6280,Z1782,Z1782⟩,⟨Z2774,Z7359,Z2774,Z2774⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4162 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1162 88),(R (R Z5421 u36 36) u100 100),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2133 u106 106),Z6592,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3068,Z7727,Z3068,Z3068⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R Z4526 u106 106),(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨(R u92 Z1421 92),(R (R Z5765 u36 36) u100 100),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2343,Z6785,Z2343,Z2343⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z645 79),(R (R Z5066 u84 84) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1539,Z6018,Z1539,Z1539⟩,⟨(R u113 Z2570 113),Z7122,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3493⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5274 u36 36) u84 84) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1887,Z6320,Z1887,Z1887⟩,⟨Z2855,Z7412,Z2855,Z2855⟩,Z3758⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4255 u86 86),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1247,(R (R Z5532 u36 36) u100 100),Z1247,Z1247⟩,⟨Z2150,Z6660,Z2150,Z2150⟩,⟨(R u92 Z3110 92),Z7762,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨Z455,(R (R Z4582 u36 36) u100 100),Z455,Z455⟩,⟨Z1471,Z5790,Z1471,Z1471⟩,⟨(R u48 Z2364 48),(R Z6837 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z695 u6 6),Z5136,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6134,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),Z7159,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3561⟩,⟨⟨Z937,(R (R (R Z5317 u36 36) u86 86) u100 100),Z937,Z937⟩,⟨(R u40 Z1925 40),Z6412,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u49 Z2930 49),Z7453,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3817,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5330 u36 36) u86 86) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1932,Z6428,Z1932,Z1932⟩,⟨(R u113 Z2946 113),(R Z7481 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z218 u6 6),(R Z4271 u86 86),(R Z218 u6 6),(R Z218 u6 6)⟩,⟨(R Z1260 u17 17),(R (R Z5546 u36 36) u100 100),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2155,Z6672,Z2155,Z2155⟩,⟨(R u92 Z3115 92),(R Z7774 u118 118),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R Z482 u12 12),Z4618,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1482,Z5804,Z1482,Z1482⟩,⟨Z2394,Z6843,Z2394,Z2394⟩,(R u63 Z3266 63)⟩,⟨⟨(R u70 Z706 70),Z5147,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R Z1629 u28 28),Z6148,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨Z2669,(R Z7165 u118 118),Z2669,Z2669⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1037,(R (R (R Z5363 u36 36) u86 86) u100 100),Z1037,Z1037⟩,⟨Z2019,Z6512,Z2019,Z2019⟩,⟨Z2989,(R Z7610 u118 118),Z2989,Z2989⟩⟩,⟨⟨(R u70 Z291 70),Z4378,(R u70 Z291 70),(R u70 Z291 70)⟩,⟨(R u18 Z1306 18),(R (R (R Z5610 u36 36) u100 100) u106 106),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2238,(R Z6710 u118 118),Z2238,Z2238⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z550 79),(R (R Z4792 u86 86) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1505,(R Z5845 u106 106),Z1505,Z1505⟩,⟨(R u49 Z2518 49),Z6877,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3318⟩,⟨⟨(R u79 Z742 79),(R (R Z5195 u84 84) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1733 u36 36),Z6252,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2719 49),(R Z7330 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4046,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1100 u6 6) u24 24),(R Z5389 u86 86),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨Z2086,Z6554,Z2086,Z2086⟩,⟨(R u63 Z3025 63),(R Z7703 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4474 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1356,Z5717,Z1356,Z1356⟩,⟨(R Z2319 u47 47),Z6769,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3213⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4881,(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨Z1521,Z5985,Z1521,Z1521⟩,⟨(R u49 Z2542 49),Z7077,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3418⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5248 u36 36) u84 84) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1808,Z6290,Z1808,Z1808⟩,⟨(R u63 Z2815 63),Z7374,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4198 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1217 88),Z5453,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2139,Z6610,Z2139,Z2139⟩,⟨Z3092,(R Z7732 u118 118),Z3092,Z3092⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4556 u36 36) u100 100),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u92 (R u76 Z1430 76) 92),(R (R (R Z5771 u36 36) u100 100) u106 106),(R u92 (R u76 Z1430 76) 92),(R u92 (R u76 Z1430 76) 92)⟩,⟨(R u48 Z2349 48),Z6807,(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z657 79),(R (R Z5081 u86 86) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1549,Z6028,Z1549,Z1549⟩,⟨(R u49 Z2597 49),Z7127,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3510⟩,⟨⟨(R u18 (R Z887 u17 17) 18),(R Z5280 u84 84),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨Z1899,Z6334,Z1899,Z1899⟩,⟨(R u40 Z2873 40),Z7436,(R u40 Z2873 40),(R u40 Z2873 40)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3837,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z969,(R Z5339 u86 86),Z969,Z969⟩,⟨Z1941,Z6436,Z1941,Z1941⟩,⟨(R u113 Z2955 113),(R Z7486 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4282 u86 86),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1274,Z5551,Z1274,Z1274⟩,⟨Z2197,Z6680,Z2197,Z2197⟩,⟨Z3124,(R Z7817 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z486 76),Z4646,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1492,Z5816,Z1492,Z1492⟩,⟨(R Z2399 u106 106),Z6847,(R Z2399 u106 106),(R Z2399 u106 106)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u70 Z712 70),(R (R Z5152 u36 36) u100 100),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u88 Z1646 88),Z6156,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R Z2673 u36 36),Z7171,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1046 u17 17),(R Z5372 u86 86),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z2028 u104 104),Z6522,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2998,Z7629,Z2998,Z2998⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),Z4390,(R (R u70 Z297 70) u86 86),(R (R u70 Z297 70) u86 86)⟩,⟨(R u92 Z1315 92),(R (R (R Z5665 u36 36) u100 100) u106 106),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R u48 Z2243 48),Z6737,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3177⟩,⟨⟨(R u79 Z557 79),(R (R Z4828 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1509,Z5872,Z1509,Z1509⟩,⟨(R u113 Z2527 113),(R Z6881 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3325⟩,⟨⟨(R u79 Z747 79),(R (R Z5206 u84 84) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1737,Z6262,Z1737,Z1737⟩,⟨(R u113 Z2744 113),Z7348,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4134,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1150 u24 24),(R (R Z5402 u86 86) u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2107,(R Z6564 u118 118),Z2107,Z2107⟩,⟨(R u127 Z3050 127),Z7718,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4494,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u92 Z1369 92),(R (R Z5755 u36 36) u100 100),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2328,Z6775,Z2328,Z2328⟩,Z3222⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R Z4888 u106 106),(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨Z1527,Z5992,Z1527,Z1527⟩,⟨(R u49 Z2546 49),Z7097,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3458⟩,⟨⟨(R u79 Z786 79),(R Z5259 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1814 u100 100),Z6306,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2840 127),(R Z7390 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3719⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4214 u36 36) u84 84) u100 100),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5510,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2143,(R Z6622 u118 118),Z2143,Z2143⟩,⟨(R Z3096 u28 28),Z7754,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 (R Z1442 u84 84) 92),(R (R Z5776 u36 36) u100 100),(R u92 (R Z1442 u84 84) 92),(R u92 (R Z1442 u84 84) 92)⟩,⟨Z2355,Z6829,Z2355,Z2355⟩,(R u127 Z3253 127)⟩,⟨⟨Z669,Z5088,Z669,Z669⟩,⟨Z1553,Z6112,Z1553,Z1553⟩,⟨(R u113 Z2621 113),Z7134,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3528⟩,⟨⟨Z922,(R Z5291 u84 84),Z922,Z922⟩,⟨Z1912,(R Z6342 u118 118),Z1912,Z1912⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7442 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u18 Z986 18),(R (R Z5345 u86 86) u106 106),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u70 Z1968 70),(R Z6444 u118 118),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2965,Z7585,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z238 65),(R Z4302 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1286,Z5561,Z1286,Z1286⟩,⟨Z2218,Z6688,Z2218,Z2218⟩,⟨(R u63 Z3136 63),Z7841,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u76 Z499 76),Z4757,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1496,(R Z5822 u106 106),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6855,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3291 127)⟩,⟨⟨Z716,(R Z5158 u106 106),Z716,Z716⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6164 u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2695 u84 84),Z7297,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3613⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3885,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1071 u86 86),(R (R (R Z5376 u36 36) u86 86) u100 100),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 Z2040 40),Z6532,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z3012 u106 106),Z7689,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z308 15),Z4422,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1324,(R Z5680 u106 106),Z1324,Z1324⟩,⟨(R (R Z2266 u12 12) u36 36),Z6742,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3195⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R (R Z4859 u36 36) u100 100),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨Z1513,Z5958,Z1513,Z1513⟩,⟨(R u113 Z2531 113),Z7057,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3352⟩,⟨⟨(R u79 Z751 79),(R Z5222 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6274,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2768,Z7352,Z2768,Z2768⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4150 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1158 88),(R Z5417 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2125,Z6580,Z2125,Z2125⟩,⟨(R u127 Z3061 127),Z7724,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R (R Z4516 u36 36) u100 100),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨(R u92 Z1376 92),(R (R (R Z5761 u36 36) u100 100) u106 106),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2340,Z6782,Z2340,Z2340⟩,(R Z3227 u118 118)⟩,⟨⟨(R u15 Z622 15),(R Z5059 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1533,Z6008,Z1533,Z1533⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7118,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3488⟩,⟨⟨(R u79 Z792 79),(R (R (R Z5269 u36 36) u84 84) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1881,Z6314,Z1881,Z1881⟩,⟨(R u127 Z2849 127),(R Z7395 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4234 u84 84),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5522 u36 36) u100 100),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2147,Z6654,Z2147,Z2147⟩,⟨Z3105,Z7759,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4572 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1465,(R (R Z5782 u36 36) u100 100),Z1465,Z1465⟩,⟨(R u48 Z2361 48),Z6834,(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u127 Z3257 127)⟩,⟨⟨Z690,Z5110,Z690,Z690⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6128,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),Z7144,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3553⟩,⟨⟨Z926,(R Z5301 u84 84),Z926,Z926⟩,⟨Z1922,Z6406,Z1922,Z1922⟩,⟨(R u49 Z2920 49),Z7450,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1026,(R (R Z5356 u86 86) u106 106),Z1026,Z1026⟩,⟨(R u40 Z1981 40),Z6496,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨Z2981,Z7596,Z2981,Z2981⟩⟩,⟨⟨(R u70 Z282 70),(R (R Z4332 u36 36) u100 100),(R u70 Z282 70),(R u70 Z282 70)⟩,⟨(R u18 Z1296 18),Z5580,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2230,Z6698,Z2230,Z2230⟩,⟨(R u127 Z3153 127),(R Z7849 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4776 u84 84),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1501,Z5831,Z1501,Z1501⟩,⟨(R u49 Z2509 49),(R Z6872 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 Z727 15),(R Z5177 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6234,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2699 u84 84) u100 100),Z7304,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4010 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u18 Z1081 18),(R (R (R Z5381 u36 36) u86 86) u100 100),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u48 (R u40 Z2050 40) 48),Z6546,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R Z3016 u106 106),(R Z7695 u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z320 15),Z4458,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1333,(R (R Z5712 u36 36) u100 100),Z1333,Z1333⟩,⟨Z2300,(R Z6746 u118 118),Z2300,Z2300⟩,Z3200⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R (R Z4865 u36 36) u100 100),(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨Z1517,Z5970,Z1517,Z1517⟩,⟨(R u113 Z2537 113),(R Z7066 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3366⟩,⟨⟨(R u79 Z757 79),(R Z5229 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1786 u36 36),Z6282,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2775,(R Z7360 u118 118),Z2775,Z2775⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4170,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1165 88),(R Z5424 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2134 u106 106),(R Z6593 u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3071,(R Z7728 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z4534,(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨(R u92 (R u76 Z1423 76) 92),(R (R Z5766 u36 36) u100 100),(R u92 (R u76 Z1423 76) 92),(R u92 (R u76 Z1423 76) 92)⟩,⟨Z2344,Z6789,Z2344,Z2344⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z646 79),(R Z5072 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1542,Z6020,Z1542,Z1542⟩,⟨(R u113 Z2575 113),Z7123,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3495⟩,⟨⟨(R u18 Z875 18),(R (R (R Z5275 u36 36) u84 84) u100 100),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨Z1892,Z6326,Z1892,Z1892⟩,⟨Z2859,Z7413,Z2859,Z2859⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4258 u86 86),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1248,(R Z5535 u106 106),Z1248,Z1248⟩,⟨Z2151,Z6664,Z2151,Z2151⟩,⟨Z3111,Z7765,Z3111,Z3111⟩⟩,⟨⟨Z459,(R (R Z4584 u36 36) u100 100),Z459,Z459⟩,⟨Z1478,Z5793,Z1478,Z1478⟩,⟨Z2366,Z6838,Z2366,Z2366⟩,(R u127 Z3261 127)⟩,⟨⟨(R Z696 u6 6),(R (R Z5138 u36 36) u100 100),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6136,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),Z7160,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3563⟩,⟨⟨(R Z938 u17 17),(R (R Z5320 u86 86) u106 106),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R u40 Z1926 40),Z6416,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u49 Z2932 49),Z7458,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z965 u84 84),(R (R Z5333 u86 86) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 Z1935 40),Z6430,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u113 Z2947 113),Z7482,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R (R Z4274 u36 36) u86 86) u100 100),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1261 u17 17),(R (R Z5548 u36 36) u100 100),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2156,Z6674,Z2156,Z2156⟩,⟨(R u92 Z3116 92),(R Z7792 u118 118),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4622 u106 106),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1483,Z5810,Z1483,Z1483⟩,⟨(R (R Z2395 u106 106) u112 112),Z6844,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨Z707,(R (R Z5148 u36 36) u100 100),Z707,Z707⟩,⟨(R Z1630 u24 24),Z6150,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2670 u36 36),Z7166,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3873,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1038,(R (R Z5366 u86 86) u106 106),Z1038,Z1038⟩,⟨(R Z2024 u104 104),Z6514,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2990,Z7611,Z2990,Z2990⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R (R Z4382 u36 36) u100 100),(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨Z1307,(R (R Z5653 u36 36) u100 100),Z1307,Z1307⟩,⟨Z2240,(R Z6712 u118 118),Z2240,Z2240⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z551 79),(R (R Z4816 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1506,(R Z5846 u106 106),Z1506,Z1506⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6878,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3320⟩,⟨⟨(R u79 Z744 79),(R (R Z5196 u84 84) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1734 u36 36),Z6254,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2738 113),Z7331,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3635⟩⟩,⟨⟨⟨Z88,(R Z4122 u84 84),Z88,Z88⟩,⟨Z1129,(R (R Z5390 u86 86) u106 106),Z1129,Z1129⟩,⟨Z2095,Z6556,Z2095,Z2095⟩,⟨(R u63 Z3037 63),Z7708,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4478,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1363 u28 28),(R Z5737 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2321 u47 47),Z6770,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3215⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z4882,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨Z1522,Z5986,Z1522,Z1522⟩,⟨(R u49 Z2543 49),(R Z7080 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3420⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R (R Z5251 u84 84) u106 106),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1809,Z6292,Z1809,Z1809⟩,⟨(R u63 Z2826 63),(R Z7375 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3697⟩⟩,⟨⟨⟨Z139,(R Z4202 u84 84),Z139,Z139⟩,⟨(R u88 Z1218 88),(R Z5457 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2140,Z6612,Z2140,Z2140⟩,⟨(R Z3093 u28 28),(R Z7739 u118 118),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4558 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u92 (R u76 Z1432 76) 92),(R (R (R Z5772 u36 36) u100 100) u106 106),(R u92 (R u76 Z1432 76) 92),(R u92 (R u76 Z1432 76) 92)⟩,⟨(R u48 Z2350 48),Z6808,(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z658 79),(R Z5083 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1550 u86 86),Z6106,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2598 49),Z7131,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3515⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R Z5282 u84 84),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1901,Z6336,Z1901,Z1901⟩,⟨(R Z2881 u24 24),Z7439,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3842,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u18 Z973 18),(R Z5340 u86 86),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1955,Z6438,Z1955,Z1955⟩,⟨(R u113 Z2956 113),Z7487,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4286 u86 86) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1282,(R Z5552 u106 106),Z1282,Z1282⟩,⟨(R Z2212 u47 47),(R Z6682 u118 118),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 Z3125 63),Z7836,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4654 u106 106),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1493,(R Z5817 u106 106),Z1493,Z1493⟩,⟨(R (R Z2400 u106 106) u112 112),Z6848,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z713,(R (R Z5154 u36 36) u100 100),Z713,Z713⟩,⟨(R u92 (R u88 Z1649 88) 92),Z6158,(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨Z2678,(R Z7172 u118 118),Z2678,Z2678⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1048 u17 17),(R (R (R Z5373 u36 36) u86 86) u100 100),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u48 (R u40 Z2032 40) 48),Z6524,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨Z3002,(R Z7630 u118 118),Z3002,Z3002⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),Z4410,(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,⟨(R u92 Z1317 92),(R (R Z5670 u36 36) u100 100),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2245,Z6738,Z2245,Z2245⟩,Z3186⟩,⟨⟨(R u76 Z593 76),(R (R Z4839 u36 36) u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1510,Z5890,Z1510,Z1510⟩,⟨(R u113 Z2528 113),Z6882,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3326⟩,⟨⟨(R u79 Z748 79),(R (R Z5207 u84 84) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1759 u100 100) u106 106),Z6264,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2745 113),Z7349,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4138,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1153 u24 24),(R Z5410 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2108,Z6566,Z2108,Z2108⟩,⟨(R u127 Z3051 127),Z7720,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4502,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u92 Z1370 92),(R (R Z5758 u36 36) u100 100),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2330,Z6776,Z2330,Z2330⟩,(R Z3224 u118 118)⟩,⟨⟨(R u76 Z613 76),Z4897,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1529,Z5996,Z1529,Z1529⟩,⟨(R u49 Z2547 49),Z7102,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3463⟩,⟨⟨(R u79 Z787 79),(R (R Z5261 u84 84) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1815 u100 100),Z6308,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2841 127),Z7391,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3722⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R (R Z4216 u36 36) u84 84) u100 100),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5511 u36 36) u100 100),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2144,(R Z6624 u118 118),Z2144,Z2144⟩,⟨(R Z3097 u28 28),Z7755,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4566 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1447,(R (R Z5777 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2358,Z6830,Z2358,Z2358⟩,(R u127 Z3254 127)⟩,⟨⟨Z671,(R (R Z5092 u36 36) u100 100),Z671,Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6118,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2622 113),(R Z7135 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3536⟩,⟨⟨Z923,(R (R Z5293 u84 84) u106 106),Z923,Z923⟩,⟨Z1918,(R Z6344 u118 118),Z1918,Z1918⟩,⟨Z2912,Z7444,Z2912,Z2912⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z995 u24 24) u28 28),(R Z5352 u86 86),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6446,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2969,(R Z7586 u118 118),Z2969,Z2969⟩⟩,⟨⟨(R u65 Z239 65),(R Z4306 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1287,(R Z5566 u106 106),Z1287,Z1287⟩,⟨Z2223,Z6690,Z2223,Z2223⟩,⟨(R u63 Z3140 63),Z7845,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4758 u36 36) u100 100),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1497,Z5823,Z1497,Z1497⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6860,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u70 Z717 70),Z5160,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6165,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2696 u84 84) u100 100),Z7298,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1072 u86 86),(R (R (R Z5377 u36 36) u86 86) u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u48 (R u40 Z2044 40) 48),Z6534,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨Z3013,Z7692,Z3013,Z3013⟩⟩,⟨⟨(R u15 Z314 15),Z4426,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u92 Z1326 92),(R (R Z5708 u36 36) u100 100),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u76 Z2278 76),Z6743,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3196⟩,⟨⟨(R u76 Z600 76),(R (R Z4860 u36 36) u100 100),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1514,Z5960,Z1514,Z1514⟩,⟨(R u113 Z2533 113),Z7058,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3353⟩,⟨⟨(R u79 Z752 79),(R Z5223 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1763 u106 106),Z6276,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2769,Z7356,Z2769,Z2769⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4152 u36 36) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1159 88),Z5418,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2130 u106 106),Z6584,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3062 127),(R Z7725 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4518,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u92 Z1377 92),(R (R Z5762 u36 36) u100 100),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2341,Z6783,Z2341,Z2341⟩,(R Z3228 u118 118)⟩,⟨⟨(R u15 Z630 15),(R Z5062 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1536,Z6012,Z1536,Z1536⟩,⟨(R u49 (R u18 Z2551 18) 49),Z7119,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3489⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1885,Z6316,Z1885,Z1885⟩,⟨(R u127 Z2850 127),Z7396,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3739⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R Z4242 u84 84),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1235,(R Z5525 u106 106),Z1235,Z1235⟩,⟨Z2148,Z6656,Z2148,Z2148⟩,⟨(R u92 Z3106 92),Z7760,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4578 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1469,(R (R Z5786 u36 36) u100 100),Z1469,Z1469⟩,⟨(R u48 Z2362 48),Z6835,(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u127 Z3258 127)⟩,⟨⟨(R Z692 u6 6),(R (R Z5117 u36 36) u100 100),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6130,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2633 113),Z7151,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3559⟩,⟨⟨Z934,(R Z5312 u84 84),Z934,Z934⟩,⟨Z1923,Z6408,Z1923,Z1923⟩,⟨(R u49 Z2921 49),(R Z7451 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1027,(R Z5358 u86 86),Z1027,Z1027⟩,⟨(R u40 Z1983 40),Z6500,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2984,Z7602,Z2984,Z2984⟩⟩,⟨⟨(R u70 Z284 70),(R Z4343 u106 106),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R u18 Z1297 18),(R Z5591 u106 106),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2235,Z6700,Z2235,Z2235⟩,⟨(R u127 Z3154 127),Z7850,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4779 u84 84),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1502,Z5835,Z1502,Z1502⟩,⟨(R u49 Z2511 49),Z6873,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z731 15),Z5186,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6242,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,(R Z7305 u118 118),Z2700,Z2700⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4012 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u18 Z1083 18),(R (R Z5383 u86 86) u106 106),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u40 (R Z2053 u36 36) 40),Z6548,(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨(R Z3017 u106 106),Z7696,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z328 79),Z4462,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1339 u82 82),(R (R Z5714 u36 36) u100 100),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2303,Z6747,Z2303,Z2303⟩,Z3201⟩,⟨⟨(R u76 Z604 76),(R (R Z4866 u36 36) u100 100),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1518,Z5972,Z1518,Z1518⟩,⟨(R u113 Z2538 113),Z7067,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3412⟩,⟨⟨(R u15 Z760 15),(R Z5234 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1788 u36 36),Z6284,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2776,Z7361,Z2776,Z2776⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4178,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1171,Z5430,Z1171,Z1171⟩,⟨Z2135,(R Z6596 u118 118),Z2135,Z2135⟩,⟨Z3079,Z7729,Z3079,Z3079⟩⟩,⟨⟨Z406,Z4542,Z406,Z406⟩,⟨(R u92 Z1424 92),(R (R Z5767 u36 36) u100 100),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2345,Z6790,Z2345,Z2345⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z647 79),(R Z5077 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1545,(R Z6022 u118 118),Z1545,Z1545⟩,⟨(R (R Z2593 u82 82) u118 118),Z7124,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3496⟩,⟨⟨(R u18 Z876 18),(R (R (R Z5276 u36 36) u84 84) u100 100),(R u18 Z876 18),(R u18 Z876 18)⟩,⟨Z1894,Z6328,Z1894,Z1894⟩,⟨Z2860,Z7422,Z2860,Z2860⟩,Z3760⟩⟩,⟨⟨⟨Z194,(R Z4262 u86 86),Z194,Z194⟩,⟨(R Z1256 u17 17),(R (R Z5543 u36 36) u100 100),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2152,(R Z6666 u118 118),Z2152,Z2152⟩,⟨(R u92 Z3112 92),(R Z7766 u118 118),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨Z478,Z4590,Z478,Z478⟩,⟨Z1479,Z5794,Z1479,Z1479⟩,⟨Z2382,Z6839,Z2382,Z2382⟩,(R u127 Z3263 127)⟩,⟨⟨(R Z697 u6 6),(R Z5141 u106 106),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1606,Z6138,Z1606,Z1606⟩,⟨Z2647,Z7162,Z2647,Z2647⟩,Z3572⟩,⟨⟨(R Z940 u17 17),(R Z5327 u86 86),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u40 Z1927 40),Z6418,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2935,(R Z7459 u118 118),Z2935,Z2935⟩,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3827,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R Z5334 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z1936 40),Z6432,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2952 113),Z7483,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R (R Z4276 u36 36) u86 86) u100 100),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1267,(R (R Z5549 u36 36) u100 100),Z1267,Z1267⟩,⟨Z2189,Z6676,Z2189,Z2189⟩,⟨(R u92 Z3117 92),(R Z7794 u118 118),(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨Z484,Z4630,Z484,Z484⟩,⟨Z1490,Z5814,Z1490,Z1490⟩,⟨(R (R Z2396 u106 106) u112 112),Z6845,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u70 Z708 70),(R (R Z5149 u36 36) u100 100),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R (R Z1631 u24 24) u28 28),Z6152,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R Z2671 u36 36),Z7169,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1044 u17 17),(R Z5368 u86 86),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R Z2025 u104 104),Z6516,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2991,Z7622,Z2991,Z2991⟩⟩,⟨⟨(R u70 Z295 70),(R (R Z4384 u36 36) u100 100),(R u70 Z295 70),(R u70 Z295 70)⟩,⟨(R u18 Z1308 18),Z5661,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2241,Z6733,Z2241,Z2241⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z555 79),(R Z4819 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1507,(R Z5852 u106 106),Z1507,Z1507⟩,⟨(R u113 Z2525 113),(R Z6879 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3322⟩,⟨⟨(R u79 Z745 79),(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1735 u36 36),Z6256,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2739 113),Z7343,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4126 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1141,(R Z5392 u86 86),Z1141,Z1141⟩,⟨Z2096,Z6560,Z2096,Z2096⟩,⟨(R u127 Z3045 127),Z7709,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4482,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1364 u28 28),(R (R Z5753 u36 36) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2326,Z6771,Z2326,Z2326⟩,Z3216⟩,⟨⟨(R u76 Z609 76),(R Z4884 u106 106),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1525,Z5988,Z1525,Z1525⟩,⟨(R u49 Z2544 49),Z7081,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3452⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5257 u84 84),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R Z1812 u100 100),Z6298,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2834 127),Z7387,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3703⟩⟩,⟨⟨⟨Z141,(R Z4206 u84 84),Z141,Z141⟩,⟨(R u88 Z1228 88),(R (R Z5464 u36 36) u100 100),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2141,Z6616,Z2141,Z2141⟩,⟨(R Z3094 u28 28),Z7745,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4560 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 (R u76 Z1436 76) 92),(R (R (R Z5773 u36 36) u100 100) u106 106),(R u92 (R u76 Z1436 76) 92),(R u92 (R u76 Z1436 76) 92)⟩,⟨(R u48 Z2351 48),(R Z6816 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z659 79),(R Z5086 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1551 u86 86),Z6108,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2608 49),Z7132,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3517⟩,⟨⟨(R u18 (R Z889 u17 17) 18),(R Z5287 u84 84),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1906,Z6338,Z1906,Z1906⟩,⟨(R u88 Z2892 88),Z7440,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3847,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u18 Z974 18),(R Z5341 u86 86),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u70 Z1957 70),Z6440,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u113 Z2958 113),Z7583,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4290 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1283,Z5554,Z1283,Z1283⟩,⟨(R Z2214 u47 47),(R Z6684 u118 118),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u63 Z3127 63),Z7839,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z496 76),Z4698,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1494,(R Z5818 u106 106),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6853,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u70 Z714 70),(R (R Z5155 u36 36) u100 100),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u92 (R u88 Z1650 88) 92),Z6160,(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨Z2684,Z7294,Z2684,Z2684⟩,Z3596⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3881,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1063,(R (R (R Z5374 u36 36) u86 86) u100 100),Z1063,Z1063⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z6526 u118 118),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨Z3004,Z7631,Z3004,Z3004⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),Z4418,(R (R u70 Z299 70) u86 86),(R (R u70 Z299 70) u86 86)⟩,⟨(R u92 Z1318 92),(R (R Z5671 u36 36) u100 100),(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨(R u48 Z2248 48),Z6739,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3187⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R Z4842 u106 106),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨Z1511,Z5902,Z1511,Z1511⟩,⟨(R u113 Z2529 113),(R Z6883 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3328⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5212 u36 36) u84 84) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1760 u100 100) u106 106),Z6270,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R Z2750 u118 118),Z7350,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4142,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1154 u24 24),(R Z5411 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2121,Z6568,Z2121,Z2121⟩,⟨(R u127 Z3056 127),Z7722,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z349,Z4510,Z349,Z349⟩,⟨(R u92 Z1371 92),(R (R Z5759 u36 36) u100 100),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2338,(R Z6777 u118 118),Z2338,Z2338⟩,(R Z3225 u118 118)⟩,⟨⟨Z618,Z4901,Z618,Z618⟩,⟨Z1530,Z6000,Z1530,Z1530⟩,⟨(R u49 (R u18 Z2548 18) 49),Z7104,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3464⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5267 u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1817,Z6310,Z1817,Z1817⟩,⟨(R u127 Z2846 127),Z7392,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3729⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4218 u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5514 u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2145,Z6626,Z2145,Z2145⟩,⟨Z3099,Z7756,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4568 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1452,(R (R Z5780 u36 36) u100 100),Z1452,Z1452⟩,⟨(R u48 Z2359 48),Z6831,(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u127 Z3255 127)⟩,⟨⟨Z677,Z5102,Z677,Z677⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6120,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2623 113),Z7136,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3540⟩,⟨⟨Z924,(R (R Z5296 u84 84) u106 106),Z924,Z924⟩,⟨Z1919,Z6346,Z1919,Z1919⟩,⟨(R u49 Z2914 49),Z7448,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R (R (R Z5353 u36 36) u86 86) u100 100),Z1023,Z1023⟩,⟨Z1977,Z6448,Z1977,Z1977⟩,⟨Z2977,Z7587,Z2977,Z2977⟩⟩,⟨⟨(R u70 Z275 70),(R Z4310 u86 86),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1288,(R Z5567 u106 106),Z1288,Z1288⟩,⟨Z2224,Z6692,Z2224,Z2224⟩,⟨(R u127 Z3151 127),Z7847,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4770 u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1499,Z5825,Z1499,Z1499⟩,⟨(R u48 (R u40 Z2469 40) 48),(R Z6861 u118 118),(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,(R u127 Z3294 127)⟩,⟨⟨Z720,Z5167,Z720,Z720⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6166,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2697 u84 84) u100 100),Z7299,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3615⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z3982 u84 84),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1074 u86 86),(R (R (R Z5379 u36 36) u86 86) u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u48 (R u40 Z2045 40) 48),Z6536,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R Z3014 u106 106),Z7693,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4432 u36 36) u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u92 Z1327 92),(R (R Z5709 u36 36) u100 100),(R u92 Z1327 92),(R u92 Z1327 92)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z6744,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,Z3197⟩,⟨⟨(R u92 (R u76 Z601 76) 92),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,⟨Z1515,Z5966,Z1515,Z1515⟩,⟨(R u113 Z2534 113),Z7062,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3357⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5225 u36 36) u84 84) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1765,Z6278,Z1765,Z1765⟩,⟨Z2773,Z7357,Z2773,Z2773⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4158,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1161 88),Z5419,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2131 u106 106),Z6588,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3063 127),Z7726,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u70 Z390 70),Z4522,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1393,(R (R Z5763 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2342,Z6784,Z2342,Z2342⟩,(R Z3229 u118 118)⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5063 u36 36) u84 84) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1538,Z6016,Z1538,Z1538⟩,⟨(R u113 Z2569 113),Z7120,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3491⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5272 u36 36) u84 84) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1886,Z6318,Z1886,Z1886⟩,⟨(R u127 Z2852 127),(R Z7397 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4250 u84 84),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1236,Z5531,Z1236,Z1236⟩,⟨Z2149,Z6658,Z2149,Z2149⟩,⟨(R u92 Z3107 92),(R Z7761 u118 118),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4580 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1470,(R (R Z5788 u36 36) u100 100),Z1470,Z1470⟩,⟨(R u48 Z2363 48),Z6836,(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u127 Z3259 127)⟩,⟨⟨Z694,(R (R Z5128 u36 36) u100 100),Z694,Z694⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6132,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),Z7158,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3560⟩,⟨⟨Z935,(R Z5315 u86 86),Z935,Z935⟩,⟨Z1924,Z6410,Z1924,Z1924⟩,⟨(R u49 Z2927 49),Z7452,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3864,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1031,(R Z5361 u86 86),Z1031,Z1031⟩,⟨(R u40 Z1984 40),Z6504,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2986,(R Z7603 u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u70 Z286 70),Z4370,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1298,(R Z5601 u106 106),Z1298,Z1298⟩,⟨Z2236,(R Z6704 u118 118),Z2236,Z2236⟩,⟨(R u127 Z3162 127),(R Z7852 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4781 u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1503,Z5836,Z1503,Z1503⟩,⟨(R u49 Z2514 49),Z6875,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u15 Z732 15),(R (R Z5193 u84 84) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6244,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),Z7306,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4018,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1085,(R Z5385 u86 86),Z1085,Z1085⟩,⟨Z2083,Z6550,Z2083,Z2083⟩,⟨Z3018,Z7700,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z331 79),Z4466,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1341,(R (R Z5715 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2304,Z6764,Z2304,Z2304⟩,Z3209⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R (R Z4867 u36 36) u100 100),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨Z1519,Z5978,Z1519,Z1519⟩,⟨(R u113 Z2540 113),Z7071,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3415⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5237 u36 36) u84 84) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1789 u36 36),(R Z6286 u118 118),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2778,Z7367,Z2778,Z2778⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4186,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1181,(R Z5436 u106 106),Z1181,Z1181⟩,⟨Z2137,Z6600,Z2137,Z2137⟩,⟨Z3085,(R Z7730 u118 118),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z414 1),Z4550,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 (R u76 Z1426 76) 92),(R (R (R Z5768 u36 36) u100 100) u106 106),(R u92 (R u76 Z1426 76) 92),(R u92 (R u76 Z1426 76) 92)⟩,⟨Z2347,(R Z6791 u118 118),Z2347,Z2347⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5078 u36 36) u86 86) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1547 u86 86),(R Z6024 u118 118),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2594,Z7125,Z2594,Z2594⟩,Z3498⟩,⟨⟨(R u18 Z877 18),(R Z5277 u84 84),(R u18 Z877 18),(R u18 Z877 18)⟩,⟨Z1896,Z6330,Z1896,Z1896⟩,⟨(R u40 Z2862 40),Z7434,(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4266 u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1257 u17 17),(R (R (R Z5544 u36 36) u100 100) u106 106),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2153,(R Z6668 u118 118),Z2153,Z2153⟩,⟨(R u92 Z3113 92),Z7767,(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4594 u106 106),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1480,(R Z5797 u106 106),Z1480,Z1480⟩,⟨Z2383,Z6840,Z2383,Z2383⟩,Z3264⟩,⟨⟨(R u70 Z702 70),Z5143,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R (R Z1627 u24 24) u28 28),Z6140,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨Z2665,Z7163,Z2665,Z2665⟩,Z3575⟩,⟨⟨(R Z941 u17 17),(R Z5328 u86 86),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1929,Z6420,Z1929,Z1929⟩,⟨(R u113 Z2940 113),Z7465,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3813⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28441 ok28441)
