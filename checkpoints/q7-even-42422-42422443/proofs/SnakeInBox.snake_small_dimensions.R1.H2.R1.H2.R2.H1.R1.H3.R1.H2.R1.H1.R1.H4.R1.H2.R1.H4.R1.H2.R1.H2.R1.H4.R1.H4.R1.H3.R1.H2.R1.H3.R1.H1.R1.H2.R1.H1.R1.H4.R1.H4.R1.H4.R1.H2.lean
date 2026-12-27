import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def s22191 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981891934036115520) (lf 57349) (lf 57349)) (node (lf 35737953558581) (lf 105014501408806) (lf 35737953558581) (lf 35737953558581)) (node (lf 1135028616763637916) (lf 909818391442309158) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3293443)) (node (node (lf 10134659219) (lf 9150404801462079504412) (lf 10134659219) (lf 10134659219)) (node (lf 1597507) (lf 1004423676470984774) (lf 1597507) (lf 1597507)) (node (lf 66528037642281) (lf 945853783786258482) (lf 66528037642281) (lf 66528037642281)) (lf 3244363)) (node (node (lf 1286299) (lf 9150395804158429397038) (lf 1286299) (lf 1286299)) (node (lf 51132727140421) (lf 93463857414152) (lf 51132727140421) (lf 51132727140421)) (node (lf 16309182643) (lf 9002956972751445442630) (lf 16309182643) (lf 16309182643)) (lf 3391869)) (node (node (lf 11142328850567594852390) (lf 1135043453861691476) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12618104419007622332438) (lf 7748434233061047418900) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8389615675) (lf 927837191689322542))) (node (node (node (lf 1204363) (lf 1135019267223158860) (lf 1204363) (lf 1204363)) (node (lf 16711622837) (lf 1044957720505810986) (lf 16711622837) (lf 16711622837)) (node (lf 942183) (lf 7231925411090868355114) (lf 942183) (lf 942183)) (lf 3522845)) (node (node (lf 12147925139) (lf 9298140883638609985564) (lf 12147925139) (lf 12147925139)) (node (lf 97926681115943859833552900) (lf 122610042732624) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040943819) (lf 8117477220718175928376) (lf 16040943819) (lf 16040943819)) (lf 3359063)) (node (node (lf 1826971) (lf 981883680853753908) (lf 1826971) (lf 1826971)) (node (lf 12322920480632667160590) (lf 1044936275599491080) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 139104933028021) (lf 990907372917112912) (lf 139104933028021) (lf 139104933028021)) (lf 878304192388087836)) (node (node (lf 11289920815357093109778) (lf 14965932040) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 16711885015) (lf 9002893894868871446548) (lf 16711885015) (lf 16711885015)) (lf 14020102025499227553884) (lf 878307492533633076))) (node (node (node (lf 1105927) (lf 131952334995540) (lf 1105927) (lf 1105927)) (node (lf 12953542813) (lf 1098983324385181746) (lf 12953542813) (lf 12953542813)) (node (lf 1990819) (lf 9002893906963499352106) (lf 1990819) (lf 1990819)) (lf 3309875)) (node (node (lf 12282159239) (lf 963870381587218472) (lf 12282159239) (lf 12282159239)) (node (lf 15637995717) (lf 1099000919121363032) (lf 15637995717) (lf 15637995717)) (node (lf 7449731119) (lf 9003056044246666379320) (lf 7449731119) (lf 7449731119)) (lf 3162467)) (node (node (lf 10847144907794660253702) (lf 9298239977124063477814) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 102158438020455122562727954) (lf 127550328799240) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880247) (lf 1044953868054364248) (lf 16577880247) (lf 16577880247)) (lf 107214061027368)) (node (node (lf 7852204085) (lf 1004403881905946644) (lf 7852204085) (lf 7852204085)) (node (lf 8191345281055680184474) (lf 8560280123490093989908) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105591) (lf 918841538581725238))) (node (node (node (lf 1663115) (lf 819740897712603164) (lf 1663115) (lf 1663115)) (node (lf 516155) (lf 1004411581708681284) (lf 516155) (lf 516155)) (node (lf 134155989721284) (lf 1044928579286925354) (lf 134155989721284) (lf 134155989721284)) (lf 3506497)) (node (node (lf 10537361547) (lf 1117004865827602472) (lf 10537361547) (lf 10537361547)) (node (lf 99740291179273090748661770) (lf 990873288056143880) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13577380161132323209296) (lf 8117513256112264724548) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3482023)) (node (node (lf 7046766601) (lf 1080976068271833164) (lf 7046766601) (lf 7046766601)) (node (lf 64327135158293) (lf 6567788569145960087572) (lf 64327135158293) (lf 64327135158293)) (lf 136905775456441) (lf 119857706909736)) (node (node (lf 93696104730989123407855654) (lf 105013293449236) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369941) (lf 9002776811174164250662) (lf 8389369941) (lf 8389369941)) (lf 8658067521) (lf 927848738104918074)))) (node (node (node (node (lf 155655) (lf 1135012670153392192) (lf 155655) (lf 155655)) (node (lf 66524816023607) (lf 860288695306485802) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827023) (lf 1098969576328790054) (lf 1827023) (lf 1827023)) (lf 3211529)) (node (node (lf 12013723795) (lf 8855301932278463594524) (lf 12013723795) (lf 12013723795)) (node (lf 680003) (lf 122608834936902) (lf 680003) (lf 680003)) (node (lf 13282196226605860044840) (lf 9003001997752602951730) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3457359)) (node (node (lf 14832345237) (lf 9150422829054728552500) (lf 14832345237) (lf 14832345237)) (node (lf 121509793849541) (lf 1044928579017981960) (lf 121509793849541) (lf 121509793849541)) (node (lf 66528306159701) (lf 1044943972449714246) (lf 66528306159701) (lf 66528306159701)) (lf 3539325)) (node (node (lf 16040452267) (lf 122605478772744) (lf 16040452267) (lf 16040452267)) (node (lf 135804116164807) (lf 7748461254658811691028) (lf 135804116164807) (lf 135804116164807)) (lf 16980599003) (lf 963877534318641198))) (node (node (node (lf 1597587) (lf 963883583041880142) (lf 1597587) (lf 1597587)) (node (lf 11585104751532957909034) (lf 1004403883919212594) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1925349) (lf 828755795293700138) (lf 1925349) (lf 1925349)) (lf 3195173)) (node (node (lf 810733704834072708) (lf 819754091852234792) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1630279) (lf 14966161488) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 990893079265935416) (lf 15772246187) (lf 15772246187)) (lf 3359067)) (node (node (lf 4362346525) (lf 9150566944242804670516) (lf 4362346525) (lf 4362346525)) (node (lf 130856783569098) (lf 972885277557686280) (lf 130856783569098) (lf 130856783569098)) (node (lf 1117027414004498612) (lf 1098997064119550032) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 927831143905607708)) (node (node (lf 133603213631667) (lf 122610311200776) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626206978123) (lf 909808493958610964) (lf 67626206978123) (lf 67626206978123)) (lf 16980599005) (lf 107214463991860))) (node (node (node (lf 11208417415) (lf 981902379597906006) (lf 11208417415) (lf 11208417415)) (node (lf 16980074653) (lf 1004411580903374904) (lf 16980074653) (lf 16980074653)) (node (lf 7852597349) (lf 891806191956049962) (lf 7852597349) (lf 7852597349)) (lf 3424567)) (node (node (lf 14564139159) (lf 1135007169977434152) (lf 14564139159) (lf 14564139159)) (node (lf 14497136836) (lf 1099000919389798492) (lf 14497136836) (lf 14497136836)) (node (lf 16175194287) (lf 8117459212916736180292) (lf 16175194287) (lf 16175194287)) (lf 3309923)) (node (node (lf 819750800901554310) (lf 927847081992372288) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1089988771729391762) (lf 1044950569250865160) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2039929) (lf 1099005860212736104) (lf 2039929) (lf 2039929)) (lf 107214597963816)) (node (node (lf 101716973740181) (lf 1004411578487455764) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810525) (lf 9003056024455457079316) (lf 1810525) (lf 1810525)) (lf 2056439) (lf 963877534855512118))) (node (node (node (lf 1286283) (lf 927827290380107804) (lf 1286283) (lf 1286283)) (node (lf 1564859) (lf 1004418178778546244) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 8117396152626348228658) (lf 7047274535) (lf 7047274535)) (lf 3195205)) (node (node (lf 14698111123) (lf 1117005965339246632) (lf 14698111123) (lf 14698111123)) (node (lf 8634058124478226456770) (lf 765703198936973320) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1990771) (lf 972885278900027460) (lf 1990771) (lf 1990771)) (lf 3277173)) (node (node (lf 3154468875) (lf 963883575726997582) (lf 3154468875) (lf 3154468875)) (node (lf 48933972254741) (lf 7748380189865518874644) (lf 48933972254741) (lf 48933972254741)) (lf 136905641238713) (lf 136352529055784)) (node (node (lf 101717107859607) (lf 860280998456541222) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369885) (lf 7969822193439333613606) (lf 8389369885) (lf 8389369885)) (lf 1056881) (lf 981891933633462330)))) (node (node (node (node (lf 1138821) (lf 112161125466188) (lf 1138821) (lf 1138821)) (node (lf 66524279119913) (lf 1004411579963850794) (lf 66524279119913) (lf 66524279119913)) (node (lf 5973352481) (lf 972868786225610790) (lf 5973352481) (lf 5973352481)) (lf 3326217)) (node (node (lf 14161436819) (lf 9298077833243826683932) (lf 14161436819) (lf 14161436819)) (node (lf 1728707) (lf 1004421477716131914) (lf 1728707) (lf 1728707)) (node (lf 16175145189) (lf 7748515317645549535288) (lf 16175145189) (lf 16175145189)) (lf 3244369)) (node (node (lf 270351) (lf 918833285667848244) (lf 270351) (lf 270351)) (node (lf 120960038027460) (lf 945853783786012680) (lf 120960038027460) (lf 120960038027460)) (node (lf 66528306045013) (lf 111057922818122) (lf 66528306045013) (lf 66528306045013)) (lf 3539327)) (node (node (lf 1974447) (lf 122607492284424) (lf 1974447) (lf 1974447)) (node (lf 9076798002144061571222) (lf 9002839851673342902292) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16846250203) (lf 1080971124630487086))) (node (node (node (lf 73733) (lf 1080977173353726030) (lf 73733) (lf 73733)) (node (lf 12550824091) (lf 1004413779524010034) (lf 12550824091) (lf 12550824091)) (node (lf 1925351) (lf 8560118005998136262698) (lf 1925351) (lf 1925351)) (lf 3162407)) (node (node (lf 5838659591) (lf 98961684070440) (lf 5838659591) (lf 5838659591)) (node (lf 12027736546106338197510) (lf 1044957723190165586) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584194637) (lf 945857084065988664) (lf 7584194637) (lf 7584194637)) (lf 3318163)) (node (node (lf 1400995) (lf 864791189650931766) (lf 1400995) (lf 1400995)) (node (lf 7583965263) (lf 108857020432392) (lf 7583965263) (lf 7583965263)) (node (lf 8121147479) (lf 134148204101712) (lf 8121147479) (lf 8121147479)) (lf 963877533110681628)) (node (node (lf 8929061900174174208146) (lf 134153237331976) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12765696388745191374874) (lf 1044916484390387732) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 1153060609606975708) (lf 1116991674574110772))) (node (node (node (lf 1188972292462395396) (lf 1080983768276009050) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 16980025501) (lf 1004418177973239864) (lf 16980025501) (lf 16980025501)) (node (lf 7315693637) (lf 1044928579018293290) (lf 7315693637) (lf 7315693637)) (lf 3440955)) (node (node (lf 118759605059732) (lf 105558753935400) (lf 118759605059732) (lf 118759605059732)) (node (lf 15571026116) (lf 134155384815724) (lf 15571026116) (lf 15571026116)) (node (lf 16040911023) (lf 7748542345840383574084) (lf 16040911023) (lf 16040911023)) (lf 3309929)) (node (node (lf 8486322024707295297670) (lf 1116998268757901376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933972369477) (lf 1044953867785797640) (lf 48933972369477) (lf 48933972369477)) (lf 66527500640313) (lf 107215269134376)) (node (node (lf 134702322573461) (lf 945860935041040404) (lf 134702322573461) (lf 134702322573461)) (node (lf 6241869853) (lf 7231889380094826070054) (lf 6241869853) (lf 6241869853)) (lf 2023647) (lf 1116992774085738550))) (node (node (node (lf 1679517) (lf 1080949679992406044) (lf 1679517) (lf 1679517)) (node (lf 1441187619047669792) (lf 107764958199876) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15638257863) (lf 7748515314347014651954) (lf 15638257863) (lf 15638257863)) (lf 3342661)) (node (node (lf 8043618171440365453450) (lf 136347495596072) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8634058124478159274122) (lf 990883183660941320) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577896691) (lf 9003056050843736145988) (lf 16577896691) (lf 16577896691)) (lf 3375481)) (node (node (lf 837765199679471754) (lf 8855401038958056620110) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327672045589) (lf 6567806583544469602324) (lf 64327672045589) (lf 64327672045589)) (lf 136904835801273) (lf 878300895061114926)) (node (node (lf 135801968418983) (lf 1004410480183771174) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718491165) (lf 882796791798988838) (lf 68725718491165) (lf 68725718491165)) (lf 17249050865) (lf 918839888039215168)))) (node (node (node (node (lf 1138823) (lf 1080976071694614604) (lf 1138823) (lf 1138823)) (node (lf 136901614297269) (lf 122606955659306) (lf 136901614297269) (lf 136901614297269)) (node (lf 1585337443753263136) (lf 1044926380263669798) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 3326229)) (node (node (lf 10182836931262867980292) (lf 1080949679992766492) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11953940565911115702338) (lf 122609103372362) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1925227) (lf 882806689282687032) (lf 1925227) (lf 1925227)) (lf 3277139)) (node (node (lf 516111) (lf 7896134304032744914996) (lf 516111) (lf 516111)) (node (lf 44535523106831) (lf 882806686598234120) (lf 44535523106831) (lf 44535523106831)) (node (lf 112434676543674628493180980) (lf 972888577434910794) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 810737553593761820)) (node (node (lf 32439284441139) (lf 122608700391432) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526426882133) (lf 7748515297854340235284) (lf 66526426882133) (lf 66526426882133)) (lf 68727329366109) (lf 1135014320159031342))) (node (node (node (lf 565253) (lf 1135020368882270286) (lf 565253) (lf 565253)) (node (lf 102816351084699) (lf 990896933328093234) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 7748515309948968140842) (lf 1990891) (lf 1990891)) (lf 3359023)) (node (node (lf 1499287) (lf 1116991671687872552) (lf 1499287) (lf 1499287)) (node (lf 13893165191) (lf 1004423677678944344) (lf 13893165191) (lf 13893165191)) (node (lf 7584211023) (lf 9002983986652628320312) (lf 7584211023) (lf 7584211023)) (lf 3473761)) (node (node (lf 827433) (lf 9298086854736732602422) (lf 827433) (lf 827433)) (node (lf 50033618231379) (lf 1044946171204288520) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130791) (lf 1044950569519480914) (lf 16712130791) (lf 16712130791)) (lf 1080971123422527516)) (node (node (lf 3557187605) (lf 1004396185324437524) (lf 3557187605) (lf 3557187605)) (node (lf 121510733373595) (lf 8560235087493820203028) (lf 121510733373595) (lf 121510733373595)) (lf 1007727) (lf 878304194132918326))) (node (node (node (lf 145138219294724) (lf 1117024662070427760) (lf 145138219294724) (lf 145138219294724)) (node (lf 138551351525532) (lf 1044957721445335096) (lf 138551351525532) (lf 138551351525532)) (node (lf 827461) (lf 8560262121186212380714) (lf 827461) (lf 827461)) (lf 3375425)) (node (node (lf 3959660571) (lf 927853678659469352) (lf 3959660571) (lf 3959660571)) (node (lf 58829979639883) (lf 882786895388639240) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856946281) (lf 945863679390908484) (lf 62129856946281) (lf 62129856946281)) (lf 3285391)) (node (node (lf 57728185999399) (lf 7896134317226884448332) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327672045651) (lf 1098999263142838280) (lf 64327672045651) (lf 64327672045651)) (lf 113643491687329514818043960) (lf 10939433000)) (node (node (lf 16443154581) (lf 990896931314827284) (lf 16443154581) (lf 16443154581)) (node (lf 68725718605901) (lf 7969759143044550311974) (lf 68725718605901) (lf 68725718605901)) (lf 2105473) (lf 878307492936286266))) (node (node (node (lf 3422724115) (lf 8043591149838238384156) (lf 3422724115) (lf 3422724115)) (node (lf 1581241) (lf 1004413780866187334) (lf 1581241) (lf 1581241)) (node (lf 16577781959) (lf 8117459203021131530290) (lf 16577781959) (lf 16577781959)) (lf 3293511)) (node (node (lf 1279072873855819802) (lf 1117024657037197352) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 59928820162635) (lf 828755793682972680) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577880275) (lf 945864778902536262) (lf 16577880275) (lf 16577880275)) (lf 3539321)) (node (node (lf 8633913991695749628042) (lf 1080983764853276756) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48934106587207) (lf 9002776801278559600660) (lf 48934106587207) (lf 48934106587207)) (lf 9445854497302006923448) (lf 864786796906020910)) (node (node (lf 9076653869361651925142) (lf 1004418176765280294) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053652125) (lf 9002893904764476096550) (lf 139103053652125) (lf 139103053652125)) (lf 3162371) (lf 105564055699520))))) (node (node (node (node (node (lf 90117) (lf 1080969474624847936) (lf 90117) (lf 90117)) (node (lf 31339772813353) (lf 122606687453222) (lf 31339772813353) (lf 31339772813353)) (node (lf 138553297830044) (lf 972868784883367974) (lf 138553297830044) (lf 138553297830044)) (lf 3318163)) (node (node (lf 10403094675) (lf 7600923335263932383260) (lf 10403094675) (lf 10403094675)) (node (lf 565315) (lf 1044957722384859206) (lf 565315) (lf 565315)) (node (lf 13282196226605860044900) (lf 9002956961756329164850) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3342667)) (node (node (lf 14832345243) (lf 7084369478396991160372) (lf 14832345243) (lf 14832345243)) (node (lf 59928820162629) (lf 945849385739436040) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224480056519836713138) (lf 972886378411655238) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3416479)) (node (node (lf 11142328850567594852366) (lf 8855419057754612645974) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311441748167) (lf 9002812830075578630164) (lf 119311441748167) (lf 119311441748167)) (lf 8255135803) (lf 927848737299611694))) (node (node (node (lf 1335435) (lf 1135019269370642508) (lf 1335435) (lf 1335435)) (node (lf 16711688377) (lf 105014769844266) (lf 16711688377) (lf 16711688377)) (node (lf 942187) (lf 8560090984400371990570) (lf 942187) (lf 942187)) (lf 3359007)) (node (node (lf 10537312389) (lf 9298275991627431346204) (lf 10537312389) (lf 10537312389)) (node (lf 15369609413) (lf 122610311200848) (lf 15369609413) (lf 15369609413)) (node (lf 16040943787) (lf 909828287046959160) (lf 16040943787) (lf 16040943787)) (lf 3408215)) (node (node (lf 1564823) (lf 1080962874132299828) (lf 1564823) (lf 1564823)) (node (lf 131405532717255) (lf 101162317971464) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104664461493) (lf 115455969345616) (lf 139104664461493) (lf 139104664461493)) (lf 864780749122306076)) (node (node (lf 11289920815357227327506) (lf 115461539381256) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 2040025) (lf 7748524305053594992660) (lf 2040025) (lf 2040025)) (lf 14020088513050675347548) (lf 918841538447507508))) (node (node (node (lf 2617319431) (lf 131954482479188) (lf 2617319431) (lf 2617319431)) (node (lf 16980123835) (lf 1099000916571226162) (lf 16980123835) (lf 16980123835)) (node (lf 8929278100447367282850) (lf 7453376411968333201450) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326259)) (node (node (lf 14429642887) (lf 981884780365135912) (lf 14429642887) (lf 14429642887)) (node (lf 15638143175) (lf 1044957723861254236) (lf 15638143175) (lf 15638143175)) (node (lf 16175194347) (lf 1098979471933669432) (lf 16175194347) (lf 16175194347)) (lf 3195235)) (node (node (lf 10847144912192706764806) (lf 7600977398250670227520) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 133605361377491) (lf 7248412680) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 1098997064119713880) (lf 16577781943) (lf 16577781943)) (lf 98966985670696)) (node (node (lf 7852171285) (lf 882810540257738772) (lf 7852171285) (lf 7852171285)) (node (lf 9224371956933029675162) (lf 990873289130475540) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105583) (lf 927848737836482614))) (node (node (node (lf 11476885643) (lf 837755296490520604) (lf 11476885643) (lf 11476885643)) (node (lf 516151) (lf 1004413780731969604) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 9003056036550084984874) (lf 1892455) (lf 1892455)) (lf 3522881)) (node (node (lf 12550643867) (lf 1135019264605519912) (lf 12550643867) (lf 12550643867)) (node (lf 99740291233316286277107722) (lf 1044916484389896200) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194345) (lf 8560235113882099269700) (lf 16175194345) (lf 16175194345)) (lf 3506545)) (node (node (lf 57728185999369) (lf 1135019264605585484) (lf 57728185999369) (lf 57728185999369)) (node (lf 51133264076869) (lf 7231871355800711905300) (lf 51133264076869) (lf 51133264076869)) (lf 136905775325369) (lf 119859854393384)) (node (node (lf 93696104730989123407855638) (lf 122605479493652) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820701) (lf 801732000385220646) (lf 6241820701) (lf 6241820701)) (lf 8658034801) (lf 107214866645050)))) (node (node (node (node (lf 155659) (lf 1135014321366990912) (lf 155659) (lf 155659)) (node (lf 66524279136297) (lf 882810541734133802) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241853521) (lf 8560235097389424853030) (lf 6241853521) (lf 6241853521)) (lf 3227913)) (node (node (lf 14161207443) (lf 9150449837458353291292) (lf 14161207443) (lf 14161207443)) (node (lf 1614019) (lf 1099000917913403462) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860028456) (lf 1044932977333436466) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3490127)) (node (node (lf 1810589) (lf 864790090139303988) (lf 1810589) (lf 1810589)) (node (lf 13758980293) (lf 93465736462344) (lf 13758980293) (lf 13758980293)) (node (lf 68727597867109) (lf 1098987168515063878) (lf 68727597867109) (lf 68727597867109)) (lf 3359103)) (node (node (lf 16040452263) (lf 122606686879752) (lf 16040452263) (lf 16040452263)) (node (lf 118211661586583) (lf 7969822183543728963604) (lf 118211661586583) (lf 118211661586583)) (lf 16980598971) (lf 981880387217866798))) (node (node (node (lf 7158066364012550996100) (lf 981897979403911246) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11585104751532957909018) (lf 882810542271004722) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1990885) (lf 7748461266753439596586) (lf 1990885) (lf 1990885)) (lf 3260709)) (node (node (lf 1237015) (lf 837768490630152232) (lf 1237015) (lf 1237015)) (node (lf 56630687948871) (lf 134155384815696) (lf 56630687948871) (lf 56630687948871)) (node (lf 1126030764498567338) (lf 1044936275599687736) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3391835)) (node (node (lf 270365) (lf 9150666023434607001652) (lf 270365) (lf 270365)) (node (lf 130856783569094) (lf 990899676335603720) (lf 130856783569094) (lf 130856783569094)) (node (lf 1135041812513980596) (lf 120953527566416) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 927848736091652124)) (node (node (lf 6863008549520194945170) (lf 127558314950664) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51133398212635) (lf 7748542319452104507412) (lf 51133398212635) (lf 51133398212635)) (lf 17249050869) (lf 963877534721294388))) (node (node (node (lf 13355901063) (lf 1080981571400237142) (lf 13355901063) (lf 13355901063)) (node (lf 12953493661) (lf 1004413779926663224) (lf 12953493661) (lf 12953493661)) (node (lf 7047258181) (lf 8560199070791429079082) (lf 7047258181) (lf 7047258181)) (lf 3506487)) (node (node (lf 14564139157) (lf 102260219002920) (lf 14564139157) (lf 14564139157)) (node (lf 15570878660) (lf 127558314983528) (lf 15570878660) (lf 15570878660)) (node (lf 16040943823) (lf 891820485607211076) (lf 16040943823) (lf 16040943823)) (lf 3342691)) (node (node (lf 1035927981531652258) (lf 963875879145603136) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1089990970752647314) (lf 115455969345544) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 66528306077785) (lf 102265520603176)) (node (node (lf 134702591025331) (lf 909832138022010900) (lf 134702591025331) (lf 134702591025331)) (node (lf 6241869909) (lf 1098959680724369428) (lf 6241869909) (lf 6241869909)) (lf 2056431) (lf 981884785264377910))) (node (node (node (lf 1679499) (lf 85767544438812) (lf 1679499) (lf 1679499)) (node (lf 1564855) (lf 1004421477313478724) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 8560118010396182773810) (lf 6912794663) (lf 6912794663)) (lf 3227973)) (node (node (lf 12550627467) (lf 117653516222504) (lf 12550627467) (lf 12550627467)) (node (lf 8043708269824413548682) (lf 828753594659684360) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7852679251) (lf 990899677409542212) (lf 7852679251) (lf 7852679251)) (lf 3309941)) (node (node (lf 7181033515) (lf 981897974504915022) (lf 7181033515) (lf 7181033515)) (node (lf 64327403610133) (lf 8560036929110215540756) (lf 64327403610133) (lf 64327403610133)) (lf 136905641107641) (lf 138549404860456)) (node (node (lf 135802102669479) (lf 1004396186532397094) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718556749) (lf 8117396146029278461990) (lf 68725718556749) (lf 68725718556749)) (lf 8657969217) (lf 1116994973108994106)))) (node (node (node (node (lf 1204357) (lf 112163272949836) (lf 1204357) (lf 1204357)) (node (lf 66524816023593) (lf 909832139498405930) (lf 66524816023593) (lf 66524816023593)) (node (lf 1585337443753328720) (lf 8560280133385698639910) (lf 1585337443753328720) (lf 1585337443753328720)) (lf 3178773)) (node (node (lf 1220629) (lf 8043708243428550230044) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 1004423676739420234) (lf 1613893) (lf 1613893)) (node (lf 16712016101) (lf 7969876246530466807864) (lf 16712016101) (lf 16712016101)) (lf 3342673)) (node (node (lf 516129) (lf 8043699249423435006004) (lf 516129) (lf 516129)) (node (lf 1695823) (lf 990889780730806280) (lf 1695823) (lf 1695823)) (node (lf 66528305913909) (lf 1098989367538090058) (lf 66528305913909) (lf 66528305913909)) (lf 89620666974236)) (node (node (lf 1974465) (lf 105015708942344) (lf 1974465) (lf 1974465)) (node (lf 9076798001593970114710) (lf 7305793440084505690132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16846250171) (lf 1116988376039227438))) (node (node (node (lf 4630585349) (lf 1117005968225271886) (lf 4630585349) (lf 4630585349)) (node (lf 12550758555) (lf 122607492530226) (lf 12550758555) (lf 12550758555)) (node (lf 1990887) (lf 7305793452179133595690) (lf 1990887) (lf 1990887)) (lf 3457321)) (node (node (lf 5838921751) (lf 963869282075574312) (lf 5838921751) (lf 5838921751)) (node (lf 12027736550504384708614) (lf 122609640243282) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8389501005) (lf 9002956965054864048184) (lf 8389501005) (lf 8389501005)) (lf 3375457)) (node (node (lf 1466531) (lf 9150449851752004452406) (lf 1466531) (lf 1466531)) (node (lf 7583965261) (lf 1044943972181000200) (lf 7583965261) (lf 7583965261)) (node (lf 8121147447) (lf 972892975481421906) (lf 8121147447) (lf 8121147447)) (lf 981874339434151964)) (node (node (lf 8929061901273685835922) (lf 134155384815624) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12765696388745191309338) (lf 81371108868116) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 1056891) (lf 1116999922052169780))) (node (node (node (lf 145136138895364) (lf 1080983770423492698) (lf 145136138895364) (lf 145136138895364)) (node (lf 105565599989916) (lf 972882535221231672) (lf 105565599989916) (lf 105565599989916)) (node (lf 893029) (lf 93465736773674) (lf 893029) (lf 893029)) (lf 3506491)) (node (node (lf 14497022102) (lf 1080969471201902632) (lf 14497022102) (lf 14497022102)) (node (lf 1663051) (lf 747678904554258440) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 8117477227315245695044) (lf 16040714415) (lf 16040714415)) (lf 3342697)) (node (node (lf 3825541159) (lf 8855419045659984740416) (lf 3825541159) (lf 3825541159)) (node (lf 64327403610195) (lf 118754504278024) (lf 64327403610195) (lf 64327403610195)) (lf 113643749955258445950943320) (lf 112161125400616)) (node (node (lf 12416622741) (lf 1004418175557320724) (lf 12416622741) (lf 12416622741)) (node (lf 51133398294605) (lf 7305676356389798494246) (lf 51133398294605) (lf 51133398294605)) (lf 1958111) (lf 1135007172595253302))) (node (node (node (lf 112160656146564) (lf 1116978477548240924) (lf 112160656146564) (lf 112160656146564)) (node (lf 11806492703664705568800) (lf 122608700719172) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257831) (lf 8117450195821876772914) (lf 15638257831) (lf 15638257831)) (lf 3162439)) (node (node (lf 1286173) (lf 138546787287080) (lf 1286173) (lf 1286173)) (node (lf 1679437) (lf 1044926379994693640) (lf 1679437) (lf 1679437)) (node (lf 16846332147) (lf 1098986069003436100) (lf 16846332147) (lf 16846332147)) (lf 3424633)) (node (node (lf 1053944579064422562) (lf 8855419053356566134862) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327135043605) (lf 7231889370199221420052) (lf 64327135043605) (lf 64327135043605)) (lf 9445854497302812360920) (lf 819750800632234030)) (node (node (lf 135801968418967) (lf 1004411579695415334) (lf 135801968418967) (lf 135801968418967)) (node (lf 139103053766861) (lf 7748515307749944885286) (lf 139103053766861) (lf 139103053766861)) (lf 17249018097) (lf 918841539252813888)))) (node (node (node (node (lf 1204359) (lf 1080976073842098252) (lf 1204359) (lf 1204359)) (node (lf 12953526455) (lf 990896932791222314) (lf 12953526455) (lf 12953526455)) (node (lf 1585337443484827680) (lf 9003056034351061729318) (lf 1585337443484827680) (lf 1585337443484827680)) (lf 3375389)) (node (node (lf 10182981046450943836164) (lf 1116978477548601372) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11953868503918561476612) (lf 1098989372571549770) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7315742795) (lf 9002893914660080746552) (lf 7315742795) (lf 7315742795)) (lf 3293523)) (node (node (lf 10551816850932691550222) (lf 8043708256622689763380) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 61028197556295) (lf 101160438923272) (lf 61028197556295) (lf 61028197556295)) (node (lf 112434676557187076642734132) (lf 9003002010946742485066) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 878300893853155356)) (node (node (lf 63225610018867) (lf 122608834625544) (lf 63225610018867) (lf 63225610018867)) (node (lf 8120901719) (lf 8117450179329202356244) (lf 8120901719) (lf 8120901719)) (lf 114852675792889672658419804) (lf 878301994975412276))) (node (node (node (lf 1220741) (lf 117660831105108) (lf 1220741) (lf 1220741)) (node (lf 138001260044443) (lf 1004423675128807474) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925315) (lf 8117450191423830261802) (lf 1925315) (lf 1925315)) (lf 3506479)) (node (node (lf 1761431) (lf 864791188308672552) (lf 1761431) (lf 1761431)) (node (lf 14430036103) (lf 1044957723592818776) (lf 14430036103) (lf 14430036103)) (node (lf 7584210991) (lf 8560280143281303289912) (lf 7584210991) (lf 7584210991)) (lf 3490145)) (node (node (lf 1315106070263562244) (lf 963870381587464246) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 63227757764691) (lf 111057922768904) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712130775) (lf 9003056058540317540434) (lf 16712130775) (lf 16712130775)) (lf 1116999920441557020)) (node (node (lf 7852171315) (lf 860285395295158292) (lf 7852171315) (lf 7852171315)) (node (lf 138003407855819) (lf 945837292856688660) (lf 138003407855819) (lf 138003407855819)) (lf 974959) (lf 864791194952532022))) (node (node (node (lf 5033517067) (lf 1135039058432458864) (lf 5033517067) (lf 5033517067)) (node (lf 138550948823196) (lf 105015709368376) (lf 138550948823196) (lf 138550948823196)) (node (lf 16443580645) (lf 9002983978956046925866) (lf 16443580645) (lf 16443580645)) (lf 3408193)) (node (node (lf 6107144219) (lf 112155823800360) (lf 6107144219) (lf 6107144219)) (node (lf 58829174300683) (lf 909808493555515400) (lf 58829174300683) (lf 58829174300683)) (node (lf 62129722695761) (lf 990899676335702084) (lf 62129722695761) (lf 62129722695761)) (lf 3375473)) (node (node (lf 57727112241161) (lf 8855365009061525962828) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132995624981) (lf 127550597431304) (lf 51132995624981) (lf 51132995624981)) (lf 113643749955258445145505848) (lf 13086916648)) (node (node (lf 1098979476296319124) (lf 1004423673115541524) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51133398229021) (lf 8117333095634495160358) (lf 51133398229021) (lf 51133398229021)) (lf 8658067577) (lf 918836589504331834))) (node (node (node (lf 5570207763) (lf 9150395794262824747036) (lf 5570207763) (lf 5570207763)) (node (lf 17248559289) (lf 122608834707526) (lf 17248559289) (lf 17248559289)) (node (lf 15503777959) (lf 891810590002561074) (lf 15503777959) (lf 15503777959)) (lf 3342663)) (node (node (lf 1279072873654468628) (lf 1135039055815114792) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 51132458688581) (lf 882798990016725000) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577880243) (lf 108858899562566) (lf 16577880243) (lf 16577880243)) (lf 3187075)) (node (node (lf 892971) (lf 1117012562409111636) (lf 892971) (lf 892971)) (node (lf 12618104419557713788998) (lf 7231925398996240449556) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 9445854496202495295672) (lf 878307492130979886)) (node (node (lf 9076653869361651826838) (lf 1004421475300212774) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138553297944780) (lf 891803991053746214) (lf 138553297944780) (lf 138553297944780)) (lf 3187075) (lf 107215269298240))))) (node (node (node (node (node (lf 548869) (lf 1080971125838446656) (lf 548869) (lf 548869)) (node (lf 66524279136309) (lf 1099000915765919782) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827035) (lf 1044926379995037734) (lf 1827035) (lf 1827035)) (lf 3326211)) (node (node (lf 12013707411) (lf 864776895999770652) (lf 12013707411) (lf 12013707411)) (node (lf 581699) (lf 108858899480639) (lf 581699) (lf 581699)) (node (lf 13282160193960349040680) (lf 8560280139982768406578) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3359055)) (node (node (lf 1286293) (lf 819754093865517108) (lf 1286293) (lf 1286293)) (node (lf 59929625501773) (lf 972870983906312200) (lf 59929625501773) (lf 59929625501773)) (node (lf 2007157) (lf 990900776921169990) (lf 2007157) (lf 2007157)) (lf 3441021)) (node (node (lf 11142328850567594819598) (lf 9298276037806919712880) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119311441649815) (lf 7231952420594004721684) (lf 119311441649815) (lf 119311441649815)) (lf 16980599027) (lf 95668451049518))) (node (node (node (lf 1597579) (lf 113260637093966) (lf 1597579) (lf 1597579)) (node (lf 1116998273120780468) (lf 1098983323848310826) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 13060808272824844976194) (lf 9002812842170206535722) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3490079)) (node (node (lf 12147990677) (lf 918829986595848232) (lf 12147990677) (lf 12147990677)) (node (lf 15369543813) (lf 127558314950736) (lf 15369543813) (lf 15369543813)) (node (lf 16846250187) (lf 945857082321141816) (lf 16846250187) (lf 16846250187)) (lf 3424599)) (node (node (lf 1826967) (lf 1116991671688134708) (lf 1826967) (lf 1826967)) (node (lf 1071978770998051014) (lf 107757508788232) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1135043461982863588) (lf 1098993765584617552) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 878307490923020316)) (node (node (lf 102816619602099) (lf 122609640030216) (lf 102816619602099) (lf 102816619602099)) (node (lf 1794139) (lf 891794097328144404) (lf 1794139) (lf 1794139)) (lf 14020102025498824900700) (lf 927840490224205876))) (node (node (node (lf 4764803079) (lf 136352529055828) (lf 4764803079) (lf 4764803079)) (node (lf 12550840477) (lf 882810542673657912) (lf 12550840477) (lf 12550840477)) (node (lf 1876069) (lf 891806190077001770) (lf 1876069) (lf 1876069)) (lf 3375413)) (node (node (lf 14429905047) (lf 1080963973643681832) (lf 14429905047) (lf 14429905047)) (node (lf 15638143173) (lf 120959097733212) (lf 15638143173) (lf 15638143173)) (node (lf 16175194343) (lf 891820483728162884) (lf 16175194343) (lf 16175194343)) (lf 3228003)) (node (node (lf 100617059360903) (lf 918839882737614912) (lf 100617059360903) (lf 100617059360903)) (node (lf 1089990970954113218) (lf 134148203872264) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577650871) (lf 1044956067077619804) (lf 16577650871) (lf 16577650871)) (lf 107214463729704)) (node (node (lf 11363716797751741530132) (lf 1004410478975811604) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9224371956933029609626) (lf 9003001981259928535060) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105567) (lf 107214598209590))) (node (node (node (lf 13624369291) (lf 864776894657396764) (lf 13624369291) (lf 13624369291)) (node (lf 516143) (lf 122608700489796) (lf 516143) (lf 516143)) (node (lf 7986815079) (lf 828760193340211250) (lf 7986815079) (lf 7986815079)) (lf 3547567)) (node (node (lf 14698127515) (lf 113255335444520) (lf 14698127515) (lf 14698127515)) (node (lf 120410416455883) (lf 81371108376584) (lf 120410416455883) (lf 120410416455883)) (node (lf 17248952553) (lf 945863681135755332) (lf 17248952553) (lf 17248952553)) (lf 3539313)) (node (node (lf 10920940896786378440712) (lf 8855401037858544992332) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 51133264076821) (lf 7305658332095684329492) (lf 51133264076821) (lf 51133264076821)) (lf 141303956283577) (lf 131952334995496)) (node (node (lf 93696104730989123407757334) (lf 1098983322371915796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369933) (lf 7231952430489609371686) (lf 8389369933) (lf 8389369933)) (lf 1056889) (lf 963872585778118714)))) (node (node (node (node (lf 9518817189505810874372) (lf 927853684363739212) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 35737953542185) (lf 1004410480452206634) (lf 35737953542185) (lf 35737953542185)) (node (lf 8657805393) (lf 945847188461338662) (lf 8657805393) (lf 8657805393)) (lf 3260681)) (node (node (lf 12013756563) (lf 918820091528314908) (lf 12013756563) (lf 12013756563)) (node (lf 1630403) (lf 122609103142986) (lf 1630403) (lf 1630403)) (node (lf 16175145191) (lf 7453367412465659838520) (lf 16175145191) (lf 16175145191)) (lf 3178833)) (node (node (lf 270363) (lf 9150449850652492824628) (lf 270363) (lf 270363)) (node (lf 14832738507) (lf 1098971775351734280) (lf 14832738507) (lf 14832738507)) (node (lf 68727597867093) (lf 945866977925791818) (lf 68727597867093) (lf 68727597867093)) (lf 3383707)) (node (node (lf 1071961176664260774) (lf 105014769303560) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804116066455) (lf 8117396136133673811988) (lf 135804116066455) (lf 135804116066455)) (lf 16846315739) (lf 981891932828155950))) (node (node (node (lf 1089541) (lf 981897981551394894) (lf 1089541) (lf 1089541)) (node (lf 11585104751532957843482) (lf 1004410480989077554) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876163) (lf 7969822195638356869162) (lf 1876163) (lf 1876163)) (lf 3309861)) (node (node (lf 3691175955) (lf 864790088797028392) (lf 3691175955) (lf 3691175955)) (node (lf 47834057990151) (lf 1004421478253002834) (lf 47834057990151) (lf 47834057990151)) (node (lf 68727060930637) (lf 101162318168120) (lf 68727060930637) (lf 68727060930637)) (lf 3473755)) (node (node (lf 532513) (lf 9298276004821570879540) (lf 532513) (lf 532513)) (node (lf 5436465229) (lf 107759387836424) (lf 5436465229) (lf 5436465229)) (node (lf 1135043461982748852) (lf 1098999263142838352) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 89620667334684)) (node (node (lf 8929061901273753084066) (lf 12818677768) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 67626072694859) (lf 9002920916466635718676) (lf 67626072694859) (lf 67626072694859)) (lf 17249050845) (lf 981883685752750132))) (node (node (node (lf 13356032135) (lf 1135024764781297750) (lf 13356032135) (lf 13356032135)) (node (lf 16980123829) (lf 122607895183416) (lf 16980123829) (lf 16980123829)) (node (lf 860261) (lf 909820590465564714) (lf 860261) (lf 860261)) (lf 3522871)) (node (node (lf 12349259924) (lf 981886979388424232) (lf 12349259924) (lf 12349259924)) (node (lf 127557845958852) (lf 1099005867393450088) (lf 127557845958852) (lf 127557845958852)) (node (lf 16040943791) (lf 9002902928456405270596) (lf 16040943791) (lf 16040943791)) (lf 3178857)) (node (node (lf 1035923583015338118) (lf 981890277923520576) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8929206034056095482002) (lf 1098993765584617480) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 66528306077753) (lf 107214866432040)) (node (node (lf 12148170901) (lf 1004413777510744084) (lf 12148170901) (lf 12148170901)) (node (lf 6241869901) (lf 6567806593440074252326) (lf 6241869901) (lf 6241869901)) (lf 2056415) (lf 981891933365026870))) (node (node (node (lf 1286277) (lf 963856087935942684) (lf 1286277) (lf 1286277)) (node (lf 1564847) (lf 1004423676336767044) (lf 1564847) (lf 1564847)) (node (lf 16040927463) (lf 828760195219259442) (lf 16040927463) (lf 16040927463)) (lf 3260741)) (node (node (lf 14698111115) (lf 119852807913512) (lf 14698111115) (lf 14698111115)) (node (lf 8634004080183119200394) (lf 91264834125832) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7852679219) (lf 9003002007648207601732) (lf 7852679219) (lf 7852679219)) (lf 3342709)) (node (node (lf 102816082649227) (lf 1135020364117213262) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045637) (lf 747678909252026388) (lf 64327672045637) (lf 64327672045637)) (lf 141303956185273) (lf 138551552344104)) (node (node (lf 135802102669463) (lf 1004400584578973734) (lf 135802102669463) (lf 135802102669463)) (node (lf 51132995575837) (lf 8560118003799113007142) (lf 51132995575837) (lf 51132995575837)) (lf 1056833) (lf 1116999922454822970)))) (node (node (node (node (lf 1335429) (lf 963882483530252364) (lf 1335429) (lf 1335429)) (node (lf 106115288719541) (lf 1004413778987139114) (lf 106115288719541) (lf 106115288719541)) (node (lf 1585317652275527712) (lf 990883184735125542) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3277077)) (node (node (lf 46732801122323) (lf 963856087936303132) (lf 46732801122323) (lf 46732801122323)) (node (lf 55531042086981) (lf 1044957722653294666) (lf 55531042086981) (lf 55531042086981)) (node (lf 16712081641) (lf 8117450199120411656248) (lf 16712081641) (lf 16712081641)) (lf 3162451)) (node (node (lf 221207) (lf 9150503893848021368884) (lf 221207) (lf 221207)) (node (lf 44535523139655) (lf 97863783038984) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727329169461) (lf 8117513259410799607882) (lf 68727329169461) (lf 68727329169461)) (lf 783715955829489692)) (node (node (lf 16107700398) (lf 122607894986760) (lf 16107700398) (lf 16107700398)) (node (lf 1777753) (lf 7453367392674450538516) (lf 1777753) (lf 1777753)) (lf 16846119099) (lf 1116999921649516590))) (node (node (node (lf 172037) (lf 1117005970372755534) (lf 172037) (lf 172037)) (node (lf 16845856939) (lf 1004418177570586674) (lf 16845856939) (lf 16845856939)) (node (lf 1892547) (lf 7453367404769078444074) (lf 1892547) (lf 1892547)) (lf 3522857)) (node (node (lf 1237139) (lf 981883680853491752) (lf 1237139) (lf 1237139)) (node (lf 14430101703) (lf 1098993770618060882) (lf 14430101703) (lf 14430101703)) (node (lf 110016824881924623630630988) (lf 8560262128882793775160) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3408225)) (node (node (lf 434217) (lf 9150503894947532996662) (lf 434217) (lf 434217)) (node (lf 1513271052884099148) (lf 108858899480584) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 7986667575) (lf 990907373990936658) (lf 7986667575) (lf 7986667575)) (lf 981891931620196380)) (node (node (lf 1482805) (lf 1004393986301149204) (lf 1482805) (lf 1482805)) (node (lf 121510733439179) (lf 1098959680724140052) (lf 121510733439179) (lf 121510733439179)) (lf 1056887) (lf 1135014320561684532))) (node (node (node (lf 1188972292462395396) (lf 1117012567442522202) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 138551351525556) (lf 1004421476508172344) (lf 138551351525556) (lf 138551351525556)) (node (lf 7852564549) (lf 1098971775352045610) (lf 7852564549) (lf 7852564549)) (lf 3522875)) (node (node (lf 14497022100) (lf 1116998268757737512) (lf 14497022100) (lf 14497022100)) (node (lf 50033081294923) (lf 765693303332175880) (lf 50033081294923) (lf 50033081294923)) (node (lf 8855513644349823500462) (lf 909834884116725828) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3195245)) (node (node (lf 2751782921) (lf 9150666030031676768320) (lf 2751782921) (lf 2751782921)) (node (lf 48933972369429) (lf 1044956066809085960) (lf 48933972369429) (lf 48933972369429)) (lf 113643749955258445950943288) (lf 113260637044776)) (node (node (lf 16443187381) (lf 972882532805312532) (lf 16443187381) (lf 16443187381)) (node (lf 68725718605909) (lf 7453250308979743342630) (lf 68725718605909) (lf 68725718605909)) (lf 1958079) (lf 1135014320695902262))) (node (node (node (lf 5301985295) (lf 1134992876326158364) (lf 5301985295) (lf 5301985295)) (node (lf 1441222253865320480) (lf 1098986074036666436) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16040911047) (lf 882803390747803698) (lf 16040911047) (lf 16040911047)) (lf 3211591)) (node (node (lf 10478164982626875818004) (lf 1117010363385823272) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 44535388921925) (lf 91266713174024) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443662547) (lf 909835981749305414) (lf 16443662547) (lf 16443662547)) (lf 3449251)) (node (node (lf 1053937981793255562) (lf 981902372551442516) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102762089264516544363790356) (lf 765693305882492948) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9445854497302812229816) (lf 878301994572759086)) (node (node (lf 7010591510958326464662) (lf 1004413778718703654) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733389981) (lf 7969876236634862157862) (lf 121510733389981) (lf 121510733389981)) (lf 17249018049) (lf 927847087293972544)))) (node (node (node (node (lf 1335431) (lf 1117004868713644108) (lf 1335431) (lf 1335431)) (node (lf 16711622839) (lf 1004423674591936554) (lf 16711622839) (lf 16711622839)) (node (lf 843877) (lf 1098969576329019430) (lf 843877) (lf 843877)) (lf 3391773)) (node (node (lf 10182981059645083369476) (lf 1134992876326518812) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11953940561512599404548) (lf 1099000918181838922) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315742763) (lf 891813888537444408) (lf 7315742763) (lf 7315742763)) (lf 3342675)) (node (node (lf 1269911) (lf 9150512901047276126260) (lf 1269911) (lf 1269911)) (node (lf 43435743043599) (lf 972878680487821320) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104933028083) (lf 1044946171472969802) (lf 139104933028083) (lf 139104933028083)) (lf 819744752848519196)) (node (node (lf 11289920815357227335731) (lf 122609103093768) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 8120901717) (lf 8560172037099036901396) (lf 8120901717) (lf 8120901717)) (lf 14020102025499227619436) (lf 878304193998700596))) (node (node (node (lf 1613957) (lf 119857706909780) (lf 1613957) (lf 1613957)) (node (lf 9224227823600260169882) (lf 1044957721042681906) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 8560172049193664806954) (lf 1925283) (lf 1925283)) (lf 3162419)) (node (node (lf 12282159251) (lf 918834384642424872) (lf 12282159251) (lf 12282159251)) (node (lf 8486466157489704943750) (lf 122610042896472) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960527) (lf 990893080339775544) (lf 7449960527) (lf 7449960527)) (lf 3514795)) (node (node (lf 1368103) (lf 1080963973643927606) (lf 1368103) (lf 1368103)) (node (lf 63228026216531) (lf 115454224498696) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130743) (lf 1098993765584830546) (lf 16712130743) (lf 16712130743)) (lf 1135014318951071772)) (node (node (lf 64324987412501) (lf 1004400583371014164) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407790235) (lf 9002956945263654748180) (lf 138003407790235) (lf 138003407790235)) (lf 14093889000144529899582) (lf 878307492667850806))) (node (node (node (lf 1269899) (lf 1135043456478969976) (lf 1269899) (lf 1269899)) (node (lf 138551351476380) (lf 122607895412792) (lf 138551351476380) (lf 138551351476380)) (node (lf 15638241477) (lf 8560280135584721895466) (lf 15638241477) (lf 15638241477)) (lf 3440961)) (node (node (lf 6107389979) (lf 981896874993221672) (lf 6107389979) (lf 6107389979)) (node (lf 58829979607051) (lf 81369229328392) (lf 58829979607051) (lf 58829979607051)) (node (lf 13577380161132323242088) (lf 107759387934788) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3408241)) (node (node (lf 3825541129) (lf 9150512914241415659596) (lf 3825541129) (lf 3825541129)) (node (lf 64327135158341) (lf 134148204101640) (lf 64327135158341) (lf 64327135158341)) (lf 113643749955257345633878072) (lf 117658683621416)) (node (node (lf 1499191) (lf 1044940126843371540) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 8560054953404329705510) (lf 68725718605853) (lf 68725718605853)) (lf 8658067569) (lf 918841538850160698))) (node (node (node (lf 3422740499) (lf 7084369465202851627036) (lf 3422740499) (lf 3422740499)) (node (lf 2105537) (lf 1004418178912763974) (lf 2105537) (lf 2105537)) (node (lf 1908841) (lf 9002902918560800620594) (lf 1908841) (lf 1908841)) (lf 3162443)) (node (node (lf 1279072873855819796) (lf 1135043453861691432) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 59928551710789) (lf 891806189405683720) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846315731) (lf 1098987168514834502) (lf 16846315731) (lf 16846315731)) (lf 3219847)) (node (node (lf 20133543978) (lf 1135026961187029076) (lf 20133543978) (lf 20133543978)) (node (lf 12618104419557713788950) (lf 7305712375291212873748) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2056315) (lf 918829992434565166)) (node (node (lf 9076653868811560468630) (lf 1004423674323501094) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510666272924) (lf 891803992932794406) (lf 121510666272924) (lf 121510666272924)) (lf 3219847) (lf 963877535526600768))))) (node (node (node (node (node (lf 90119) (lf 1116999922857476160) (lf 90119) (lf 90119)) (node (lf 35737953558569) (lf 860285396771553322) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827031) (lf 91266713518118) (lf 1827031) (lf 1827031)) (lf 3178761)) (node (node (lf 14161191059) (lf 8043645193033766928412) (lf 14161191059) (lf 14161191059)) (node (lf 614467) (lf 108864469827654) (lf 614467) (lf 614467)) (node (lf 13282196222757368004648) (lf 990889781804892210) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3408207)) (node (node (lf 14832345237) (lf 9150404814656219037748) (lf 14832345237) (lf 14832345237)) (node (lf 59929625468997) (lf 990885382684229640) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727597867123) (lf 9003002008747719229510) (lf 68727597867123) (lf 68727597867123)) (lf 3506557)) (node (node (lf 11745452199) (lf 105013292728328) (lf 11745452199) (lf 11745452199)) (node (lf 135804250415255) (lf 828743700665794580) (lf 135804250415255) (lf 135804250415255)) (lf 16980599019) (lf 107214061338670))) (node (node (node (lf 1335443) (lf 113262784577614) (lf 1335443) (lf 1335443)) (node (lf 1531963) (lf 1099000916034355242) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 7231952432688632627242) (lf 1892581) (lf 1892581)) (lf 3178789)) (node (node (lf 12147925125) (lf 95663149137960) (lf 12147925125) (lf 12147925125)) (node (lf 1026932878448541828) (lf 12818677840) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16846250155) (lf 972878680488017976) (lf 16846250155) (lf 16846250155)) (lf 3490135)) (node (node (lf 122058542629014) (lf 9150548929844295155764) (lf 122058542629014) (lf 122058542629014)) (node (lf 122059683872966) (lf 945863679390810120) (lf 122059683872966) (lf 122059683872966)) (node (lf 1135043461982863540) (lf 118754504278096) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 918841536836894748)) (node (node (lf 102816485367955) (lf 122610042732552) (lf 102816485367955) (lf 102816485367955)) (node (lf 51133398278219) (lf 9002902902068126203924) (lf 51133398278219) (lf 51133398278219)) (lf 16980599029) (lf 927848737702264884))) (node (node (node (lf 4765048839) (lf 138551552344148) (lf 4765048839) (lf 4765048839)) (node (lf 16980074677) (lf 1004410481391730744) (lf 16980074677) (lf 16980074677)) (node (lf 7315726437) (lf 8560181056392919564330) (lf 7315726437) (lf 7315726437)) (lf 3359031)) (node (node (lf 14563860629) (lf 1116992771199516712) (lf 14563860629) (lf 14563860629)) (node (lf 127557845958852) (lf 122610311331932) (lf 127557845958852) (lf 127557845958852)) (node (lf 16175194319) (lf 7748524331441874059332) (lf 16175194319) (lf 16175194319)) (lf 3260771)) (node (node (lf 127005338427527) (lf 9150503900445091135552) (lf 127005338427527) (lf 127005338427527)) (node (lf 981902380672499858) (lf 990907372917112840) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9150697582724241866934) (lf 1098999263142969436) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 100066497314856)) (node (node (lf 12416622771) (lf 891817739512496148) (lf 12416622771) (lf 12416622771)) (node (lf 9224371956382669815962) (lf 1044916484659019796) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105535) (lf 963870386754863158))) (node (node (node (lf 13624500363) (lf 918820090991149084) (lf 13624500363) (lf 13624500363)) (node (lf 1581247) (lf 945863686705791044) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 7969822200036403380274) (lf 7047274567) (lf 7047274567)) (lf 3178821)) (node (node (lf 12550627475) (lf 1080977167783411752) (lf 12550627475) (lf 12550627475)) (node (lf 129207314784459) (lf 1098959680723648520) (lf 129207314784459) (lf 129207314784459)) (node (lf 140753663541480) (lf 9002956971651933814852) (lf 140753663541480) (lf 140753663541480)) (lf 3178869)) (node (node (lf 3959808043) (lf 9298140910026889052236) (lf 3959808043) (lf 3959808043)) (node (lf 64327403610181) (lf 7453232284685629177876) (lf 64327403610181) (lf 64327403610181)) (lf 136905641238745) (lf 136350381572136)) (node (node (lf 101717107957927) (lf 1099000914557960212) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241755165) (lf 828753596270444582) (lf 6241755165) (lf 6241755165)) (lf 8658034753) (lf 963877535123947578)))) (node (node (node (node (lf 1106053) (lf 927853686511222860) (lf 1106053) (lf 1106053)) (node (lf 66524816023605) (lf 891817740988891178) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241787937) (lf 9002956955159259398182) (lf 6241787937) (lf 6241787937)) (lf 3293449)) (node (node (lf 14161240211) (lf 8043699236229295472668) (lf 14161240211) (lf 14161240211)) (node (lf 1663171) (lf 1004418179181199434) (lf 1663171) (lf 1663171)) (node (lf 16712016103) (lf 882806687403638840) (lf 16712016103) (lf 16712016103)) (lf 3211601)) (node (node (lf 270359) (lf 7600977391653600460852) (lf 270359) (lf 270359)) (node (lf 14832738501) (lf 97861903990792) (lf 14832738501) (lf 14832738501)) (node (lf 68727597867061) (lf 990902974870585418) (lf 68727597867061) (lf 68727597867061)) (lf 3506559)) (node (node (lf 1581231) (lf 122606955347976) (lf 1581231) (lf 1581231)) (node (lf 8191327264458147414166) (lf 8560117993903508357140) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16846315707) (lf 1080959579020197934))) (node (node (node (lf 1409359877) (lf 1080977171206242382) (lf 1409359877) (lf 1409359877)) (node (lf 12550824107) (lf 1004411580500721714) (lf 12550824107) (lf 12550824107)) (node (lf 1876131) (lf 8117396148228301717546) (lf 1876131) (lf 1876131)) (lf 3326245)) (node (node (lf 5838659603) (lf 918833285130780712) (lf 5838659603) (lf 5838659603)) (node (lf 12027664488512300269574) (lf 1004423677276291154) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8389533805) (lf 1098979471933440056) (lf 8389533805) (lf 8389533805)) (lf 3490139)) (node (node (lf 1368227) (lf 7527136373262611120182) (lf 1368227) (lf 1368227)) (node (lf 62127843434573) (lf 1098986069003108360) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023543) (lf 127550597431376) (lf 2023543) (lf 2023543)) (lf 107212853379100)) (node (node (lf 8929043885775664726162) (lf 14966161416) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12765561280206010400794) (lf 945837291111841812) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 16980549853) (lf 981891933230809140))) (node (node (node (lf 108862792450183) (lf 1135024766928781398) (lf 108862792450183) (lf 108862792450183)) (node (lf 16980123805) (lf 945860937456959544) (lf 16980123805) (lf 16980123805)) (node (lf 7852630117) (lf 990885382684540970) (lf 7852630117) (lf 7852630117)) (lf 3359035)) (node (node (lf 14496743572) (lf 918839882200645672) (lf 14496743572) (lf 14496743572)) (node (lf 15571026118) (lf 134153237332076) (lf 15571026118) (lf 15571026118)) (node (lf 16040911055) (lf 909834882237677636) (lf 16040911055) (lf 16040911055)) (lf 3211625)) (node (node (lf 1035927981061849222) (lf 1080969471202066496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51133264076883) (lf 990910671452045320) (lf 51133264076883) (lf 51133264076883)) (lf 66528305946681) (lf 105564055535656)) (node (node (lf 16443154611) (lf 122605479264276) (lf 16443154611) (lf 16443154611)) (node (lf 8389369947) (lf 6789167522324991524902) (lf 8389369947) (lf 8389369947)) (lf 2023663) (lf 1080971125167358006))) (node (node (node (lf 1679493) (lf 981870486713860124) (lf 1679493) (lf 1679493)) (node (lf 1581121) (lf 1044957722250641476) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 882803388868755506) (lf 16577798375) (lf 16577798375)) (lf 3293509)) (node (node (lf 14698373275) (lf 131948912214056) (lf 14698373275) (lf 14698373275)) (node (lf 8634058123378647646346) (lf 972868784883023880) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7718199347) (lf 1044942872938086468) (lf 7718199347) (lf 7718199347)) (lf 3252619)) (node (node (lf 129205167055019) (lf 8043744299713359953998) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132995510293) (lf 9002758786880050085908) (lf 51132995510293) (lf 51132995510293)) (lf 141303956054201) (lf 810743601377476654)) (node (node (lf 100617327796375) (lf 1004403883113906214) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718556701) (lf 828753598149492774) (lf 68725718556701) (lf 68725718556701)) (lf 17249050873) (lf 1135014320964337722)))) (node (node (node (node (lf 1597573) (lf 981896882039767116) (lf 1597573) (lf 1597573)) (node (lf 12416639157) (lf 105014769614890) (lf 12416639157) (lf 12416639157)) (node (lf 1585337443753328672) (lf 9003001991155533185062) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3293461)) (node (node (lf 46732801187861) (lf 981870486714220572) (lf 46732801187861) (lf 46732801187861)) (node (lf 46734412128261) (lf 111063493083210) (lf 46734412128261) (lf 46734412128261)) (node (lf 1117024664621465828) (lf 8560172056890246201400) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3227987)) (node (node (lf 221199) (lf 927840484922605620) (lf 221199) (lf 221199)) (node (lf 44535523139599) (lf 1098976173398310920) (lf 44535523139599) (lf 44535523139599)) (node (lf 112434528969722038816768052) (lf 9002956974950468698186) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 878297595318222876)) (node (node (lf 1466419) (lf 107764957872136) (lf 1466419) (lf 1466419)) (node (lf 5973401685) (lf 882786896194338836) (lf 5973401685) (lf 5973401685)) (lf 2072701) (lf 1135002774548742190))) (node (node (node (lf 4630683653) (lf 1135020366734786638) (lf 4630683653) (lf 4630683653)) (node (lf 16845856923) (lf 1004421476105519154) (lf 16845856923) (lf 16845856923)) (node (lf 1892515) (lf 882798990822244394) (lf 1892515) (lf 1892515)) (lf 3391789)) (node (node (lf 1237127) (lf 1080962874132037672) (lf 1237127) (lf 1237127)) (node (lf 15503843527) (lf 1099000918718709842) (lf 15503843527) (lf 15503843527)) (node (lf 1957999) (lf 972878681830260792) (lf 1957999) (lf 1957999)) (lf 3440993)) (node (node (lf 335877) (lf 927841584434233398) (lf 335877) (lf 335877)) (node (lf 1728595) (lf 111056043720712) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 9003002015344788996178) (lf 16712130803) (lf 16712130803)) (lf 1080953531236483100)) (node (node (lf 3825639475) (lf 860280997248581652) (lf 3825639475) (lf 3825639475)) (node (lf 138003542139083) (lf 8117513229723985657876) (lf 138003542139083) (lf 138003542139083)) (lf 1007735) (lf 837769597188259894))) (node (node (node (lf 1188972292462395396) (lf 1135026965952036954) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1135012671697354908) (lf 1004423675531460664) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 958565) (lf 9002956957358282653738) (lf 958565) (lf 958565)) (lf 3350935)) (node (node (lf 1269787) (lf 1135012667535654952) (lf 1269787) (lf 1269787)) (node (lf 43435877294091) (lf 801722100888010760) (lf 43435877294091) (lf 43435877294091)) (node (lf 1974385) (lf 9002920942854914785348) (lf 1974385) (lf 1974385)) (lf 3244397)) (node (node (lf 7046766631) (lf 927853679062138956) (lf 7046766631) (lf 7046766631)) (node (lf 51132995625029) (lf 120953527566344) (lf 51132995625029) (lf 51132995625029)) (lf 113643749955258445950812216) (lf 113262784528424)) (node (node (lf 134702591025301) (lf 1004421474092253204) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133398294557) (lf 765703201487142950) (lf 51133398294557) (lf 51133398294557)) (lf 9445859000902036996286) (lf 864793393975787578))) (node (node (node (lf 1204243) (lf 810733700471226396) (lf 1204243) (lf 1204243)) (node (lf 11806492703664705568800) (lf 1099000917779185732) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911015) (lf 9002893911361545863218) (lf 16040911015) (lf 16040911015)) (lf 3227975)) (node (node (lf 10478164982626875818004) (lf 1080983764853276712) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 51132727140427) (lf 801734195516096520) (lf 51132727140427) (lf 51132727140427)) (node (lf 16443662515) (lf 909835983628353606) (lf 16443662515) (lf 16443662515)) (lf 3473785)) (node (node (lf 1053944578863022218) (lf 1080981565829988436) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1761367) (lf 8560054943508725055508) (lf 1761367) (lf 1761367)) (lf 9187586568371679461560) (lf 837765199141748782)) (node (node (lf 9076653869361651925158) (lf 122606687223846) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766813) (lf 882796793678037030) (lf 139103053766813) (lf 139103053766813)) (lf 1157563659344281792) (lf 927848738507571264)))) (node (node (node (node (lf 1597575) (lf 1117004870861127756) (lf 1597575) (lf 1597575)) (node (lf 12953526453) (lf 1044940128319766570) (lf 12953526453) (lf 12953526453)) (node (lf 876647) (lf 6789203553321033809962) (lf 876647) (lf 876647)) (lf 3490077)) (node (node (lf 10537312403) (lf 8855419025868775440412) (lf 10537312403) (lf 10537312403)) (node (lf 11953940565910645915652) (lf 122609640030288) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181262891) (lf 909828285167910968) (lf 7181262891) (lf 7181262891)) (lf 3424597)) (node (node (lf 1564827) (lf 963869282075836468) (lf 1564827) (lf 1564827)) (node (lf 12322920481182758551566) (lf 990893079265738760) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 139104664576181) (lf 1098989367538319434) (lf 139104664576181) (lf 139104664576181)) (lf 878301993364799516)) (node (node (lf 11289920813158069854226) (lf 12818448392) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1777879) (lf 882786898073387028) (lf 1777879) (lf 1777879)) (lf 14020102025499227619420) (lf 864790095440904244))) (node (node (node (lf 13221666949) (lf 119859854393428) (lf 13221666949) (lf 13221666949)) (node (lf 12953542837) (lf 105015306715186) (lf 12953542837) (lf 12953542837)) (node (lf 1990851) (lf 882798992701292586) (lf 1990851) (lf 1990851)) (lf 3277107)) (node (node (lf 14429642899) (lf 100061195714600) (lf 14429642899) (lf 14429642899)) (node (lf 14564253893) (lf 1098997069152944216) (lf 14564253893) (lf 14564253893)) (node (lf 7449927759) (lf 1044936275868319800) (lf 7449927759) (lf 7449927759)) (lf 3539297)) (node (node (lf 30239724216359) (lf 1116992771199762486) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033618214931) (lf 118753162035208) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880279) (lf 990910672525819992) (lf 16577880279) (lf 16577880279)) (lf 95668450738216)) (node (node (lf 3825639445) (lf 860288693830090772) (lf 3825639445) (lf 3825639445)) (node (lf 9224371956933029675210) (lf 972858890620960788) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105595) (lf 918834390481076278))) (node (node (node (lf 1400971) (lf 1135043458626453624) (lf 1400971) (lf 1400971)) (node (lf 532543) (lf 1099000916973879352) (lf 532543) (lf 532543)) (node (lf 16443547845) (lf 9003001993354556440618) (lf 16443547845) (lf 16443547845)) (lf 3473729)) (node (node (lf 10537361555) (lf 1080976068271767592) (lf 10537361555) (lf 10537361555)) (node (lf 99740291233317385855918146) (lf 945837291111350280) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13577380161132323242064) (lf 1098986069003206724) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3457393)) (node (node (lf 7046897705) (lf 981896874993287244) (lf 7046897705) (lf 7046897705)) (node (lf 46734814781461) (lf 6272640663966070390804) (lf 46734814781461) (lf 46734814781461)) (lf 136905775554745) (lf 117660831105064)) (node (node (lf 31339772796967) (lf 1044957719029415956) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241820749) (lf 765703203366191142) (lf 6241820749) (lf 6241820749)) (lf 1056893) (lf 927843788759089210))) (node (node (node (lf 5570453523) (lf 819740899725983772) (lf 5570453523) (lf 5570453523)) (node (lf 17248559289) (lf 1004421477447696454) (lf 17248559289) (lf 17248559289)) (node (lf 66527500754985) (lf 909824988512075826) (lf 66527500754985) (lf 66527500754985)) (lf 3195211)) (node (node (lf 10537361557) (lf 810743596075876398) (lf 10537361557) (lf 10537361557)) (node (lf 59929625469003) (lf 909820588183601160) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846315699) (lf 8117513257211776352326) (lf 16846315699) (lf 16846315699)) (lf 3375485)) (node (node (lf 1433647) (lf 1135039055815114836) (lf 1433647) (lf 1433647)) (node (lf 12618104419557713690646) (lf 801722102901522452) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 8389615707) (lf 918841538044854318)) (node (node (lf 1515577) (lf 1044957720237375526) (lf 1515577) (lf 1515577)) (node (lf 138553297944732) (lf 909818389563260966) (lf 138553297944732) (lf 138553297944732)) (lf 3285391) (lf 981890282822516800))))))
set_option maxRecDepth 524288 in
private def p22191 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9b40c64171826205c20bac13102e905ce09881729a970a3c6a543bf880a0efa178c28f05e10bae14782ea85d30a3c17441c982660722193c409064d0c9620483248657102419541f784d607da0fdc26b03f507f613581fc868b0a441a2423d84d208f20a7c12f029d052e097814a82a304bc0a84177826205da0d5c133035506be09981ae869b0a441a6434785220d1a0a4c12f02910e4e20383928723101c1c841f984d607e20d9c133036506b609981ac836304cc0d84179826205e215ec28d05790bb614782ec85df0a3c177434b85220d2a1c7c407071d0f1e20283c6878710141e143c1880a0f021e2c4050789354e1478d529c370a3470d4e17843a385a6f6c2911bd937760988ddc997304cc65c4319825e0c626adc03f1ab5389e1f08df49c4b00dc14f4e2380f6303a325c64b0d4f1af435346498dea1922710c3951c26249270fc5170dd70a7c33786ea9c3b01e46074bf997e62fe270dc04d08f60af214fc283053d386621a801f0299385e135853d017207e270ac5ed082d0d26148834897e738545b4837317e538561b0835d16c5384e1f18df49c230d846704ce386e60d846714e0f8bca383419c86a90d561c3438186b30d46371c087837c8c4319943104df5825a37d2706c0dd0b06382e19c83b09c131314261844283eb09ac05c81f49c0f037c0154e0582560f8c701c5e51b8e154c700c6b70de71bd43794dff82560f8c20b4dfd88e6125a6fdc18b09c606526fcc63d0ccd37365e28ced06be34da607c283006e02746e6829e869314041a44bf996de303c1af8bf89bef279c55b835f14ed0d2604883489beb17b420b8d8f0a4d37ce06d8339075d0a9e01e82a69be304740664def824a03326f6c405080e0d126f5c291010e0d226bec5f11af937a614883489bcf119c02284871bcb015c368c6d10c1f1ac43074de380ba01cc01580f105220a3c2c483f3077d378605c81fa999b333466b831519bd377e097847302953776254806702ed376e26884cd08850a6e141829a9bb3112c14f4dd7823a033a150c451054119be358866e9bab04740694dd39ae2027230bc6b10c2d374627284e30bad373e2d7820c9b9b19c430cc6570c31372e6e5837106b62d326e5cb4706c22d6245dc47b1175372604b80f69b8f0e7420b4dc58bba15fc25683d90b42137c38087030db909d612f812d04e9370e25d84af09bd37062f082729b7f0a0c1818451053936f631e86128adb0a342048407057915862b0856d0bad36ee1b5809c8c7b1bec31e4be582ba05545f24db988ae114c6794db781220d320f1c26303c536d6019829d00a636ce2bd866884ef097c13b4db180660a726d7c06105d536b607280e105d536ae32c86398e1a18e26d4c4191b4f03d46d2c6b50c3b1c0c30e4da38176034a2c2c5870b0a110a6d0c4a109a90536097814c9b3f018417648bb825e22ea6cec4a505da0ba4011858d08852cde5928b4305fa2cda6cdc45b0ad2125a6ccc0db0765365e25d813f03090ca620483289b2b01841774d93825a09dc6c8c4191b1f198435dc6bd0d7509de09682769b1b033c0308d8b807602040154d818172086c0694d7f84d2164c6bec4c30bad32e62808091035d324e226813a8c1311ac02382b28bf718a42bdc6fd0c11020e65b857b0bf6020c301cbe902aa2c722bdc57b196a11746498cb71afe15ec65a862d0c0619bc22e8c93050600e4222829c985b02145c5c03b0c63041405445fb8af632d422e8c930072116c65c8cb7088a10bc214813b02f635f46c0457b996e2c742bd8be9008611a40b08031085e10a40bd8d7d185a2e2c0ba862702fe17ec31881409b13011402b457b996e020e217842902f635f40418c2c8aef15ec2e085769b0b17c42d84d838b320dc428c46d78dde1b5a5c5cb8b197211142178429196e055c09d817b1b0306ec6c28c2c98cf05ec6164b8b996e36046c1845f192600e465b8445085e10b4214817b185a05d40bb8187045e2fa46338157027606e45c5803b1b0f24cc0694d8582ee08bc6334d839afa32da6c0c62d0c0619bc22f8c9300720a0c222829d1aff0c0c653467d8cfa1bec3334d7d82f6017c6164d7b88aa00dc1b982a09af310fc21582a7861e0a9a6bbc4ff0b2a06c26bac12b0236105c311870d0d6535ce14484eb00f60d026b8c62b0c2b1b6430a4d6f8ab6191c38686f09adb16241e1431d85f2001218cc47303d201240a7431786320c5c18e8cfa8633344418c8cf69abb017c041c18702e902060418081024d0ca626983289aaf04cc0e88d56800b00140018d5c9ad713b40cf4d698172085c0664d6788120ca233cc6b10cf1359637d867c9ac70a2c15346738bf619ca6b0c6730df61b326adc28b1ab5357e33a867e8d9f02ec0934699893a126c61a45ff8bfe1a62000c0050002119c15845fd8bfa1b3a31fc5ff0c7d19d62fe86749abb126c1704d5b88be0a9a6acc6fb0c61030e2348486817f02fc061802a817b030405e802a926702dc05a802a918f162407283c2917701340a741198232045c2c0822d0b4214b6327870d0dfd149e12f82748393072404281ae841b14b421585268407080c1078201041a231a101c8bb1266080c46a48bb840a084445d4d57810a13dc0d74d558172034a6a9c0e101ca0bba6a8c3391029353e02481269a9700f46a54d4d807602a26a5c30b054d) (q (ReplayFast.packedGroup 6 0x5da6bbc5c91aee07e2722c085035538fe20b8e3b9b86167a08cc167023124962ef89249c670a4414783c09c5f145404b8bc49b071ae42dc8d828763036c1d84e218bfa1b0a707c4e90d81381e2fe86689c0b102419581270572381a701cdc3082d371e2548d669b8322ec1674db59682055c5764d9d88b614a26cbcddd06211ec635586b48a4f149c07c861f0cc103863d8829e81bf037c070802a9b2312c426f4d5d87620d4c2cd492d8d561a1a495c2d509820c7a27dc4fb0bad121e24385fd0c5124a633086bb0835249e2e7818c923b0fa42ef8418922b03642c0822c8d9f101c367490d8bc2149c2d086d90cb5028e051892a9213059c1164901825a364245cce0309bd21ee09d87b18c5e19c237ac58305aa0eca32cc595078d137605c81f885cb188438441138dea01c443d8e0f05ca21ec09587b102250b9643d8e0f10f604ac0898193121a38e432c86390cc2187c0c8890109ba1bd445c890905ca247403a84c1030a060c0aa817b16ad242637a8e2109b91bd608984dd122a1bd41278249121a04b471d812d1c72196c31b8909065a24740c884c70656240415a8167124e24a4182817c925336d46fa46f5922a044c43d812b07ce1bd43d8cd910326243237ac91510f60f9c089832d123a064c263832b121a0ad46e08df489bb24b426e890d025a1bd43d8891500e224a2495c09f00551ece08480ce8f6324a426e890d125a044c3d987b107ca0cb46fa891d072a102426382550656359c13482b91afa02d4034806d005524a626e825c924b371c20c463b88e6053226ec19302250e0607283c4830315fc1d94113822601c44958381022621ec0c0890d025213747078d9089bb21ec48689070cc2187c198891d09ba383c172c87b121a04a4129858b01f2035c06d892905ca0f1226ec3c907e624a449280db1c65060643d818112560e0412189091c1e04ac2f480d91c09060643d8e0f0702090c48488b91256044c43d8331123a365c09585e901b21ecc3d88d5d03021aec20b83951c5d060631d86530dc608b42dc818f09ba24040ab81809abb21ec48480d90f6205ec07c861b0c9e08b42be858312520fcc1728327078a0ae403780e91ab90e06089807107011bd66ce8d908db70aa416441178b021bd425d81670db618e43278117030504662c085a102321bfc31c8182870324ac49685dd10f60e041f4812b083212bc71f438190f624ac089892d0bba096c12e84af04d20fa40958331123a10247228395082e1adc35a86a50db216842db857d0afe24a417280ef064e049c1e382a9056a02ac19b8381124d39163d987b11c5d390e0778595078938be13c806f00d6361a6cbc1671c85241e0948e408227245449588b90bd20ccc089892d120e21ec127890d025a38ea483c12b07ce10646c886b5121a18747174113866617a425683e51c7e104c20c83950222044c095812d10f624341208d811212241c2c085a10dfe18e46cb8e43831e240271fc6b50d721b6436f8e3e9c8317ac2934e3f8b4216e426f4e3d82ce060a71dcd9107be249271cc5ed0a4d38de6d280f89c4304ac1f98929124a036c719892b032624342f685271bea388433083970c3e249c07b80bb1c6b024c0674e33825617a4198891d061a03e4193861d056a1ad44938397082d36462f68d910a4d38c636f84e09c5f090c4848e2d81b203e2707c3e31249382e03080729c0b03e46d284188dcb198c3724e039bb2106a08bc1170459378e06d857f1c15378620c8dd98d761b8a6e3c5a11b871b6435a4dc19b6a249a6ddc6c70d65180630086229b6b0e5c492411b82361b226d8c4c7065536a622a8e1e9b3b0f844924d93898e139a6c6c57f1b31360e36f84de9afb0a3c6c64d5d8242378a388c5311c1d1c3e1ce8e028e1b09ac6f0470b825636a2381c2831b691c061ce8e048dfb00bc6dd46fb8bca371a37ac5dd1b851bbe2278d828dd3097c6c946e1806637622c3c5871af91af612f8dc085430a0c15046b1850636c2357c28f1b3919960988d5c830709940c142b3850a0aca0f2c26303c90616132818485c30a1c17041e184c60782114c26104510606132818084e7097c139427184be09c214ec28305390a661418298855f0a1415742b1850a0ac2331c6650cc5195633286548c9b199432646358cca18d208dc6bd0235187e35e861e8d171af434546578d7a1aba006c657001918be32b862e8c23195c30846438cae190a300c6b10c011a6e358869a8dbf1b8436f46898dc21a22319c6e10c651a7e37a869e8d4b1bd435246d98e061c02355c7030d5518de38186368d8f1c3436346058e1a1812354c70d0d511a8638686a08d0b1c34342464f8e1a193a323c70d0c8d1b2e36c86e88d231bbc34846818dde1a02347c6fd0d1d1b0637d86c08bf31bec2fc46958df61a522dec7110b791b2638785bc8d8f1c2c2de44258d8e1092362c6c508491b0e36184248d831b0421246258d961092311c6c90849046e312811a8c0b188c08d400d8c0a0032300c601001917e62fc800c9c5700fc6b1422b84c208aa116c26104590b8e14382e285bf0a1c16f434185120d0270ac12d1c2935b62028d6c854f0a2c1534e298bda09da6d6c28f1b5936be1478dae9b6f14046db4d95851e36526bdc2831af535de0998d769b3f0a3c6cf4609850a18226bcc03d1af1231e1fb88c6831b) (ReplayFast.packedGroup 6 0xe9c73b8ac29cdf117c4d58acb019629641d182bf132e2a0c51e863182ba114c01881b71cdd189622f8965024a101c204839506f22a0c70d89ff1356033c069803f03ae18942b6801b0c6118960eb804314422a54565849b050e10cc2318529043a355c51e8453006205542778e950c49399e198897894432b2c184817b14412276202889d07a225f2184c4050812019c25482f080230c240084e4b8b5e0ffa722c31515490046202840905d60ba400884291ac538c620384051449374e11782528537055414d4dbd83aa16c2567c4f70a552afe0958a4f0831260e4c18a7513bd260e065808713062aea4b2ca9b12c92ad62f68277030701d426081829537174c2e284e693070d445584965930625942038409154a0cc4199895894eb0dcc1af8acd14e328e45584965880e10244b88965065a2a92533ca3f04e5293e6ec84e093072a9417984070812260c561830f159629bc22882cb1c3626ac4ff8a4580861c0a4c1c96f080e0f2c4bb840708120cc44b4496f880e10142048983066225ba520c5eb04ed28fe718865e810f101c2028086947313d46f64087810e0d1a512c2911b6d288e2ef85a4943f227450dc3cf112d282e1f0850d0df638042ab4a0980f213b40de809d1b7a0682503c08b1bd12796113817693c3011c0a049dd8376070c56b469b8d3619024ecc5cf09cd27562c483be93a310c40a649cb89520bba4e3c187029926fe064812693770fec0728402936f03941e349b188ce0114158469d88d23922048c0910d390e4e2a28392932f07447254993807602a44c3c02100e5014602880999ce2282a028c05101310e0e0ea83458ad6373a04cc26904ce264c04c89bb06de0dcc51c89bf148102664c989b701320dbc4f04099932626dc04c8987140e0dcc1b4835f00f206e44db845900720a0c4f485d5138e04ec3138e7b156a2afc4d880430bf2016c54d830d076a265c6d78439068a0e0c19549c7821627a4134826702aa39e44d8498793d227744ec8e7b13ca271c0aa8986938f0d9c4ea89e9139611ac16189c6813302644f049cb88b200e414184ed03760d7409d89d10c4e1b0424c849f132e272a04cc9e902ae116401c81b900f20dbc1b9813b0c5a185c50480f301312826134826704b228fc2d78a0782f62b124e1c1290a4d26de738826904ce26dc1b78373143628944dfc10b1cf1264e7388459007227a44df8a07136e06e44c9815701c1264e7388a070372287c5278a09148a289473884590072285c4e18a2302760c0c4c9862c949f27a413581df02a622fa522c26b04ce07542b48224947f05ec56749e182f627824dfc17b13c228fc22c8039037226fc03c8dd2945701fc2778340937f270c09d49a38cc61be24cbc30d1cfd190e0d086430c49264e3378d7a8123186404e405180a211642298a7080a3265c722809113d2264c0a9805113a2299c134826b09ee073c0d6405193d2264c0a98997007202440df813b0c5a185c3078051137e28ac1af89a2945728ac4f4803902a606fc7344a2b80ee3a7a4dfc09106e63a844d14993932e39144e18039012226fc4c98a2b06e6070c0704a2b945602444f48ab5148a26c24c9c9e9149e264c522c35f148926fe04889d1137e28ac533c9e506ba27a44c38a4580863a5a515c26904d613dc0e581ac938739c44f481551d4d265e7228091032e27a453389c3006a399c5158a45027605544cb4a4586c201ec6e94a2b832e399c01a89e9145629d40e58a4502a604ec316860f132e014602180509ccf06d40e18a2a9c8b09a413581cd1c8927a62ea85c713d2399a755c4671d53136c24246d180aa1b442424ea7931a05ec4d64d5f80b6127c18a82e09417282c0bd8a70863b0c5418e8d5f00013a9623384849d47357c1704ea180f60272740ce8102753a7e03d826904d602440d984f715693a766d9829e9d2f00cc74b829e9d37058c74cc0331d2f19c474ac61100ad3a4e103893e9d231b2c28b4e8f86e63872745c0451d153a3601a815d1cc93a2e0b08e649cdf011473240e181c204ea515c26904d629d47378a2a9d0b00c40dd8c9293d33a144f44e89893e0b82243c44d090e324a743c457037604ea6b8c079037235c2742c26b04da377a741c035037e35c2740c62d0cde0a7273fc3b51b2939f602d849f05c539ee085826904ce39e62d782589cef117c1534e6784da099c7334a01824603324f4ce7113d205ec5004e75806a0272048c26904d6024428081b29ce700f46b14e7184d209b47354e6f89ee06b2736c1071a99192e3258e5a9cd7017c0b84d71813a35c46494e69813a35c409d4e6789ce065227fc2610b021b1a27dc4ff09f516862c085a09c7702ec067491d879e15fc2ef812b1c762472732c0570bf604ea14dc0430066015c6d9829a9cc711f41654e6181de16541e14e3f8bbe38fa72fc0d90b0208aa72ec3cd05aa0cb46874e5b8a6a02cc0f24e5987d203e272bc875095e21c272ac3e911e5394e22c829e9b17017c0988d8a9c6f04ac06d83d1198738dc20b454b8a9632fc2a78d488a97152c2a88cc2872703141c9408f8a62155a045c08f0116049a728c3e507ce0f344504e4f84d2038c0934dc782ea132c6e34e4d89a60caa0c1cdab030538e60968e389c9713dc2944d8381b60f5c6e4492587e212b42ee812b066624746c189249c93010c0a14e47894e))) (q (ReplayFast.packedGroup 6 0x41c75683fd05e6381c4fb450193e6117c15389fd057e0d3c51e447f880e10244d58a3d08fe140453a836106be0d6c4ef887b1c36279615f89f090f7298473b8a808a03101c2028a39068e37b44ef801b08660dc41b9856d150235e4530447f88fe3acc0188161089a21ec734447f80f601e423f8a750a02154243dc9ab147a06d40e181bf0372277c756855109ee15ac13c887b140627cc0bd89eb00be08bc0bb81b10862006c2b6487b83ce089230bc161089a06fc74180091d1911fe203840500ee01ec1a68a7483a3127c3328a1081a318f436081a10932279204ec46908ce3acc04e846708d207442a881b908c611a423380d113e615b400d809d036a11f45c5848281a303441ca8407081211f470d82ce83a303441ca81251c6a11f4757809c81a3119c234847d147a11fc43d846708d2074406889de8aa3101c2048eb683a3119c2348a3d08fe032c55881d114b200cc20e8a3914ea0d7c14f86710c22058402c447f88ce11a404e8125080e1744204847d1d5a11fc4ef8ebb090606dc2a88e1b03f618566ab89ec83a302742338469057e074475681bf0aa302740da846708fa120c0db8c2d145d11fe0e0809c83a311f443d82bf013a06d4233846901a2277c2b5845f0a5213dc0dc8a2e81a3070c04ec46708d211f406881d1147a3acc43d846708d215444ef846303a228f423f8a59057e27cc068841d0842101c202802f1c3a189c316863d0c2e3ad404e8a751d720d1a04ec07b06c202722a8c46708d2107451c8a751d6601ec0178551013a18543158e1d82c204ea2a8c46708fe296423481d11c9628f223fc46708d2387c23f837306be15444ef447f9c3e119c234841d080e102423f8e1b1c3a27b47188e2314e911fe70f8037083a0344233846908fe277c14f86670c7a108423189f31d6a387451784f7039606bc75cc01b029d3ad60ee81e7145e01e40cf447f9c3e00dc20e842108fd387e233846903a228f4068847d10f7032c241447f9c3e0a7c23f887a93570e540498125019d154651c8a7483a311a42338eb3072a1074231847d0062058409d862d0c1e3ad416740d188ce11a40e88a3d01a229d42a8834f06a20d4c4d58a591cee277a2a8c46908ce3ab423e815f03a228f42a885d10b8a15e447840d188fa034404384829d6f28bc70d89ec81a304940e8809301a1074675d81d09c970afc75c4a75880e10244fc8e1b14f9074653a8eb708fa120c04281d1171529d623484671d5a3acc0b189df0a9a00c453a8e4a9d77024c6f74eb988ce28e453e835f06b6296473b89aa9d6f04942e881f908d2119c756841d08c6057c7598031027618b43078eb513e6015c020814e9d6b15b402080569d67101c204899b1c36262a53ac467083a04ec31686290cde17f424584db14ea296415f8a7a94eb10742028409053a0bcc17e8daf14e93abe2418085036a2e2a756c4070812292470d89ee9d4f05847424e7f9ab2181a4f1c15702c2262a070c03901c1273602f81748c470414565449d8c2219ea241c9e31d5e39fc19f844d139e127455889e71d4e0a1c36286d70d8617f417c84db090612d43118599138a25f44ed49b9880a102403082f0893b126c24e89cd061226e273fce7f067e174c2e2840508123ab44e28e7713b63ac44e683a709ce273c26d8973062a102c4e482bf13ad3ac62028409061636ba756cead1d5f2734184817b13713ab62268ab100720bf414e86690bfa273c26d848502c22622311c6c50c461b5c33784b50a1a0a62753c407080a13ac27689d3144a26f2703c1630d62381c7544ea1820a097274fca99074e2aca73fca3913a5392e203840908d2119c7254e7980fe0682737c3150c490506234804302b60502733c407081201140218e4b9512386c5014e45814a0ffa6ecc109080a392a566c5330d8d2b2e13c81d304b92b0e09685ed04e6363c70a4abb857e033a558c407081211a423389b51c362722552c97b07a2226a54ac40b153d2a0e18a896a94eb101c204846908ce27d470d8a7894df386c1654a59880e10242348467075727c470d8a608753021c534411b87560ea408d4a3d880e10244fd8e1b14fd28860b08d8893bf101c2048a051c362a2a4d5c407081211a423389fd1c362a024c1cdd909bd25b61d38a2a92cb13dc04281d103611a5e1868dae8c4b011c23582b080070bf424d86970bfe1a0433682e300060a8219fcacb0c4a29bc2288407080a2a944c1896d14b20cfc55882911b6e28e40438347147a2b344ef8077037a303a19fc965067e28844d54a718cce0a62510cacb0c4a29bc2288a21152a0bf424d8287080e102401986b10cce359417083151506386c4ff80430bf12966565862514de11445108a9505fa001c38189aa93072b2c3128a6f08a2288454a82fd093625944c18a7514b2277c0438ab1067226ac01986b102ba199c3388d650c220b8c00380568c4b18944bec405061e042c1fe496d881210144b585d30b8a2a942738e668c4b25b45588625159a2b2c5108a950b9a17142028ac30b620d641d3859912f925b604389df14422a542038405068e37b400d8433085615b45418e450c4a2b3456585cd0b8a10241538ac30b620dc42cc896c8c4b29c43128abb135639bc4ef802f057e2a0c0228e790d0639ee30880529cf3189455d8aa514422a5415f8a83062a2b2c17c849b05be) (q (ReplayFast.packedGroup 6 0xe414e4255826604c412a825d01c7038c11e49ed88961ac24f5c03d0616382a27bc0810151072e27b81cb0a51271e23989c693cb0e7450541e38a66078a250c4a105e10c8603a84c10641277e4ef81bb03722e9a4efcb7d038631f24b9c3d1082d18fe1cd863e910722241988882838b06640e249718996110a293c12b0bda149a374c5ed0dd125be25785dd09bd259602f817692b7170c2e585b091ef17bc2b9436b9266033218ec35506d60da418e8a7691d7036c33d487b825603da33dc12b01f118fe2f2808e85b70be418a895a858f0b1c51c82db03a239dc75885d30b8a101c204847d09ce18fc5518aaf15262b1c26d831506f225c231fc5d30b8a11f4273863f1d3e2a542038379069e0e9c4bb84db151918fe54a8407080a0de41a7897485b70b1c73b8eb114720b6c0e88405081211f45488ab9155a0e9c54d8abd1542136c18a89728c2f36bc5484615873623aa19ec49b09690c7651c8a68858f0b6c0e882a908fa0b1a16dc33d05b629cc19e82db14ca0cf416d863f03a211f430a84830196291c30b831d14c60c24325c17b1419185e2268eab0da618bc649817b036e283443d8a2c8c2b0cf416d844d03a218fc75586d30c5e0b7401a86791926291c0dc856b0c9628b216dc63f05ba074447b80450c2a0b6c017867b088e185c6f28eaa8c2f00bc30b8a4d0ad6192c6b88a328cf7185422f8a3915520b6c0e8840508120a9c7588ac715323a7c541461583a223dc022863f0c2a2aa40188eb115320c544d88e950cf5185623e8483019623dc31f82dd0c2a117c0bd8a190cca076421c8937874614a230ac44703a20b7475586cd0da619cc31789b1062a111c7588a4b006238740bd81b7142a185451848f788be28e40e88405081211f44d282a71d622a6c4d789a9133a268426d8315074e25ca472c8e5066223ba31fc33d0c7e05844cc463f82be23dc51c82dd1d6239dc31f856b03aa192c0e88405081205844d289a9133a26844c883a7062a06e448d48f788fa120c065863e90f708bc4b246e1845e07e233cc1bf027519d62f28e368c97072c1a2463f82c2265219ec33d03a11856117805f0a03061c0b8433d85260aa473142dd83a20a1404e81250ba211f428089fb05ba120c043844d13f20cf430a863f019627bc0fd815f1aae27b4277864b13e200e409d8a030c4e1b84360464b88fa0b7428089fb0906021c4fc86150c7e032c4f7815f0ba617142028eb11cee27d44fb84e713fa280c1d384db11ed18fe502835d06b218fc4f8461588fa0b7428089fb0906032c4f7815f0ba617144fb84e71406136c477433d867a28140e080cb13dd0cf609285d1019627bc0fd81b70c290b760e882db05ba27c42258039053e19c4308898b13c6362216ec64b13f219e416d81d1131627dc0178eb113ea0b742238a0285bb0114142809d080e1014204831512d225ac4d8833d0cf619d400682dd0d85192e16d80930a02074409284070ba210142048291066e36dc0fe89f71bda0d1c6f78439004207fc17889f5062a25a449b85350166192c1be4679880e101403d807913f228944f645018a020744154847d072a0b1a280c5010c7f25f44fe4501881627da1a2c1e7067709e411242db83a20cec16d8501036a06fc31f8a3906d20dbc1af8aad155e0d14528463f947200d42268a6913320d6c0b08de714da15246e7450185b600d4226833b03a2140474589988a0328e401a844d06be3a2c4d242db806a0cec0e8809d080e1014204850114ee070c1b08a69068e37b403b802109d210e41788a6305b62662280c44d0676024c0e88285013a101c202840906e637dc50282911b6e0d1c6f68a4300ee008400d843309d210e40dc82f1153a14040cf81dd029d0b6e2268285008a387431386730bf21b0416d89b08a0318fc212849b15a10cee19d842b1bda117c4be867886770744153850106760d6c4d28a9f089a0584018804500ae18443698eab15650cee4d48aa3089a058419d86110da63aac56346798cf22b241b08aae8cf30dc41ad8ab68a030a2c2038405081236dc51c83471bda008421c82f10cf20dc44d98a43153a2aac2268161006206e418a8501027519e656489a915462a4c51d8161062a3a14280c9b10cf218b223fc36506b62ab219dc9a9005e3622144c1251575074623e847f090607440438a7483a311f423f8eb30062113404e82890676277c275850113e6074436086271c3a3a9c757855083a312644dc81d114f1140620384091c360cec4ef84eb0512113404e8a030dc21b0436685008dc3126424d89b913e90cee144847f067611f420384090dc20eac22f8eb1054e2a6c43d8e1b057e27f44fb840b147921ee2028a8910f629e453d83a709b625e2370c47f06763acc0b0844d013a101c20486e10cd217f42808e1b15123aa453d45019d660584226809d14063aa44fb43ab880e10241d5433b88fa120c2268eb3013a101c2028409010e29d42808e1b067629841a88357147a2a0454480cb020e3ab41fe82f31c0e29ea19dc47d0906021c53a8409080e11342808e1b13ca0a247598161013a0a4c758887b151229e454d83a714f6126c4b78ea9067638824f2c9df06b20d74540897d14c1140623e8483010e29d44f9850113be0d4c1ae89e51479140623e8483010e29d4759809d080a14044f8835106ae28f44fe8a030196) (ReplayFast.packedGroup 6 0x2c466ed819495d711dc0a64adf8746000c4b882511d92093416584751d9e134c0ca4adb88da0e8c24b4ad9803a3b3a1c5c15715d5000e29184290baa172c2e985c3049a09442d8819509a629e400182a308ba00f47648c93024e2b6416783fd1be60e2c1e34ad98baa174c01e82a31926049c123852308563b4c78380c91dcd2b5e4ee8ece8283056c0a04a7b94f60dcc1af8cb294f7326c1b08c908007170c2e585230b6209340ca84d3048e094400182c913ba37cc71d81d31b4527762ea85d30032006c0258ec9024e0fcc07840039dd23bec217842d0586000c01d81d31da6031c035804f1d7d000e126819509a63bec0014601808e016c300400997de05ec5e740038856148c1238ee9073e10a42e185cb0b6225941288445036a000c179806b00de0fcc72c89dd038e00245738b1115ca05ec56a40098586111477c803117f200245b28b63145701143814003885229e44b2842b088a06d42e5898707fa3c1c6f483a514f60f1c649802d14562b9c5888ad915be2b9456d800315ad2c465978c0f00f201ec5884b2f965a2c9e0bd8afa95cf2c9c56c8adf06ba2b9a593cb2706e60d7c5a64b27965e0d845934a2b888a3be45fc800916d22d9c5b08b6d16c6000e0018a2a80133be40048bf702f62f4277cc1551df13c3627685189e170c0c76a4009853e19c430880530012303a4c3c013130d19f633e82e09def055477b4f0983ae033a783ced31ad13c1605c80cc9e0705846d04e098a46147c7044f018eb21d9c1ce8eff8eb21d3c709871297cf2f9c6dac15d1dfd2f9e5f381551635132e2658d95064d30166028db49dff054c5764efd83a6033a77dc18b049a0652769c0cb018e02947694bdd82c205545ee4c0582c205546024ef98086368277bc0431ccb114c6d0c0311cc90c8e1918da09c3b1ac40198e1c9deb3bd46748cf306a6339277acef506a20d9c69e4ef59a860d746994ef3808a010c5fe4ef188a604ea02cc03100b13bbe0bd8bdc9ddb05ec57c4eeb82f6309a5fdc04500862fea374c2090dd13ba629184609dcf29ec0ed4dbd8b96170c6de4a3f8bd628fc4834ee5873e368a771c3d112bd268e06c89c2917317a445c42738bce268c139434781160d1a5dbc015004601ca45cc333096222e24eec5d50ba627725cdcbb706ba2e6a770c08b0a05380622c8e009b1f17ac26f45ed825a106e2f6841b1b1e38e2306c6cb0c193b4e0668ed3014e01ca76fc53106f50b36146828b05993216146828b059129ee64281b28cab17941cd8a7b0c7d19361308533040a06642de864d0caa08ae0f1811504553b76286839d07c238fa4d1c9a30ab1050e02381429db718643694ed9825a106a2cdc6d90b353b5e05280cc9cf30ffc1884a898a6608245444e5b89da39e233dc0d90cf5378e2ea85d30b9e07f40938c851bc5380e1f48e02990b17542e980891cb52f065e081b9190937ce23a82bc9513179c6f947c78bce09cc32e86f31512156c29887c69dab11445414ed38baa174c768c05d024d128e25181749d9f0b2c168839f05793b3603181269d7f24cc75f802a9d9703fc0394ec9801e00640394ec78fe60cb43fb4ab3956625ca6bac3d101b635d2762c2911cc2215a6d2c3e91b4a282a761c32f05aa3442345c68b0cc13b0615e82c89d7f028406644d5886610e426a41f783f207dc060814c8353172c2e781a91d7e07f207bc3ef01ed372606c8dc89d7f047411e4ebd80aa183c3204ebb825e04cc0fb4eb9894627324b8c46d092d133e26789709d6f176c2868556973f2eec1a88b9e9d6b005c01280729d5f03bc12c4ead820601ca2dac2091511157605c821d01a5086610c857486870d0c1fe45598aba16d42ac4eab8bbe0f94209492d8a26143c479467b8cf61052172c6f5125a24aa07bc59f05ca03da754c5150225380e70185a087ef0ce4692438187ee0e022d2c4b307e203ec17285a4818b03140fe4a239c06288a753c0b306f936966d284168cf7369433d4e9f847e3a560d981da9d1b177c1f084169d170fa45614e85825638b2741c3c5077e03a46f44e7f8bd2104a6f2c0451bca3a92734c239024d396e04681269cb310bc216836a9c9703bc073834a9c6b00e409d4e2f806200e457d49e188d627826b7cd6f1cb52c5e0468de28d7b04a435e49dd81160d2a46fc32d11bd254e4ee8ae703722c5a07ec22f03b503ee07d810d01f9222611782588ceb222433a89529c4b01240a74e23861e01ca710c0ef0479387e026814c9c3b36cc02c4e07895e12c44714e0180862a0a6f9c2731346156a6f6c929129d379e561894e93cb14cc4f24de3846206c26ddc5db0a1e155a6dbc8bb059135c617e86b0925304b44944c9380ba04040394c7d8cba192472d41e58de21be4323866303ca043c1394c2d846605da494c5ed125238a25bec54d1a852ace2c18dba9563022c1a64a898a66156a541c03300aa36cc3584a7b9c02106a53cc30d1b3d264e0838992828300cc02181411cfe015247dc8df096623ea53ac0970e15281e51c8a0694b3111c75449e58bb6279250cc0351ae128360df8e8c941704ac72c4a0387de38ba388c39b0e2125ce095897291d70f4447549ff889a387233cc0350cf127ee2258e24925701d449546f581ba1bd24fcc3d71bc527de1eb8df293df11644f7469d82b61a72463c405118d0b7616e89fe93df)))) (q (q (ReplayFast.packedGroup 6 0xf42038409020a0764054801b0582016415e833f0c22118c3698a588453034456389a91d622a4c01e845314722abc18a80450452276c08281d90152245c042813500b228ec318860714ae19cc06582af06f22ae2114c9a9008a28e4557845f141a295c0ea89ab157215ac48b81cb037228ea068c0d103c708ac50e41a185ea19f44f740d195920d040e181e306122a4c143822908ae017c15084d91476143c31e80d103420d94113850113f9143e22b81c3006a189c09d861303c626a437e816115720b1419f44d980be070c01a830915260a1c1148457045e05dc0b88499030e27f41b286c10c4e04ec0aa89a886cb0274235833f05822a02150cac90682070c01a81e306122a4c5368373158e0bf415086710c3239d21a0cac906820cfc4ed83090452115c2e685c5158e16c402f803b020a2b2c03989a914ae0c4401881c102ba021c1628ef1155e2ae431583530a9e3a421a0c30915260a1c1148457013a2b1c24d86c10d9a26a45f78aa2845705ec56341e380f601e40f1422989da13ac0f1ca3b1c622aba0f0c33314a507162ef8a22833313ac1a040ad815a2e0c1ae8b80815b0dcc1af8c82813708140cc85810bb6143c11586ff0b3a026c328817b0451026e28785810bb60664102822b0dfe16742cf85330de215542238645038a36ec01a864903c2078c0ab8469015a193426c836507d2026c76d84848457191c327822a87630f5c1d846a38d561a8a076c12b198503a607680e8993710bc220852481d303a40154c7185ce31c247bc8f7088531c61f983108cb316241e3459181de19622c6c58d0b22110a609c4c71acd14fe237853f088519de3488676981f042c4f5467f8d1e19fa5f7c16114b1067627681bb03392fb60308d6696f7015430886928cf3057c33c419f89de067a171c49b05c52afe0218e9a94ab12e41f18331157d294e2f484189397019c4e547b59a9e0542296c1c303762dea11ac2351c8d13f627e884710be144c3da44fd89fa211428787a889fb143475444f989fa13e42eb414f88e6053a116c52d045913ce348866a89e313cc27885d6923707542b48dce9233162c11e4917880e1014204891912360ce448b45bb94aa294c09345398a7214dc221421d843a1c32270c5bb09c123de01182ee8b0f36c414684c71ace10242f882b5056e139c24a82c100e201a403688f70b0e2fb421c843d0a8e02f47024bed9aa6365409388c709f202e42a345878be2161c2eb85891b2923de08280508a3b147447b4beb88f2175a496c92d022623c428a88fc979f04bc0c64927924e07f25e4c28f05160c425c4c84119e12e162868dcc96d312941744b678b7e139a590c48d092216120c1c1831c712c46163833e957f17a455f4af380f601e4638488787c60f2c443489f87c60f2c44f434387c60d0a388c3cb0e2127fe01889fe870316241c0494788f6387a497c4d3098e065245ec8bd126a24bc4a34935840e084c49a492f841624ba36ac4b50d1e1b5256fcbeb02ae32ea56dc17b188d25361868e0a910b22141e8894c95b30ccc4c14ad788b200e474048419a760d7c5e4476990820ccc3b448bf841222fa466c0db01b223324c1c5e9130639fa1c2c38502c20554609447788ee052a4eec5e91bc2137a4b0c17b1861255e22680451b4122f647088cf041222f20a0cb2317de32640a08cbe91cf239c0ae815315e9239e591815517dd237e60381551685210646f88e68ed30cc446c46e58dca30640aa8b5a8dcb05840ab8af48a4314847204523825a04ac43245218dca363a264c05b1d110e16578815716a90d0e1e5886e859b25841988956854f05545fc4003800617542e585d30b9e37440c982a7051600f416683430a46148473b8e091ac636f4038838b1e010d0e01e84c70baa172c2e985c304a216c4123830f19263b244c3812706863b9405c8df3059e3b4c6bc8e94868709442e185cb0b620c3c76484c7017603246f982ce859b00f414584c90b96170c0978aeb1c1200641288e230b610a9e2e585cf0baa174c6e884c7098a0b2c14682a715b23822153c5cb0b9e17542e98dd10596131426385c304a216c41238ad684332e145c8835d1711073e03d835f181d000e10c828b0006094412682a70a3e14840e781d512e22b6c1c58f0116210a9e10c80030b96170c15385b08433000c1c282cd049a09441238003070a08642e181b50b96173c2d882d108fa11b424b8575038e074c64282c9068601ac03783f3032a170c2e585b1096e134c4ee8769004e11041a588411dea28fe5738ef717f1210639688250ff221041988a3e8ed317542e585d30b9e00ac7708dda86872edc7648eb5059206542e585cf09a6376c6f983430a050b36290897105a108666db82190a3e14840e781d512e20b3456d421988ee170c2e782d10432125a1c2c0030b96170c1ca876900e20e1414582c5061e16c46de824d039e147c56d838b1dfe2c421c5cadf0716057c0a98af287170e2c5904adf82ba2b7a56dc5cf025e11dc6ed81f702950e160018adb0ed201c41c2824d032a0b2c23a824709a62b5a1c2c0030b96170c2d88dbd049a076428f852112e20b2c0ca8df107092b7e0b0815517d91da60018e7315bd1d463b4874904121d421c2c28d0baa174c2698ddb024e00741c28df296cb2cdc17a830316752d8e226845308b233ba5b0c2f51801) (q (ReplayFast.packedGroup 6 0x1fec089809701ea186c30e86a90d6a37fc20a85b3076236643dec3150f791fee42283cb0dba09346fa80b28fef1cec09586dd0052005c04980a9049a02cc6d38e148fe701c41ff47b1814a1ec23ecc28b052233641b98d248f872ed41ae8b968f7b0a2c1468ba706ba2e4a3d8c28d051e0a445d58baf062a2e8a256c43f085a149440f8859108a0a2c148885f07d612b469a8ceb06ba351a3cac1910f291e862f2897281ef0a34148853101ed1e765b881bb16f11e261078e288eff0a3c14885810afe1e742c887ae8c930a3414885310a6619223bdc2f31d691dd614682910f860e4c414475f8b221fba31fc5e50dba0a3414885570c7e03de29980f68eaf0a34148877507261e22392c28d05221d7c1c987488dc721241c987cc8b37166c35a46dd872a3212356c61d0cb638e2355c119104d1a8616a8d8c8d13086c137832f1c3207d2343c7e70b22212232cc1210bad19263cd83930f5510660ec84188c8f07fc0fa460588b238d22a7c32f0f0d137e2ef8da4883300a400b854e87e711446b84391897612e43bf8647101d0e3e25d84b9106a191c3ca43418b9216fc2ba414388d6050a07bc7d50726213a059c029003e009400b811901660d04038872502560e441c786b301ee202c00f80170052009408c80b306820b944008c8507461fec40383cb0df50e3e35486a101ee202c00f80170052009408c80b306820b94400832f0ef61fdc03a8265051610d47678c8508fa0e541d187fb100e1a242f283390e220f2c76f87d90e1e09243928d7505160a4408a80b1075e0c54691844f063f2cf43818cd885cb0fcc37e4119851a0a3c19340b385e603dc405832f0ef6099414782910fee3b1c03a81191002164446386fd022e1f6439283c90ff6035c09582e5082a1acc35a86050c3a0c7c3d0867d0ffa02cc3de8d69012603d2172c0f71016045c08e87fb051a0a441ca8397071d04661798ec70fee03dc405832f0ef60f3416a892b05ca1a1c34287d90d561acc08c82490e4904666cc85b30831045e14782910cb103de08b80f70e4a01c425987f2822f045c07b80710e49045e3f98117100a03dc39281190c8a2004147862b1cba1fda08cc59702320e941fd411990020cbc3bd80f70e4a0a3c14889b70b960a3419287f7098216443ec832f0fe60f942ef81190ef5045e197877b051a0a3c14886ad064e1fdc26f87f31d8620042c881170fb1137e3ab83c90d5a0cbc3bd84bb0bbe03dc392864907ea20043fd84df13ba260c37186dd021a195c36c8d5c8eaf03dc392864510020f3c69586ad851a0a3c19887568c930a3c14885810c9103de3d880f7100e176c344832f0ef60994147829102560fa435684170d661aec36484ff0c911ec6197877b051a0a3c25b84c1064a1fda356c39b072319f43fe40f787d204ac2ef832f003e0a2c21a828f05221fec1c885910fb203642c080f70f421ab43fe8397082e38fc35986b50c9e187472f887b032e024c1b083731c2e088464881510f7a077c5f943918ff60a4440087b107221ff23d8c3e90256177c1cb89f90f62105a315c28d051e18aa3abc3270fed1bc637887570e790cbe0c787fb065e1c9432387f705160a340c888051cc62952197c191031e25fc40588050c8e1fdc1478291065e164440080710fe612bc1478ec2865f202c40285dd09721f6403887f3065e25bc6e286dd10021b6432283c9125925fe0c7828f0702200432387f70322201403887f309623b0a496c4af0b41245e0dc8c889207293c20948f58bca17a442c4899851e20e442b8e5d10451d5e1e888568dfb0a3c14889d48de30fa41e787348dd70fa41f0872e8d5b0a441c84689851a0a4429985310f7a0e4c3fe40f7812e145407b438f871e1ff233ec28d052202ec1cf838e8ca30fd4322464d895a137a323c4d30c8d19263ec857f0b222002323c28d051e0c92322c0e51c6518c61f583d310ad18ae263832487771f141c9883a8697175c1dd834a89e713cc19a43e781b20f9c076462787c603b230cc3cd07ce0f7c44b461380ca0bc22f0c8db11c622bc501886683df07bc734459d9132253c745897e8af3173c2e185788ad72df46a04555873a0e5c47a436986d22efc1b38bca86d30da41b98d428a9f0424054453b8dd61462070c45901c10e862638df2872302ec29d83a10721106609583d10831020e0418497196914f61058902895302e471240c58a8a03121dbc2b506550bbe25283b705dd05d603384a902e90d2e27c834a8a5b06d4496421d8a7a0872287c30f1c550ece27d81b2863f0fb46e4411185aa160c06e86f507661ab40888689063d0e361c682bc8a031fdc3ab8213106913860c389d10cc913662f1865d0cbe1bcc36f84e10ab50f762f080db07ba270a231c3cd05aa0ece20c87b107650d96766817086ab084c714421994f608621a0c7f30fe200aa184c48102c9067e03f819e855f14b463b81b917410a862188429092d0a2621a842d092d08ae21b842f092d08a60988bce83c7078c5df8ce906be34ca0f1cb9f06d20d5467240d1954603444d481e3158e0a841158a93045229b417e840708120c44144813502aa05744fe8a571c3607545408315121d0a8602080431622271c4fe4289845229b41158a93158e11644d48e991ae108ae18481e284532a8c068840708122b1c4d482291502386c4fe81550512) (ReplayFast.packedGroup 6 0x43c33086c909821e1c12b832e830303d407985db0b02098436e828d05220e4c19281e1107e20ec06e8119104e043c36484c10f0e37d4197410f8d761a9c32b841708260604087831506fd0c9607980f50a1a0a34148839303ba176c2c080fb1092037476e859f025a1bfc197864f12121d5a07dc0f301ea1c44298850d0bb6160476e859f025a1bfc19784ff02321e34260882c81e7023c08880f5051a0a44423873d06aa0e4c42780f310461c44328885681e70444146829106aa0e4c42780f5108e03cc388885681e70444423808f0e7a0eec07d80f501ee098436e83251072179419684130d661afc363866309821e64079832e87770f24322863086ab044407a884706aa0eec42b435581ea179408887d5011e1cf407d80f7108e098436e82810c8a0c941e483f51072208c19684130d6e1acc35f86f30d8e198c26084b9097a12fc3cc832f041216d431f85110a121b0c2fe835509090c96088808f0e7a0a3c14889b70b960a3419245579792208a1ddc7110cfa213a12bc2091c5103ee14782910afa160c4db8856811f023c08880f5108e0f8c09586dd0bca105c35a861d1c5903ce71482130ed9023e07986eb02560464047882703c203d42ed80fb0f0e0cbc07a85db134503ee2c080d904c213042de862101f1023e21f842d022214942c080f50bb614342cf86ff0c9e397c38286f301e6089c07d85b304ae09bc197808f05160a4410c81971c3207d45fc83bb03be08443a4408f84de0cbc36e828b052207fc2ab808f15ce386429982a70e4916ce2ed85810a1a167c38486630b6607fc10f86bd016516ce28685db0b02167c37f864f1cbe065c0ed40fb8b0203d42ed850d0b3e1c1c30f809301f512ee193883887e312ec1f883ed108d12ee41183ef10251056079877a8223044414888c705ca3ad21ddc7710f3604fc3a2438f85160a3c1488cd319c20b5419c882883c303d414682910775044607a811103c220fc2f286dd05160a3c1c7881700e20c4439a83c901b203b21c7c3df051a36c40c9882d01660cb448041e1822207841c7819301650e3e1fc86dd1c2a1acc35484150dea18ac1c7441587f203d436e828d0522204c388881507260e443e043f987960f34409438f81ea1b7441387110829078608880f50dba07842d9872f0f420f4435a861d1d090786145828f03c20fe4188427582f634fa0f0c0f50e22078433e873083c31b740f08e13065d07861e5812b0dba03d43d086b50c3a3724388862b03c209d4126877084eb03d42f282610dba09d43ba84c11566093432442758dba179413085331566130412687a6822303d4146828f052223d408882751086214c38883cb10960e4c3e7838f09760cbc3c884c1064e20c225dc6dd07210e3e14682910e22212c1c987cf0a66098436e8ab300e21ce213ac11111ea0e3c41f8275095b04644164275895a18e419884b909761b7476c86bf0cc609d225dc32f0f1a01d471e44ad8dba1acc6ff80710e69118e19c8ea6871f03d436e8119071e12e425d88270f061c441e5832f082b1dd41c8c20915850e3e47a80f5051a0a441c78331072210541ddc5310a660eea20ac58304c21b743638ab30d661cbc76c824f01650e4647a838f0662160c13080f50dba1c441e584130d661b1c299839109021c921c8c6dd12050e3e08c826101ea1b7441387110eea14cc55980710e55078670980b2822304640f08391071e044425c84c10f21044647a86dd022220fc42983df065a39fc35c86df1b210f9e14682910a6214cc371439191ea098407a86dd051a0a44409881b0722205c38883cb0662160c40a83e71cfd0e3e47a826101ea0a34148832f071e204c40d8391102e1c4409683cb0b06205437d83e787261acc56687c0871f0cbc08c81e111ea1b741c7811110a604b445c4111879a0cb4088438f8b7212e4429812d065a037423141e191ea098407a86dd104e20c4416880f0e220ccc1e585830eea104c29986bb0d9212ec3c186e9065d03d607a838f0fd903d61f380f5051e0a442c881e107f612b20f0c24903c10e3e36e80f5103e0f9c42c8333108a0f7c73f86b30d520784147838f10be0e0442a86f508290e3e36e80f5103e0f9c42c8333108a0f7c73f86b90dbe0e3c47a864c87cf078442280f5103e0f7c36e828d051e0a446d88835065a0f9c42a8591118e1fb442f85df1d561ad436c85a103c20a441f38855118e217c07a84b3103d0f9e07a881f051a36c441a832d108a0f7c36e819301663854359868512561e520f0c0f5103e0a3414783e707fa21540f08db11cba20d20f0c73b07ce215406d861b0256211407a881f07be216447a833303c21c2c35f80970cc6044c126890701650f9e39d80f5103e1b7414782910b221fb433d88f507cd19ee3f6873b0256211407a881f07be1b741468db1106a0cb433d461b8e7604ac42280f5103e0f7c36e828d051e0a4442f84030bbe3a3425686b31b621aa441a86a110aa16441f387ec87630a3c14883c713760efa07ac3b110aa03d447a86dd1c6e01c439d45b387f22f2220ac11910690ec61d886510e750ec6172885f05220a3c2c887ed01ea23d436e83b081eb1b74147829101ea164417287ed10be177c5e483f50e760ec609580d91b4903d65e48855087e10b43f983f901ea1fec29440f58e76036c0958845079618ac41a86dd0fee))) (q (ReplayFast.packedGroup 6 0x12fc25e843f085a1494146831b011e33f407a809b050203ee28585070d8229c2047c28b051a331201bc25f04ca153a00fc09b004a03d436e828f0522007c40987e3108e16442ed883f00e238dc397401f811e00dc00f802501ea0a2c146828f05220ffc2c887210cfa0b2c3f3847d0a621c02047c01f01ea1434148828f004a1fbc2c883ff006f023c07d843f085a149407a828d051e00dc18a810d0a1a12ea086c01f087e10b429281790522043469b4179804a0a3c14886f10dd61d7a086c08f01f610fc2168525006e0c54012828f052204643f08591021900de1468291006e0db41ae8cfe806f0a341488d0106ae341a00fc09b003e155c01b864501f610fc2168525051a0a3c14883e11a0e34dc18a8327021b095c19c882c806f009401b80f4803f009407a801f006f143427e82450fdd007e04780fb087e10b4292809b021a05e401b809305222d3414682911a020c5400f828b1a7a36fc33386731aca26c431284c910822fe44e38c5682f310fc2168525052204340838bbc821b043404780fb087e10b4292835f045a0a3418a8107174d043604d8025051e0a44086408f81360094147829102f2023c086817901f610fc216852501ea0a2c146829104c2143427e8289198e0c5414ac11910710a26286828d051e0d8419380a50f7a20e2130c43f085a1494145829119ce0a3c1468ccd045b12b419c811904ad023e0bc80fb087e10b4292809b05160a443228261011e33b467383a71792205a0bcc0fb087e10b429280f505160a341478179045a0984144850d0e7a3b141eb8cc9062a12ea144c28b052233b467383a70e6a0fbc7624261887e10b4292802501ea0a2c3f787e90a1a0f54676422d887e10b4292802501ea0a2c146828f0522164419387ef0fc214346664179887e10b4292802505160a34147829102f233341ff859102321f820bcc02501ea0a3c148850d0fde16441ff40fb887e10b4292802501ea0a2c147829101f6334466b850d06b213f41b087ef02f22e542c88e44821b0fd42c887dc81f710fc2168525051e043407d82911a2e0d5c0bc835f020e2eb2087c4590e05043607d828f052213f41ae8373014a2eaa07dc43f085a149407d810f06da0432087c0fb087e10b4292828f0522345c1ab810d87fe05e207dc02501ea0a2c146828f052216443f787210a1a0fbc095867d05961f9c23e85310e1d026e04d822d021e10fc216852501f6043431582f3004a03d4145828f052209842c883fb113205e428682f519d908b607d810d0c560bcc012828f052208b4130859104920ff2130c32d0fc108b637e810d045a03ec315809b065a20b413082f50cfa0e3a130c6fd01f60434315832d105a08b404d828f0522345419c82578cfa20a2116c3df013505e6145828f0522334c68a835d1a3505462f28412821b043404d828b051e0a446678d0d022e0d7c1ab8d1317521064687411785160a3c1488ccf06ba3432088c28f1a25043604d83df02220434148828f0b22009446387210256045c06b80f50bca1b7420986b50c3a0a44147859101f21c82086c0f5004a0a4414781110b22179436e809b05e610fc216828b0a4a0ec43f7857d0a1a043466f411181f618ac179802502221f84416815101ea179404d86dd087e10b414581790a4a20e4286857f021a33b20bcc0250fc2026c07a843f005210b414580170522091c29487a70a2609240548dcc82a30ff412483fa82230b5408880250fd2026c17980f5087e10b40a882490a4a0fec42b850d1a59054607a83e701360bcc145828d07fa1cd41658cdb08fa0d74380411185aa0a3414880f507ce179436e84130d6e1bcc07d82f30516348416583fd08fa064c2ad80b301ea07fc10782130ea21d1405c8ed681f70a3414580fa821f0bcc1f883eb07761cf207dc2890595026e04d8847004a1f8c124877a81e7036c1ed89c28137105404d810b0e5d026e21f842d0b2e1494148828f004a1f8c2c8883f07b21cbc07d808f848a13f2012c025011e1cbc04d80f501e6176c21f842d0222149436e83e502a213f4259810f0b42370c70a4151851605442598cf282a3160436e810d09660a3c68f410d87ca0bd417e859b1d5503ee145828f04ad009604d80f3087e10b40888525044e03d4014801f004a10ec140828b086a0a3414782910a1a0fac08681b301f60cbc0bc8151045a026c17981110216100a116cd1b1a6e33b46838c8918be305c277807f052a0a5c235849f0c01043611682610c8a0432130c22d013603cc07a82f3022200a420183b104c203ec059422d813603cc1f580f50a1a10fc21681110a4a0a2c147822d04af346c67682fd1a8d08b604d82f302220fea0c0c2130ec5026e04d810d811e03d4079872f0a1a1bac2ed858103023b742cf810d0459060604780f501e61cbc07d832f02ce1c5a06ec0ad18ed026e06e864501e603d436e8257107e0f3c0c087c501360e4408787a884af03d4079843f085a0444292828b052214341f081051b9903761478291022203741fd89b701ea03cc40980fb016600a412b82618172092c10d8d7684af037407a80f3102603ec05987c10136092c3d140dd87920fd406e40fb8b0204b476e40dd8cfa03cc07a818101ba160407d87c901363b743d5812d021f092c05940dd81ea03cc2ed858104c21b740f0883f10761f1408c80dd104e) (q (ReplayFast.packedGroup 6 0x4bc0c787f1030204b40ff809b08fa30120f0c097022e078440683311031078604b811706660cb441741b1825e237a0c0c12f17cd036e04b818f01b602c40c0807104b1060606d80970452000c058818f00e2094a071c1330262038a06dc097031e045c0978071030206941c280db08fa1fd4401872314aa1fe20d2c1a50e660f2c39641a587a20f8c41e4181812e08a41e483ff0006060406dc1a50e6e214406d8526834b025c08b8e3912021984198861f0e5223ac4154181812e045c3fa88030e461ffc3fc879f0662036c2f48a7482f3036c4e14151896212cc42d411789a608a208ac6a31c19025e04b8195022a025c3bc8901022e2edc3be8023087a0f941e687970f16161c1768380822b005c08b877d012e1de4220842f087a10dc5db812d065a1e04609858711ee1e5c05884b307ca04543bb4117812e1de435680710e2a23ac3c580b10eee3a141f18784822b16044864111888210bc49b4097822a025c3bb81170ede093412587970e2a160406c8151122a282c30f870702f604442d14151812e1ddc08b876f04961c5406c824d0f2e194c30f8a0a823330c40bd8cbe822b046408a824b0e29045608a8797049a04663b78117826a1cfa08ac115012e1ddc06c85050266088c3c283ef0a2a1dbc0ed809310f6187c383811703261e3a08bc5dd125904563c9850d0f09025e11f82430f2e1dbc12087150882009c21780150f0a14ac05480970a2a09e40998b83025e2dbc0fa877303be2e42058c0ef016104461f787848147005c03480a2821b116477c4107894e273207bc187032903d61ce861481671c641e887ac816304cc0988595047902be1e383c10b12100a055c86b11a23a2c479409b8bd6299a047cc67196d00de1538ae680533bb459140258a6a118a00fc4591b71005e00b83a31909005e07a85e5015e023c00f807105ca1b74145828d059611f407b801703c2041c35b86f30ab6084c3ad4017803e02bc07b812d011e19f403882e5004a1b740868e150d6a187400b80370e62360c12387aa802f007c04782e500e2043405780f7025a0a3414582cb08fa03d4298870f01ea14c400f808f05ca01c4086828d05160b2c23e85e50dba144c01486b7002e1bcc3d7855b049a060405940298dba38546ff80b3049a1c6a00bc33901ea1444298801f011e0b9408c8071021a0a3414582cb08fa026c36e8029002e0a4435b86b30d4a1a7c37986a906f60df42ad80ab022a02c40ff80cd075e024c0548375049a1c0c59e83150a0102be047801f023201c4172809b004a03d436e828b051a0a443f187210fd202bc3f085e51bfe19f435b86b30fce0b2c35286a90a6211f41bd89f70e020ab418a8511063d04361e583e30e69041e07a86dd107e1e8439740f7848602ca057c01f011e0b9401287e30fd20ce433e87e6811f026c01287dd003e092404d80f50cfa2054298808f020e0fe42f28291051e00943ee85910dba0a2c146872707fa1e8467f8ce1168e1adc02287030de611542258552811f026c4098d51020d00de14782910d0d007e07b801f065e1b747138036803f044408686dd01ea007c01b80f707c2054435985e5011e02bc12f817903fe045c0d2877f0ee2130436341a581ea04440bc80af0426009470c874d034a191a0bcc0af0dba00dc07b83e1158502be088810d0dba03d400f803701ee0f840a886b70de602cc0578eb70c92085408b40af8166044408686dd01ea007c01b80f707c2054435b86f3015e179421f842d0a4a00940ff81170aa638640bc8159181105e63a6823f0e89045e14682910726009407a852f0a6219243f381a509b9044636e80f5003e00dc07b83e102a21adc379802502221ee42998eb704161d32088c6dd01ea007c01b80f707c2054435b86f30d761794047828f0522164408882630a663adc104820b065e045c364857f0ec5045e260874082230a4414785910dba03d400f803701ee0f840a886b50db202bc2f287cd0afe167a086c6dd01ea007c01b80f707c2054435f86630d6e1bcc0578025051e0a443c480b3021a04443dc85910f9a2474120871e822314cc1028eb6821b1b7407a801f006e03dc1f081510d7e198c3c480b3036a10fc014828f052204342c881b10d11043636e80f5003e00dc07b83e102a21ad436c86b70de602bc2f2859f0b6e15fc75b82110ec503de05780f50dba007c01b8291051e00943f7859110ae0f2c0a886b70de618fc21f842d0a4a0a3407b87d507260fdc42740f784161db2057c0f50bca023c01b801f004a1b74145828d051e0a4428685130a22142427e87ef01ee164442b83cb02a21adc35d86a5022e0b6405787d504c604341ae83ad198a0c6c364410d85220a3c01287ef0b22023c01b801f087e10b42928d210fb21ec41ff40af85220a3c3f7859110ae1b74140828d07260694427833919f20df464082ab015e190a083c09b004a0a3c14887dd0b22205a047c037003e10fc2168525004a0a2c1478291011e337c692835706be34b43e181190fc2164407dc10707fd023e01b80f50a1a0a5201bc6ab051e007c145808f199e023c00f86dd01ea211c148828f004a1f8c2c8883f079e0544359857f0bb6078401b86c7097e12f404d828101f6007c21f842d0a4a0442047c6dd01ea007c4238291051e00943f18591107e0f3c0a885db0d6615fc0f080370d8e) (ReplayFast.packedGroup 6 0xfc1c081cb024a034c0eb80a9003600840ff845f03f6101444b812b067215a419f8b1111da0d3e09e89e286731014204896b080e25d4282852912f610cc21c839b0caa15b41788a7f062a2a420e5c1fb07020dfc20282c5162204f40e580cb0716087643583d111d9072e1c082c5024a117c1d180cd03960e0409280cd03aa2c4409e85d103fa0cea0fdc38106fe0e341b1835b069e07ec10e82c505820494202840913ae29fc0ec838f0042034c2b48aa11b3a0c5421c82f1152108761c081fb06c60d3c1ad837f071a101419f848303b200fc0548a9b0042087455e8aa109b6227a10ecb11027a1744092845f043a07f4202840901960afc1d1838b0a5210e417883390726077c5258a4d062a29221c9ca3114660c545174339880e10144608339118507ee1b18357069e0d6c1c081250ba2271453581d90196291c4cc8391067e2c440ad813d03f6355c51681df036e22a21c8c38104a20f2422d85670a520dae21c89b906210d8e1c08a3904a20bcc1c88a6906de0d8c4e98aad019629444d2836b067e2c4455f89ec87230e0451c837f0722274c0ec803f0152021451a8393152a2ab21c9c9d3058a032c15f89a5067e294453e81b703610e461c0837f071a28e4128847f153e0c2c5478315057e29f21c7c125007e0b1405481d701a50e061c083c90b9a17142d8438186fe0e3c1c0889c871f0f2c20283e307c222821c6c38d07ae101420483e311250e3620284090796224a1c0c37f080a0fa450d437f80e209421bec17b15a10dee0658ac086eb28d41bc8a2e86d7021c5348aad08b200e414e80cb058619c45288a7d134a1844022815d00ad0d5655b81bb14690c7e4e084830ae2275a16aca91074e2ab2128c2d5080a0c7c1aa8251080a0b541ba836b079604d446e437592260f2c488436b826a236a1aac35507c20f2c4b3432f865e22441e7888e86ab258c1e7895e865f0f441f48966865b070c55b4325864a279c0dd89bc864b070c0dc8a42863f0b54202831b86360f8c771431b911e0f2c44641d1808601140e842e58a0602ca16cc4eb09da29a47188a2c85ab0b5416c830505fe2a3216cca9905ee2aa216ac405081236ba10ec997043a355a156c45900720d7429d42ab804e1d62153c0270ea50a5e07c80ce852b012c093429180d20a3e03680f8851b0c2c6cf84291a950a2e013874e83cb005c07840c58bce0314104853303c90a2602e8eca8503398453c859084eb122c20e8488822b11d45f54025822a009200bc0170b1909c600b853e81d3005c07440df802e037a137c0170a71098e00b8b20848b005c6c341f5802e0daa0c2c0171d7d05f600b84ce8253005c6c5411f802e376a08bc0170b0902f600b80bc81f3005c49940bf802e02fa015c017005502ce00b8442804f025c0bf8023002a02cc0da811f03fe088413c81d303aa085c0ca802700e6045c09f80f90fa21eec2f382770cb618dc0be81550309045e011801500e6025c099812f026204a4113816704b22f345af8be115d217c409c8e8f17a20c3c2d881f5022d04a6099812f026204dc094817b179a2d7c5f08a0906e20dcc5ed830f17a104a6099812f16da2f8c60e8a0906e20dcc60a830f17ed03e604b81670f6e098c12280b1047e1c743e583dd0f7502ce08f809702fe09e40ca802704a602c412e81310266246409a879f03fe1c6409482710cc2187c06b80b301f10996228870284c71edc12387d2830b0bcc04b8133025e04c40bd8ae915ee2b54586813f00f213b46b586410c7a19bc3738d7b0dde2bec1878b06823f04bc09888e702f6047c0aa815d0011047e097813115f2054c57440e38006036a03ac11f0cb1009e03a8071021606140978027070a1b9418280e284c3166458642418256090212fc12b09bd095e23c838c84ab113433c424f816e034a124c5370a3909062ef8e02845b0a4c5b2422389960caa108c4f5140d06c60b08956818b179c2da4027830a01d42208027092a03141ca82c5058601c41cf8c9b1b6237a4108832d036220dc4198825020a042c5c24211904220447138210818b01c424a847d030a01d40c9822d020a042c06a8e3b019e07fc05c8241081e03143e38223103909065a78275022d08b60c280750326102c11688090fe212cc120422d830a1044205807504de08b412082490f7e24d4410881d13ca2042124c32d096620dc42e84c7076e0e6c4264241825e042c60a815516ad08b6099812f013602e412a85c903f9088e6fa81b106020c146d882c119d108460c987f083630cb41f2883681c7038c4104185825e04c40d8817b17ae055458040c590120f943f84075812e088c0b38587026609241278097025e1f5c3ef812d098201d40c2813f0f6e03143f2821108360e6c10e87ea842309242c380710421088e127858704a204d404b879f03061e92108c7df065a1f6a0c2ce391b5606120fac5890349045e097813102aa2f6a071c3e11021026e10b8133025e07d204bc0970136038c08b81910eaa0cc43b240e38136025c0c7819104521d3c3b284b70b9604b40718521096212bc3a980710ed60786001825281c702c407187610e260f4448041819a5605ec627409b812e064404d41519232094a06dc5f109cd026e04b80db03c2026c0978437045206045db8c050362042c6cd895b02a1026e06d81e1012e206408b880d0972))))) (q (q (q (ReplayFast.packedGroup 6 0x21c070833f058636245304087806a07fc0fd4035806a021c049802101a225f453284590196273c00881cf153e28e47188aab037a28ca043c093006a021c087899d004203444be8a6302420c0c54c412182420084068897d021e298c0088ad702aa27d454c817b04422852090c02101a225f40878a6308b200cc00882f3053a2b5c54c866702c2055431e833f13ea05ec50a838300be061c0b88a9d1bbe089c11781dd033a28c2087c02101a21014204869681c30274008899902c227fc31485fd14b229ca043c02101a225f404382f301c226bc0878a7281c3021c01080d105e600d44be809300220384161857102422664530803108a6011477c89f1032e39ec3494197862a0cd426b82a10cca192a090c03501260084068897d010e0bcc07085710586126c035845102420fcc333863d0586004401080d1021a05ec0cb89f31422061c1c18ddf02e22a2c0ee81e7044e0674517419785e6065a090c99b00720c5414e81a10cce19a402d86730d1e263c73783351316135c150866481c3004419f8b6309b6048407089ef15ae19a41a7868f1d660c5419a4121802226640e88f02810f0084068897d0022174c2e28409010e075c19f812109ce2d8c26d899905b63be41d541d7810e0be401a802101a225f41ca80930022102416181d71332298422983151df2243c4f88ac3128608540c78dde83af00d40498571058611f404382f9072a0044203840908a2075c4cd8039062a0a7456b895912ba199c29885e50ab619cc37c8e6f0c6a05920ebc1d700220084068810d02f627cc508822182163b2427041d785f2065e0228264810f021c17a89af021f399c087412185ea00442038409067e2b5c53789e281c3112c17a81d102c22a0a043c02101a225f45394035806a021c0428a6a810f2a844d3801105260b241548a3d02aa2b5c202840905e60bd430b40358126038401a89b3010e00442a48569067e075c04e848701f700e40428998810f04947848120806b04940678505010e2694275835301f602144cc8039006903ee04389a506a6074c07d40e18126038409081251df904860088113073a03ee00884070736247a07bc42b092d03861108549002203ec2b484950062021409080e108ae03dc16c85170dda18bc09d81550db60eaa07bc5490ad21254070845700620044729866d0d96146c13c85970042034409287b304b903860088a7701c20554502837d04f203dc5134121863a048453b89e706a2021c55b4121863a0d9c1a983a9138903ee2a480110b8a174419f8573013a0b1c1a78031090d024e09280fb0126033207dc9950062049409089c1032e16ec0428a4701f6297c12882c3149229340228053006218443388dbf14b90946008833f16220de44ff40fb804203440438a5109d6004420282ad0b2e03ea0dec455037907ee09280d2832f04941ca80d2806b00444cc8da91365004619c801101960d540fd8035067200440e18483058a065c1ae825106d60e5418f8325036a0dec1a289b4806b0084068897d06aa279c01a829b064a004419b8339032e37dc22c82dd0ae2094414f86710c2236241aa8339036a05541a28a0485bb0d5419b8df7032e279c19f89fb0ce218444d9829b06aa279c01a8a208537004419b8355080e102414d8e1b05860b74241825103860afc0cb8df706f50a6e1aa8381139109461aa89b3038626220cbc35514ee070c4e240118042034409280cf021206d420283fd05e60044042836306fe0cdc1aa8197148628d41288a2d0aa20d4c14d4085804225f406840118042034409280cf02120dfc19b8355032e06d4203840905520e34008803f015202145218a3506ea0e4c1a98968871b00840688125019e04241c68405004203441fe82f306aa065c5218251145a115c515438d8042034409280cf036a0d8a1bfc197036a00840688a3706fe0d8c4eb437b80620dec729438183862a2a1bfc35503862b021bdcdb300ad0de62fd805686ab008406884050b5e042c1ff40578062010c0aa8056866f0cdc51c808703f50ce61b5819714520ce452f81c306f2270219cc3391bdd065e0dc819706d6008406883551382120c48d832486ab0dec0dd802101a237640da836b14be065c043835504a200840688dd90212032c56085cd024200ec13c8253047a017c03982f3061e39b453b801b06a20a6c4e38a0486f700840688dd906d60dec0dd8a5e86f700840688dd9032e06ec1bd802101a20e5401d8109036a1734090827904a608f402f8073061e0b421bcc085036a008473680d086d706d401080d106d60de42d781bf036e120c4de845b159d0de60df81c113cd0dae19c81b7036a008406881c114860d8e0428e6c867300846ec80d0837b06f4747432d87d20f3c43c42e38c7a067a16ac471057909464d981bb132108761bc860883f710142038325144a0cb44e9400b85c6002c0cc412b88ae06ec786402182560e0401081d79622055c19f41cb84263a4a010c381039600840ec8dee8043072c01081250722034a0e5c38108b615a40e581d50a51072e010825107920daa010c12503960084067412b83f60dfc202821c804300fc0e5838108be07ec51c837f024a101c202840901a6075c054802102560ce4294843905e20b541b188950736226a1b1c3d102550ce60fd838106fe15a419f8b11069e0f44435412b86fe) (q (ReplayFast.packedGroup 6 0x114c21242d982f6114c26b8bd509360c5425a8bd30b2e0b0c5ec840b17b6042c12e81b51de20574147800884e7066c26b89ef0cd21a3c19a83130cd61b5c338862f007205ec1f98ae904e60b0c4c68b050326102c583810b05b201841b2c30d05de0bac09383b9045d0b660bd845309ae2bfc24d84b50b2e09740da8ef102a600a4147c43f07fd09ce1f9817b15d2066c26b89ef0cd21a3c19a83130cd61b5c33386730922123423e898d15fa0b240c984e309ca0cdc304839515fe0ddc0308273064a0a3c09381f3047b047407380ef009e00ac0378dae83e7027411e81f306c909ce4f786710c5e00e4099802705161d9c57b8ad71d0e083c0968272851f01840bd84e509c6064c4c684530922123426b828f013a040412c8597096a1264059819d05b10a3e030828f08a609642cb84b50932367c224c06f08910cde7378315066d0fce73881911cd605d460989cd094e11540c889cd094e39c41648127139a10e47358e71046602741c3829d07f1066e0cd841502f630dc5eb8ef702aa010c0da8ed505e60c1c62789931b9e2dd40e18c54833706447358175139a304c25384391ce2066c59b8031024e11a40aa83f308df08cc11743f397f6015430386110ce6356433882b3198a0fcc67a42b388d60acc0a1837703ba0fe2234cbf105fa2ffa0cdc19102ea304c4e684a71cd639c422a819a88c7233c470820f082111561198287824e08be04e801104ad066e2298191139a129c24c81751cd639c4164845500622fec2318ef702aa3b5402a8ccf198a181c143822f08d635643608c6f0336050a231c4530e062fc222acb2515da2cc414189ef046608bc093846b0cce027458786c1070e13b42778b4504222cf2228c0311de60a1c02d85f90c0e1a3402a833502aa0c545fe444f80622f7c6248c4d02aa0212225cb0b15ea2cd421d8b3a889301ac07c443b893e10ea221c6d5066910fe12e8259038e0f1221dc05b062a3a8c7374437862a10d627989ee85b7116419d82db036a071c0e98ef917c62db40de8c1c885b0cec16d81c703a62d7458a81bd15c910a60ae81c11cc9106e09e89e907e2106c649442594562f4a211c04302aa3c2a16cca7905e20b646c28eae883708dc188841986fe096220bcc3702f6337220ac17b1601104e0bd8afc881310240674005862a0cd434686931aca184400280528823233c46c8ab51149103e25380d08813074c11244078442044c109853c880b232446b820911f90fee76b83bc835306a46f143f988de151a1fbc14500550fd608583ce80430084752406380c630b21e7c25d079e09621f8c10101390f9e65c83c487cb0b044f5832684831d2c3b582410e250f7e01d80d487bb01a4082806d03e90f6e2f1855a830b01bc03581f4814f029c0c2428980760a221ecc06109550e362e785c30ae9038613480d101c20e321ebc4ab04e10f362e483cc86af32946328c9f195e32a472d869b12d9079e1ab81e687ab09bc2b943cf838e08f21e6c4ab06a10f162ca8e20877b073c03941a780d601c4015825901ce069a1ddc01105790ede0d08de8876708f412c43b1918a081447c40f5833a14a42138546812703d40494149852a05221bfc5a906fd07860f08258875f0e7c06743ad82fe025c080806d06a50eae33a8954875314b44584393842e13721c8c1eb01a10dbe1b78250871f09441b98dcc834f069c11e438d8b1e02ca1c1c89b1d1626021b5c43106d50e062a5856a8117022c6f4437f8b5a03421bec233020209621bdc98107d2226a1bcc3e111450d462a18541016505b60bf809704da05b4119835086eb05ec584436d802e03a41e2436b8872151a1b3c55f0aca03421b2c0d1047a04942a343638466094a1abc23301390d562b1856f01a10d4e136835181f202721a7c0c701390d2e5fb8c0d06ba30721a3cb090a9a2c32176c06105da01cc2188dad0689017602e8eac868b04f44f4809d017a065a19fc54d18b50ce627986b0800f0cd434686731aca001c36043378cee0cd2197c04308d21b42192c01705b90c7e12e888903b504fe299813e863b0ef416ec4a505e10b6e2b481d506750b661de82f08017113c24d8287074e13ac36284250d0217fc00542c7858e06fc0db8b7e858f2e1c0dc8c64855b03ac14fc0e7005504fe09f820b1add0a7613580b901390a6e22481bb1b410a56024809c818711240614293825203fc04e425184a20a4c5de836d17310a4e1ab8359174109465cd8bc48443080c4548113041222b2008c011052904560088114842b00441a541ef802207ba0fdc011137d079e008836483af00441d941d180220d1a0e7c0111da1068600884f8833b0044278419780221ed2094c01109ed049e0088dd0824b004427d41218022393a087c0110251022e008808a821300442b040fb802235f2070c0111afd0206008808081a300442eb409d8022049a049c55511e1021e00884f91561021618a804516f60cd201ace51065d001e211842105c2001c15840219ac239ba008c021002202144cc810f133a00d456b82f5134100d60108087067e00d40ff81250ba2054c4c589af02f6263c02f81871bbe1b840b84087810e00841aa89b3006a004404e854d02be121a043c0fb004300d40ff802101a2101404383fd021237ba043c03502ba00441798ad7010a2994018835514ee115c09d862d0c1e) (ReplayFast.packedGroup 6 0x301c5538c5308b2015409380470c0d050e0c88183032601dc04a817505e62d0c59689ad06020e1c5ab4095816600c4779809501fe055402a86070ce635640b48e6f028633540ee810d040606d41128ca282d3332c17a8cf681ff2d845fb409581663bcc01882f319ba33ec46f8d11180e0a0c22c846b00aa0bec77c8e970c0e34ac0da867313260ac45d982d7012a17e2059c22d165901de0c88077058a02cc09e8ddf0c7627a40248295007a033c069821701fe04a2059c0771b620a34246849100ee00f414f818309ae05a40d0844f03ca05540598a8708762a5a0f2cbfd1802049618a83350cfe1322059c4d7030612342488077007a0a7c0b481a1089e3bcc01882c509ca138c0c980550c0e19cc0f281eb19ee340c2288263081602cc68281250a1e31ec03c8ba483d710ec3048d1906ee024a0f2cbfd010a30020d0c183091a124403b803d053e05a47798031058a1394271819319f6237c6038aa71a4e01541318607016619cc0d0821d1a4505a62258b4280ef139427181911b62060c248848d00ee04bc09e8ddf0c7627a40ee800f008200640f282ed064a049c0f581f10a8a0d44173808703e600c40b48c9918ea33940ae81b71d7a067a0f9cb2d16462c541dc8b4a83cb01dc09e89e9032218ec14a8049001e377c09784e3032612440f283cd0836049a0f2c2331cd505a622c89ef1506199c09a815d0c7a31b40cf8cb081632d0c59a8b2d086e2cea03bc2c9072a139427181911b62060c248848d09ae079419b806102ea0ce4038830d016200c477980530c0e18446ac867113de02645fb8ccb187e055414289e102d217e403b816b024e085419282dd0b123984120416b813235643398047056606746dc40b189ae060c0f28337067201c40c8817500c20b241ca84e509c6064c6d88491091a2cb44d6845913de199c0b58127064a0b742c48027016209020b5c9ad166a2bd458585c9008e009c47381f3085a085c12940479ab219cc142804708d62784159816b1c1d0ce626b818303ca0cdc0308db11b3e0bac21e833900da039407c809d009e028c02843398306135c0f283371b62367c21e843900c2124424686af032205d416484e509c6064c039803b00a2049c0f9839f07f235a41294337873a00c4779833900aa184433889ef1996335419b8bf6867304e40aa8bf717fa300418a8338873b2bd459a83371675079666e8cfb11be301c5a18459008e2a0a0c1c18303ca0d360c88946868b04bc18582ec83cb060c09e89e903ca0bcc0c8863b05e3003c0248c93013907960c1813d13d204bc248848d05e206446ef863b0032006c0248345058a138c272809d069a27ac1e6807501c207921a6c0ff1bad0d160c182f1032218ec024801b003201040078ddf03ba12340c9817b1b6204f44f4812f09220d1427184e5013a0e741768325024e07ac0f883510a821514173834d07e610246138c2102ba06dc732440982f627bc7858667026a057431e8c1f033e30aa1f9c17b164e3bb457b8b03077327bc0db8df9033d0e7609783cd083601d21a2c1910c76012400c8041001e12340c98ddf08a605ec09e89e9025e124461b84151506057427184e5013a30a40f58075064a106a16fc3350cfe0b7a178c183091a271c00781911cd6017c09782330689098e0138767073a1d62059c491091a02cc25582630b26096403482f083370be419b4183833600f4248818305e6358a16ccaff181e2c1a0c1c17b03360b046d8819305b2025c145802703061d5216cc4910336352c0c8819b058a0b046d8817b0772064c2468491007a0a7c1f984d705b227a45098337141d0b6627284e30326066c162803d09221234204812701c2098c12c806905b110260c8819b058a0b046d8817b0772064c2468491007a0a7c1f984e509c6135c2e483cd095602cc0ce840905b200f4039830f1b0a097407c804f034d102603588bd082205545e98bd5008a00121f9c03d17ae285c77b8155036a118c038806b061e0c2c1298e43189e04a40d28296877305ec0cd82c1007a0644248848d09ae0ee414f8afd15d20cdc6a58afe853f13942718191026239c402f89cd1cd610e40708257013a013c14f43b989ca138c20a899f0262017c4e68e6b087208cc070809d04af02fc12b423d877208f21c3c061021601cc01d8bb705de049c27284e3032612346d882c91b3e0ee40f98439013a094c1c38d6907f10f9e05c80fa8773018418683b905d505e604b828b004e1d9c0b385e70ea61d2c038840b01621c4c0bc876086cb304c16184e509c6064c248848d04e2049c070826300460964178c06d05b3041414b42718b9208bc1e684ab023a09c4049840917c90a1e020870283e701840f9423d80c212442468325050d07ce11e81f284e701bc01541f3813a0e1c0f94257817a0fe2011c1930032008c03481cf04b2095c131812683370fcc0cd817b04e60c1418182f918762f4461a810b0326253457d803b1dee2dcc0da81c304ba16bc620427388a605ec1f9819b0322135c1398bd1032638bc57d8ef702aa010c0da80550c0e182c6ac86910dae0cd4189846300e201ac129825d0b2e12d420f84990d32392453c82f103ba0f9c730427382f60fcc0cd84d7007227bc33886690cd618bc34786d7066a0c4c1398423032627a416c8061084a0b0c5ec840b06ca2f6a212c17b0846))) (q (ReplayFast.packedGroup 6 0x140008039166a3424018844d02c202c45fe812f024e0274165803d03ce02a201cc001193a040c59a8d09193a058c018844d01622ff4165803d007227347358431016500060288001059602fc03f803d1a5e318407d8d1d024a0bcc17b8c9307ea351205fc07f008a34bc65f803102ba01543038673017e107422282b1062a352c68e40bf82ba28346d08bc7036a3a82000c05116862c2c5ad82cb007a000401480fb1676049417982f719260fd45ab4001889a057c75286cd0da619cc317825515ca04144f5825d167606d418a800102750146098805f02ea2734735849908720144165803d01f202740908073061e01fc1798d2f1a3a351418a82df074e392c69c407f889a01fa028c17500be04c405f8050800b008c2f885c70b7e064c0c884d7000a03820a4c033016103860708413059600f40bd84530062311c058816117a604bc01cc03901530404649825d034e06d40208da08073027405c8148800b135c0118191032636c42df85c70be217cc07080a903fe021c07d8039008a05ec229807f1896314417c80048073105401c837481f700f41858c931b3e027421e81428073119c223803d02f6001c169830b068a0b64574830501f5001e1428aff0072126c17c800682b705ec2298c4b18c6317424d83150b32110a0a5c17b18a1050e08e8291079d049e08e81e9029102a607080a8821b04740a4838b018e061420284b31179040e14580270ece3aec104874681ff04041188258815305ec22980a9008a01fc618815d0852368463181b5041902a6229817b082a00a4584815f1d4a0b2c369803d0c5e095456a8105010202a44f581d900720d1c47440fb82ae104203fc03100fd038602f8131059602fe01e80f903cd02ce0a581ef03ed02c60ad832e813307341d94095855a0962043c023059501fe0b08de480ef0f7c1224057965a2d741ae8b4a80a302cc0584047860613cc6df4023892a008a01ccaff062a2bf2011c0470582060c01c834d004500e6133826b13d202644d6810d036a080c1128a5a8047011c16182c10306014415a802302d62cb2011c04700a2064c15a80390586060c03b830100460a2c01387670eba0e6c6fa40238306011c161805100ae008c15c807f11ce0f9c16d407f8072060c02382c300a20ad422c805700ee0c04179807f00863be474b81b5012634fc4c98dcf06d101fe0498c1080ef237c0498d2680af011c0118051056a00e417980610586060c5a18b5306022d5c08582ef129a049c01d809311ce10b40f680ce80a300e4179802300c2011c1618491091a1abc6cf82eb024e10e421e822f00a2047400780fa8073011c160818309ae015c043803880af0c4c03b807f066a1a4c34786110cd227bc02b8bf680ef2d0c21a8b2c8073011c0c9802305a60aa401c80970516009c3aa83210d1638e201cc183008e0b0401182c3047a00e403f807719d2102c675407780ee30442058c1480732d0c5a9840b16ad008e02382c1030600e40118099152e0bd45534023808e00e460982f3091a008c00a801d19261b3c15e4023812a060c02382c1007202cc05f81550062010c02a857b0c5218443388c1309ca138c0c982c3092212340118cdd19aa33a417b8ceb021609c407084188047060c02382c1016600c460984e509c6064c17982c3092212347298605004606d4007806d0076094c15e81e30712038205fc0ff180d025660980470072139427182f303220b0c248848d026239ac070822f0512375a01cc0470582060c01c808793d2026403b89ac8073060c02382c10326304c01c807f02060c441e48087012a02fc14581791be902fe0c18047058200e46098103010e01bc03582c3017e116414380470586050a043c06f00d6060c02382c109ca138c0c882c30922123409889cd1cd610e4070822f01ce03bc11c802b00820aec04383f903ba05a40b5cbf719d20554049416988b227bc03b8a830cce2f8c606813505c5040e0238c13058612341538023001e00ec71d82bc817f0d946744023891a324c1dd84e509c612442468c93045e02740708023017d025661f807717bd01fe66e88df1c02301a01cc183008e0b0427284e30326304c0c882c316862cb459d8b53050600e44f786671aca0254038806b00de040c585805b1cfa05e41d281430082006c15d80110bf2021c0788b4b046201fc58a41438056020414b410389ca138c248848d026239ac23780e081cb067c5a54095808e060c1618b5316860b0459689ef08162d5c3338d651676138c0c98c130922123404a8b0b1cfa05e41d2810b08023b241bf85a907ae0af204ac04703060b0c5a98b4308162d5c27284e3092212340988e6b01c208bc08180ef07f901de22c8a4480a301cc12b80e50139011e0c8807705e6011c09e863b13d20bc2023c07705e61244739807705e613942718193032236c40c18491091a02540ba86af028600c4779816902aa015430380470132332c61f816b024d011e0c1814302d206440c98077012a05d4248848d05e636c43578047060204340da81a100a2264c56241a18306050c779803102d2055402a807705e636c40c980951b3e10e40c881750922123435780470602181c6ac8673024e0acc1c38d0482d3060c0c8819300ee02540ba8491091a0bcc6d886af0286011c4f48bf706020e1c60a40479de600c466e8cfb11be) (q (ReplayFast.packedGroup 6 0x4740b8411581a204542a34019803203c414a41539b6a102c0ae815315e106b6019805283532e3c64b8cc1037a31aa0d3c18d02d1068e6558161163506860ae8b5083130624251417d82fa359a0cdcdc10715064e1338192832b381c47d405587c60f8402a41838a62060a0c9c26d02d106463ce81b903863092055cddd06510086010859d090202aa0c1c309090218cc37b83da82f3115c6a4416b99da06ec6394169800206520b1c4d31be5056e4e5832882a324bc6f9412180e62fb43b4409d8b9e0f32044c089013903fe188832b0c2502b607f825106e20482046c1b70159001e0468089000e06b20a6c4d503390526561890a826b169c09a4143848e17da09ac5c90b7e15ca07bc43301ed046e03483ac8207046c081412d839624c41058950824f323c5c38373195d0496479825f10d502f60fc8ebb017904861ad836f19cd046e08d8301060a326208ec4310032053208dccad191e0c1c654410d91e222fc468410b85fa3282081ccbd192a0c0c654409d811a0272080c88b041621f207fcdcd071e384412840fb89520272071c1db048e06ca070c9470595037e2f3827680bb00f4187805c81b7054412e40c197ca2c6205fccb502c22c72059c4271ac5025606f809481530a44066409982ba054c57740879caa21aa042c289069d01f658f8161197501462f6894480970f8c1f088748073186418d402385960454767402187062542003c2690139001610184068003008c00385f309ce13146c980b3000a0004023809d02020e8c06780110ae607542bc4011807604a2003c0230166064400089470326135c01c86e5004200f4028801100d2040404e86cf053a07ec07c828b0ece1d743a3812d07362a240038b5280230084025802300a2188c0c88001016601f40c980bf00220afc6eb4051804606440008021009602cc03e81931dca0afc028824f01aa0e845b38098809700f40118191000202cc03e85f11b26139c2628003008e0274080808702520332010c023016600840258057820207ec168404b8046064c00080390322251c37280b300fa012c010862303fe2d8c12e80bf087e06d40ea80111bae0e5405581d106963be402b4011816600441e783a116cd0086025802303220004059807d128e00e437280050326135c3868021020610141ee82d100fe0e541f485231bea071446a850d11a101fe439886104122192025c02303220004059807d128e00e437280050326135c2f88d9309ce13140018047013a0404043870d0442008201cc0230166000403f8039013a012c04280510c462aea028c0510001021601180b3013a0404000808700a30afc6ea404b804602cc01c809d0202030403f81910002251c0c9804b01fe097412c83c5036a02140ff862303aa033c1ca81d1147e02ac028817b17b90146028815706e9021601180b30072027408081930096096411b825d00fe03fc1e28005032200044a381fd16c6135c1c580cd01b600ec0ec810307fe02a4042404b804602cc01c809d020201fc00281910002251c0c984d70be2021c273870d0716036c00182208073030403f8023016600140c88001128e064c26b811d00960e8427385bf0be2038415f80990072035204cc10501320972070c0b901c2032416840e181b6040c08682d081b72d8c01480091dd605244b040c180fe008c05980bb0d9e04047728087017f02ec31183ae8167171c2ea84e681632ddc631837118b9021e01181910002251c0c980db01c607840d48224810b0e2c776840502f60984583407f83220004738807d80be27346e38431008e079a02ac3cb11410126023810f075e0af2023c04b01760af201cc143079e009c3b5807109660a9a003c007182100860148009197e001e018844d016100162e089d88003008c0c9819109ae36c400084e7000a001c6848b351d7231245428cfb0baa12dc018844d02c202c45fe847715d6077400780410032012414a805507e20ef4303860b0c220784179863d1aca1a44369822701de08c45418335090a09d42508c7b19960c5c29185e50842119467b830f034639f4682807d0235001e01180050002139c0c88eb9098636c426b80870072001c010807f004201146978d1d0062049417b82f31a8a042c7648aeb0dca306402a849d1cdd00865a18b5b1676113409282f705e62d5c0858ec915d61b940108af4800f2c2c03f8c60800b008c00084e703223ae42ea85cb0326135c002841315b6001c23b8aeb0182003c0208295025e111c0bd803102c2311402a8f0b01520fc4649860b1866165c4f582f30dae0cf462140078046000427381911d72001456d841309ae111c0bd803101622f4a002c0230002139c0c88eb9098617546d8819309ae001423b8aeb0182006414a8047088e119c03f85d5082a0fc40f080ef0942001a023c4d7004606440c98db10002139c26180050baa2bac14a8019001e11dc0608eb9098a173c1ba814b02f6114c018804707e2324c01c81e105e60c3c625823101de056c62e849b062a02140fb8443026a075419640478baa05ec0188c3d008e0fc418a81e1189603bc25040059d7200142238467059600e403f8415000f05ec003405182f62ba2002ceb902963bbc002803902f6066c62540398616367a002ceb91dde0dd40a5817b084630f2000cdb10046064c0c884d70b8216fc2e385f10be6) (ReplayFast.packedGroup 6 0x1040a581bd003200bc03c81f10002016c25781c9026e05ec5848c2300a7014c306812a80f3000426d805b02c205ec586837115a9016e4a78977127a103463e8276805f000401081f102c205ec58340219bce136c0bd8c5c803301040da81ad001a06c400c837102c22b92006cc611a12322c68e8b5b178e0a1403c849f00b60c54017800d0d060b8200cc01b036a000422680210362165c1238019018613a428c86e70dda359431789ff16762c2c6af8b34837b000447281bd03de136c0f8c17b016107be4698e1310e106f60d681bd1a920dc45e341bd889a06c41b88da115c906c65ae81b11a1506b65ab8d05036235120a5c041038e07540da81ff035a06040f8800103de052c0f98371037a2dfa0f9cded090205120f8ccfb168606c469741ad821a06040d681ef06e22dfc5d881bd837a2b720f7c17b18a906b65d983711a6103ae00180ea834b2f040cc84db0359068e4f581a282470694139803880a3048c02841df92920cc44a7419795ae36845964159827a27a47828df1032d01f60ac807c8007093400181a682a7022c26a83b6806f00dc05140dd9e0a37c400380da8187162474140a397f2086457380a300b2181c3088d590da6054c06181df01b907b61bf808f07fd039e0bf809701cd062e0c5839083d724a444341e9808a00ca0d6cdf5075500ce0d680331d3907061578e1d12a5039e0738224837310e408a40eb809e0252073c2530466039c075823107ee249a04ec09d072506be0d781c10371009e0b4802701b5079613c816883c7064c1de41bb9a3e06ec63f41e198f206ec68341d7859e020e45d808282f304ec77881788397052c69741c99a9205ec63141b998d232ec5c68adf143106665e181b9190d01ee03d8198838b2d640dd8b1283470afc19341998d2a06620afc1a302ba057c5a0415982ba057c5aa400b85fe002a061c15901850196032831c838700043b241bd82c20a6a005c359001506de01d82928357099c094405580aa287a0adc15b02e10516494895081e7051457340e190ee248c488890b124217ac07940c38a9a030a01fc0e10715009601f8024811302240d541af922e2f120d0c19d06e20d645d7419d976a34941ad8d2c833709ec2fb40878686021a025c04b010d06561bd83e306f105f62f285df0bd226120b9c08903ad04fe458891f11fe248c09f890482db0744281415395ce028c34e8bf8827f178c09f41459df22fe2012c8a9115e22ac45988b507a60092096c12d07de0fb4471412d90ea0fac43341239a4234b41ae8cda8243234447788db066624a2086c92911a1042e0e481af016a033a080c86110da21bc0128862800f001c0d740d39c9a22ec0b840a39712338c5dc835d1739005e00b83c68133028c04c820f040224fa051c099126208144a8407f814601fa05fc12d0219028e0808213040e220204cc11312160824482408f84b207341e240779ce2103c4b2404380ee010c183810a80ef326465e82fb1945019e7758c988087325417f8c8c807f044c1cc88b28013002408280d48013035402180090aee034c05a817c801300240b4817f012e034c05d824f008600fc03b80610652028a01fc00902d205fc04b8066804f05b412940098012093406a80990021002601f8da300020024013876710e623e447e8077124a01ac470402781aa010c01380bf011e0e040bd817281eb067408a40c181ea034205fc1d90419028e1678e1b010705440d3406780be01da021c0d5020a028c021855d049e053c1f28083176e019c0a9816881070024041806b00ee034c05d875d016a010c2ae824f029e03546a68759072e06540d040a381aa041406a803b049e034c05d82d5008615740a7803f010611f404c800909260b240518bb700e6356c0cd838d0bea069a051c06b00ee1d943ac871314aa1d5204cc12301a5024e0a2816881071254021c001008605a412780d3017202ec0a7803f031a25c40a8845d0591010e000822b0326035423e80091b02368c0698081016e053c021846d12e211740518093010606546a640438002360406980b7029e03546d1822b0012028c01d807700d62fb409082d50592024c6ad8c03194e2cfc6938d29008610a201fc0d3016e064c08780d4804f024c004c0270012064c6ea80fb08f60b3a013c38b001300242398dd5032603ea004c24f007e3554013800880cf034c05d806700ed009e0b480d31aaa0302004c03f01aa064c004845d013225c408781a6801300fc06980bb01aa05a40138193001206dc0024099807e03540b4819309c606f201fcd8101a602dc01f80bf029e02620cdc341071a15d4137810f07b1054e24980d3016e123c2fa80b51b46035403b810502a614dc2ba817d83b235320a9c06102fa3b02060c0b501aa053c5c5819303b20e340de403f807e36040cd403f81a602dc05a8d8101aa009c060845d007e09140358d628183053c0c980091716009c05280a7049a01ac2018152801303044738be7021e0c0c0148265008600220dec10f031906de0538067859211c415e81630652019c0c640998132180a0cac099036a06dc5a98b29032a2b5a0dbc1b5036e33a477b8bf4836f02640da845915ae065477c8c10832b0bcc2588307032a37d412688d2834306d465b8be91dee2c720b9c33f18b105c6269818c817f02fc0af81a0823b061c0b4823f02e6)))) (q (q (ReplayFast.packedGroup 6 0x8cc1bf8d96801b39c42b1856f06aa08ec03b4007874608aa001c3a3000e032c063803b001a0b14000800f04ce063c0d58085039e03dc1158003036a0e7c1618deb014e01040278ddf03ba073400f82f300261c0c4f786670c7a00840bd8af7033e2c0a010c0e51629004e0108b2f02ba004a010c1971b422c9a007c00d0006001c063803b03c6003400380cb001e0b0c063806b0042026c0538093009d00860068007058a032c00780c700d60b0c1cf83950002064c0b480f704560d3c72683f9014e01040278dfb01ae0bcc00f81ed0622019403a85d900aa004e014870300cd003e0c98010800f00341628013001e0e8c78280cd016e053c0c780b508fa0e5400080f700060b0c00f8e9f1402033405d808b1e0a001c06680bb1e0a008410c80f3011a0aba010c001004204fc0894021855e254c0f489de801f004c00682c5072a0e8c00180cd017602dc05a8a011e0a000407b82a10456053c0b4808b01ba038c0c2817104b2100c14080ad006a02fc081800e802f00046b680ad04460ba401c80990086003a009c00d072a03242b8839f058a0b0c0c9801303f5000e00080f708b636742928dfd0005004e0c9800101ee022c115827903ca393400b81b5042e071c0ea83f9002604f46fe8dfb029e0104764802106fe0a3a010c2f3088a000415081ff08fa02b407f83a5087e165c00c80210046009401981650c66197c71c81de804b05ec09b8b73188230e457980911ae5008e09b8023053200cc3338ae516ba01ec5a5402399e631d40298b2c804300046f6814509b2105c06f80330306252a00cc8e50219004e0f28e4d04f2035c000800301d610fc147806f0072004c0c0401783ca09e400080f703fe0cec6ce80e704a62c5c03780ef124e0ff401c8dfd015a05240b581c503c211140f4401382fa37d40768882801f0b34028400d801a0e8c1ca800f16c6064c009818f007e005c01d80c703560214040834f039e0bcc06b824d036a08fc09280f1003203a40e1876b095e090200cc0010082065c0be86271cad005e009800d001e064c00c824d036a37c40668f05031e00fc1658b63073e0e8c1ca800104fa08fc00b82111936061420180210782018407c802d004604b409d862d0c1e01645708b2b06be2d1a011c125119603644354021810e0084080817d119a189a010c125119a21aa00bc1b51be23c144a38b6308c200c40ed82b702660d240b980f306460494435801711990066006800f0596004c0c78947007e064c1cf83a300020064106825b004204cc1a48185080617840568103116221ac47788f30bd20ea40df85a480430f140e883ff010e028c0d788b08033004c13e800d019a02dc05a8df11e0a003c165818f128e00fc0c9839f07460e540008243011200740c28021056e008c1088dcf0b4e0f0c01c8025058e00ac00c4025804a22c2015c1991782136c1d8402396c6118408b85b107920ff401183b5014622c445388cb02ce0642011c0011ace12dc01188af116e12c456c4023855e070416382f5060606ea010c02302a616245b48020803b0e7c22082ab0222022c01b4013801a003c0c982cb073e004c01d80c7039e06dc040802b034e000c0b485cf0b9613342688151003a07640e6808f08c20744172402b825e0134015401385963c1406680b70105003e009818f0326068c1d1800104fa003c22f814d0a520934292400f802609f40c78193073e068c01e82bf13d600341d183950002003c0da824d047e00c406380a1010a0d3c0e681cf02a60c3c06b80f1077e172405e804b02be01f40ca807f0416016a03fc07f07c20fa443f407f92720cc44a0404b80020494025817d0c4e395c0d640319e0a03340ed80b502e613540d9400f807a27ac00081ab019a37c400780b50716054c0108185061e0aac3aa81c30ece1d0c289833103390086057876907fa00e40c04013832600f4006816902fe025c009845f1ac6061422481d9036d004e0b4817f012e064c0d1803d057e27ac006839f07460e540008031018e06dc0508085069e07340e781b501d600ac151830f01ae02740a3802104b2023c11381d1002605f402a4021836a045c2d885d900aa008402dc02902c2046202ac0bf0c4e01fa018c03d13d6000478280cd1be2061405a8d63084e10ac07d808b01ba038c1c580af0806021c3b48180804300a402c857b0c5200c44ff81788027004c00c805507a20f8c4bc833112d50066617817b1979004e6528181195e0d641ab400f825e00f40ac81850165003606480cb073e0e8c1ca800104f200341358d69053a073c0f280e704ba094c118800f002601bc01e858b01de249c09183fd031607440c085ab015a0694070400d84f20e7c1d1819303ca08940bf80d303aa071c04b800d0596118470d818d0006173c2e5811f087e05b2006c1e502fe025c0c981fb01ae0e8c13c8225038e07540da80d30192032c0ff839f072a00044f582bf007a01740f182f301d604f400c809501d2091c0e8812b004200bc022805b016205ec00640799b962b8a006c00d16b5016e03c81b106e20d645dd404580b622142f58a410cba1bcc5528481018a156c298893a801b3424022800c805f23940f783e3066221a2010c001035a0084017814b83de04042f48626825706040e580c3034207ca061c1eb0219006609e8225038e07540da80d303fe) (q (ReplayFast.packedGroup 4 0x17c09881f5007a00141658235030a37c478281891ce20e54000825d004603dc150808b07f20dfc00b400b8006017c0c48e7103f60034005821b031e00841b589cc8017000c02f81891ce207ec006800b1ce20d8c0318d69086210e40458547001d002e001805f031239c40fd800d019200141ca89eb007a0b1402e80730546035c0ff805f03120cac73881310002079c119836300c608d40ea837d030e06d46b48431087216c4027836d011617640098c050dca0e140058139003201e477c8b6b18160d8460d401982ae05846e58ad280172214552804504ee1974379815502ae2ccc59c8559169211ac00540138032052c01780c2800b0e7c002400f9ce2017c1be800f130e007a002c2bf0006017c7388131072a006c0668185016e004c1d182c302fe063c0c3838b019a02d47828189000208d4002802501fa0c7c0bb843901c5009601285f701e900962d5851f02290016782800104ba00146e9812103de008c0d4812709b60502011c5ab0181006e001805f031239c40fd800d0036086c0c7827f139a041c0dc401b8006017c0c48e7103f6003415f82c31ce2017c119836300c60df46ee8d69086210e46b38ecf0116151c00d801e8043017c0c4818f04fe041c03a401f84660dfc6ee89d501e1004e738805f139a371c2188048801f) (ReplayFast.packedGroup 3 0x39ca006c0030012003410b821f03a6000c168803d059e38ec0678dd7016e05440b481d70452017c1a9400d84f2000c168803d02d204a40678dd7017205fc04b822504a609740068135049217bc152810b023e036c1b3816f07a9003612e80270492042a005c5ad0335001605580d28007001406380031ce2043c008811d009e0d3c0428081057e002c0c7805f0466018c1be8c7101e1002e735816902ea03bc1268e78800b0e7c002800300be04c4000800b03ea00f4006818f139a0e8c15082ca801b0e8c001805f046a04c400581f5007a3c1400281891ce20004165800d01ee0a841fc896502860342006c00b0006))) (q (ReplayFast.packedGroup 2 0xc03680710012358c217829107e1002602b8002800b02a4001c1930006002400281d300210016009817f012e003400180cf000a11740074005800200340098003001205fc04b80cf08920c6405c80b71c760b242388163008e00140ad8595021203dc04581151cc2002c004401380060794004400f8892) (q (ReplayFast.packedGroup 1 0x1c4036829103ea0fec0db40098006046c0f2400580060014052809f17150016004800301aa00140388015025e10bc099811b1ac6007412581688013) (ReplayFast.packedGroup 0 0x326001400180010012002c082800701a9002e004800300d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22191 : (runProg 6 (evenMask 217) (s22191,get4 s22191 0) p22191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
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
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 53] [30] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h48 h70 h72 h76 h82 h84 h86 h88 h94 h100 h104 h106 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u76 (R u72 Z185 72) 76) 100)
  have u6 := (R u70 Z247 70)
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u72 (R u70 Z382 70) 72) 88)
  have u80 := (R u88 (R u72 (R u70 Z393 70) 72) 88)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s22191 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4536,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1395,(R Z6286 u118 118),Z1395,Z1395⟩,⟨(R Z2398 u112 112),(R Z7375 u118 118),(R Z2398 u112 112),(R Z2398 u112 112)⟩,Z3325⟩,⟨⟨(R u65 Z434 65),Z5125,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1659,Z6588,Z1659,Z1659⟩,⟨Z2665,(R Z7612 u104 104),Z2665,Z2665⟩,Z3665⟩,⟨⟨(R u94 (R u70 Z705 70) 94),Z5429,(R u94 (R u70 Z705 70) 94),(R u94 (R u70 Z705 70) 94)⟩,⟨Z1935,(R (R Z6786 u68 68) u104 104),Z1935,Z1935⟩,⟨(R u113 Z2958 113),Z7786,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3874⟩,⟨⟨(R Z1151 u24 24),(R Z5852 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2215 u47 47),Z7101,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u63 Z3128 63),Z4338⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4618,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z1436 76),Z6340,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u49 Z2515 49),Z7413,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3458⟩,⟨⟨(R u76 Z488 76),Z5186,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1737,(R Z6636 u104 104),Z1737,Z1737⟩,⟨(R u113 Z2738 113),Z7663,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3716⟩,⟨⟨(R u79 Z750 79),(R Z5567 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2003 u47 47),(R Z6826 u68 68),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z3004,(R Z7819 u104 104),Z3004,Z3004⟩,Z4144⟩,⟨⟨(R Z1260 u17 17),(R (R Z6004 u68 68) u104 104),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u76 Z2278 76),Z7136,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R Z3201 u30 30),Z4380⟩⟩,⟨⟨⟨Z88,(R Z4662 u106 106),Z88,Z88⟩,⟨(R u94 Z1529 94),Z6446,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2538 113),Z7452,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3560⟩,⟨⟨(R u79 Z555 79),(R Z5241 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u100 Z1847 100),Z6688,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u63 Z2826 63),Z7686,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3765⟩,⟨⟨(R Z940 u17 17),Z5651,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2108,(R (R Z6866 u68 68) u104 104),Z2108,Z2108⟩,⟨(R u127 Z3057 127),(R Z7846 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4196 u84 84)⟩,⟨⟨(R u18 Z1303 18),Z6124,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2343,Z7167,Z2343,Z2343⟩,(R u127 Z3249 127),Z4436⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z5060 u84 84),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6536,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z7486 u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3618⟩,⟨⟨(R u79 Z646 79),(R Z5283 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1894,(R Z6744 u68 68),Z1894,Z1894⟩,⟨(R Z2884 u24 24),Z7755,(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3830⟩,⟨⟨(R u18 Z986 18),(R Z5799 u106 106),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2146,Z7055,Z2146,Z2146⟩,Z3106,(R Z4234 u84 84)⟩,⟨⟨Z1363,(R Z6162 u118 118),Z1363,Z1363⟩,⟨(R u48 Z2360 48),Z7306,(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u63 Z3268 63),Z4484⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4550,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1401,Z6302,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7382 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3352⟩,⟨⟨(R u65 Z446 65),Z5145,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6596 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2672 u36 36),Z7629,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3684⟩,⟨⟨(R u94 Z716 94),Z5530,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1955,(R Z6790 u68 68),Z1955,Z1955⟩,⟨Z2968,(R Z7794 u118 118),Z2968,Z2968⟩,Z3879⟩,⟨⟨(R u88 Z1159 88),(R Z5960 u68 68),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2229,Z7112,Z2229,Z2229⟩,(R u127 Z3153 127),Z4348⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4628,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1469 u30 30),Z6404,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2526 113),(R Z7427 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3489⟩,⟨⟨(R Z510 u106 106),(R Z5222 u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1765,(R (R Z6648 u104 104) u118 118),Z1765,Z1765⟩,⟨(R u113 Z2745 113),(R Z7669 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3733⟩,⟨⟨(R u15 Z761 15),Z5579,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z2027 u71 71) u104 104),(R Z6843 u68 68),(R (R Z2027 u71 71) u104 104),(R (R Z2027 u71 71) u104 104)⟩,⟨(R Z3015 u106 106),(R Z7826 u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z4158⟩,⟨⟨Z1274,(R Z6016 u68 68),Z1274,Z1274⟩,⟨Z2303,(R Z7145 u104 104),Z2303,Z2303⟩,(R u94 Z3213 94),(R Z4396 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4676,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 Z1536 94),Z6460,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2543 49),(R Z7459 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3575⟩,⟨⟨(R u76 Z601 76),(R Z5246 u84 84),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R (R u100 (R Z1866 u68 68) 100) u104 104),Z6700,(R (R u100 (R Z1866 u68 68) 100) u104 104),(R (R u100 (R Z1866 u68 68) 100) u104 104)⟩,⟨(R u127 Z2841 127),Z7737,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3773⟩,⟨⟨(R Z964 u84 84),(R Z5725 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2133 u106 106),(R Z6871 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3071,(R Z7852 u118 118),Z3071,Z3071⟩,(R Z4204 u84 84)⟩,⟨⟨Z1317,Z6136,Z1317,Z1317⟩,⟨Z2348,Z7171,Z2348,Z2348⟩,(R u127 Z3253 127),Z4448⟩⟩,⟨⟨⟨(R u72 (R u70 Z275 70) 72),(R Z5065 u84 84),(R u72 (R u70 Z275 70) 72),(R u72 (R u70 Z275 70) 72)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6548,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),Z7574,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3633⟩,⟨⟨(R u79 Z657 79),(R Z5290 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1918,(R Z6764 u68 68),Z1918,Z1918⟩,⟨Z2912,(R Z7761 u118 118),Z2912,Z2912⟩,Z3847⟩,⟨⟨(R u22 Z1026 22),(R Z5817 u106 106),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z2151,Z7062,Z2151,Z2151⟩,Z3112,(R Z4248 u84 84)⟩,⟨⟨Z1375,Z6234,Z1375,Z1375⟩,⟨(R u48 Z2364 48),Z7338,(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u63 (R u48 Z3272 48) 63),Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4594 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1409,Z6316,Z1409,Z1409⟩,⟨(R u48 Z2472 48),(R Z7390 u118 118),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3359⟩,⟨⟨(R u65 Z452 65),Z5164,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6612,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2685 100),Z7646,(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3691⟩,⟨⟨(R u15 Z728 15),(R Z5552 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6812 u68 68),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2979,(R (R Z7801 u104 104) u118 118),Z2979,Z2979⟩,Z3886⟩,⟨⟨(R u88 (R u72 Z1218 72) 88),(R Z5980 u68 68),(R u88 (R u72 Z1218 72) 88),(R u88 (R u72 Z1218 72) 88)⟩,⟨Z2238,Z7117,Z2238,Z2238⟩,(R u127 Z3164 127),Z4360⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4640,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u94 Z1479 94),Z6420,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2530 113),Z7431,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3498⟩,⟨⟨(R u15 Z530 15),(R (R Z5228 u84 84) u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1788 u36 36),Z6664,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u22 Z2769 22),(R Z7676 u118 118),(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3756⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5601 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u48 Z2038 48),(R (R Z6849 u68 68) u104 104),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u63 Z3024 63),(R (R Z7832 u104 104) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4168⟩,⟨⟨Z1286,(R Z6026 u68 68),Z1286,Z1286⟩,⟨(R Z2318 u47 47),(R Z7155 u104 104),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R Z3224 u118 118),Z4414⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4698,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u94 Z1545 94),Z6472,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2547 49),(R Z7471 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3593⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R Z5261 u84 84) u106 106),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R (R u100 (R Z1870 u68 68) 100) u104 104),(R Z6712 u118 118),(R (R u100 (R Z1870 u68 68) 100) u104 104),(R (R u100 (R Z1870 u68 68) 100) u104 104)⟩,⟨(R u127 Z2850 127),Z7742,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3799⟩,⟨⟨Z969,(R Z5736 u106 106),Z969,Z969⟩,⟨Z2138,(R Z6875 u68 68),Z2138,Z2138⟩,Z3091,(R Z4212 u84 84)⟩,⟨⟨Z1324,Z6146,Z1324,Z1324⟩,⟨(R u48 Z2352 48),Z7297,(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u127 Z3258 127),Z4462⟩⟩,⟨⟨⟨(R u72 (R u70 Z288 70) 72),(R Z5070 u84 84),(R u72 (R u70 Z288 70) 72),(R u72 (R u70 Z288 70) 72)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z6562 u118 118),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2623 113),Z7591,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3641⟩,⟨⟨Z669,(R (R Z5296 u84 84) u106 106),Z669,Z669⟩,⟨Z1923,(R Z6775 u68 68),Z1923,Z1923⟩,⟨(R u113 Z2940 113),Z7767,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3858⟩,⟨⟨(R Z1070 u86 86),Z5825,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2155,Z7069,Z2155,Z2155⟩,Z3117,Z4316⟩,⟨⟨Z1382,Z6256,Z1382,Z1382⟩,⟨Z2368,(R Z7355 u104 104),Z2368,Z2368⟩,(R u127 Z3292 127),Z4518⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4610,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1424,(R Z6324 u104 104),Z1424,Z1424⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z7395 u118 118),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,Z3420⟩,⟨⟨(R Z480 u12 12),(R Z5175 u106 106),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R Z1733 u36 36),(R Z6624 u118 118),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2700,(R Z7650 u118 118),Z2700,Z2700⟩,Z3703⟩,⟨⟨(R u15 Z738 15),Z5560,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1984,(R Z6819 u68 68),Z1984,Z1984⟩,⟨Z2990,(R Z7810 u118 118),Z2990,Z2990⟩,Z4134⟩,⟨⟨Z1236,(R Z5992 u68 68),Z1236,Z1236⟩,⟨Z2245,Z7131,Z2245,Z2245⟩,Z3194,Z4368⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4648,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1490,Z6434,Z1490,Z1490⟩,⟨(R u113 Z2534 113),Z7447,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3536⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5233 u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u100 Z1798 100),Z6676,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u63 Z2814 63),Z7681,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3761⟩,⟨⟨(R u22 (R u18 Z877 18) 22),Z5631,(R u22 (R u18 Z877 18) 22),(R u22 (R u18 Z877 18) 22)⟩,⟨Z2084,(R Z6860 u68 68),Z2084,Z2084⟩,⟨(R u127 Z3049 127),(R Z7840 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4180⟩,⟨⟨(R u18 Z1296 18),Z6112,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2330,Z7160,Z2330,Z2330⟩,(R u63 Z3238 63),Z4424⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),Z4724,(R (R (R Z167 u8 8) u12 12) u36 36),(R (R (R Z167 u8 8) u12 12) u36 36)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z6484,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z7480,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3614⟩,⟨⟨(R u15 Z621 15),(R Z5277 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1885,(R Z6738 u68 68),Z1885,Z1885⟩,⟨Z2860,(R Z7748 u104 104),Z2860,Z2860⟩,Z3823⟩,⟨⟨Z979,Z5790,Z979,Z979⟩,⟨Z2142,(R Z6880 u68 68),Z2142,Z2142⟩,Z3095,(R (R Z4226 u84 84) u106 106)⟩,⟨⟨(R u94 Z1333 94),Z6154,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2356,Z7302,Z2356,Z2356⟩,Z3264,Z4472⟩⟩,⟨⟨⟨(R u1 Z414 1),Z5110,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z6572,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2634 113),Z7601,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3649⟩,⟨⟨(R (R Z695 u6 6) u30 30),(R Z5310 u84 84),(R (R Z695 u6 6) u30 30),(R (R Z695 u6 6) u30 30)⟩,⟨Z1927,(R Z6781 u68 68),Z1927,Z1927⟩,⟨(R u113 Z2952 113),(R Z7776 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3864⟩,⟨⟨Z1075,(R Z5844 u106 106),Z1075,Z1075⟩,⟨Z2191,Z7081,Z2191,Z2191⟩,Z3122,Z4326⟩,⟨⟨Z1390,Z6272,Z1390,Z1390⟩,⟨Z2394,Z7361,Z2394,Z2394⟩,Z3317,(R Z4526 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4542,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1396,(R Z6288 u118 118),Z1396,Z1396⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z7378 u104 104),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3326⟩,⟨⟨(R u65 Z437 65),Z5140,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6592,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2668 u36 36),Z7622,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3670⟩,⟨⟨(R u70 Z706 70),Z5510,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1936,(R Z6787 u68 68),Z1936,Z1936⟩,⟨Z2961,(R Z7789 u118 118),Z2961,Z2961⟩,Z3875⟩,⟨⟨(R Z1153 u24 24),Z5854,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2217,Z7106,Z2217,Z2217⟩,(R u63 Z3140 63),Z4340⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4620,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z1439 76),(R Z6342 u118 118),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2518 49),Z7420,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3460⟩,⟨⟨(R u76 Z496 76),Z5192,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u100 Z1750 100),(R Z6640 u104 104),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2739 113),(R Z7665 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3718⟩,⟨⟨(R u79 Z752 79),(R Z5569 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2015,(R (R Z6827 u68 68) u118 118),Z2015,Z2015⟩,⟨Z3009,(R (R Z7821 u104 104) u118 118),Z3009,Z3009⟩,Z4146⟩,⟨⟨(R Z1261 u17 17),(R Z6006 u68 68),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z7139,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,(R Z3202 u30 30),Z4388⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4664 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 Z1530 94),Z6448,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2540 113),Z7453,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3561⟩,⟨⟨(R u79 Z556 79),(R Z5242 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u100 Z1852 100),Z6692,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u127 Z2834 127),(R Z7687 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3767⟩,⟨⟨(R Z941 u17 17),Z5717,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2121,(R (R (R Z6867 u68 68) u104 104) u118 118),Z2121,Z2121⟩,⟨(R u127 Z3062 127),(R Z7848 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4198 u84 84)⟩,⟨⟨(R u18 Z1308 18),Z6130,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2344,(R Z7168 u118 118),Z2344,Z2344⟩,(R u127 Z3250 127),Z4440⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5061 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6540,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,Z7487,Z2594,Z2594⟩,Z3619⟩,⟨⟨(R u79 Z647 79),(R Z5284 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1896,(R Z6745 u68 68),Z1896,Z1896⟩,⟨(R u88 Z2892 88),Z7756,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3831⟩,⟨⟨Z990,(R Z5801 u106 106),Z990,Z990⟩,⟨Z2147,Z7058,Z2147,Z2147⟩,Z3107,(R Z4236 u84 84)⟩,⟨⟨Z1364,(R Z6164 u118 118),Z1364,Z1364⟩,⟨(R u48 Z2361 48),(R Z7330 u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u63 Z3269 63),(R Z4488 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4552,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1403,Z6310,Z1403,Z1403⟩,⟨(R u48 Z2465 48),Z7385,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3353⟩,⟨⟨(R u65 Z447 65),Z5146,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6600,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2673 u36 36),(R Z7630 u118 118),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3686⟩,⟨⟨(R u94 (R u70 Z717 70) 94),(R Z5535 u106 106),(R u94 (R u70 Z717 70) 94),(R u94 (R u70 Z717 70) 94)⟩,⟨(R u70 Z1957 70),(R (R Z6791 u68 68) u118 118),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2976,(R Z7796 u118 118),Z2976,Z2976⟩,Z3880⟩,⟨⟨(R u88 Z1162 88),(R Z5968 u68 68),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2230,Z7113,Z2230,Z2230⟩,(R u127 Z3154 127),Z4350⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4630,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1470 u30 30),Z6410,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2527 113),Z7428,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3493⟩,⟨⟨Z512,(R Z5223 u84 84),Z512,Z512⟩,⟨Z1782,(R Z6652 u104 104),Z1782,Z1782⟩,⟨(R Z2750 u118 118),(R Z7670 u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3735⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5584,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R (R Z2028 u71 71) u104 104),(R Z6844 u68 68),(R (R Z2028 u71 71) u104 104),(R (R Z2028 u71 71) u104 104)⟩,⟨(R Z3016 u106 106),(R (R Z7828 u104 104) u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z4160⟩,⟨⟨Z1282,(R Z6020 u68 68),Z1282,Z1282⟩,⟨Z2304,Z7146,Z2304,Z2304⟩,(R u94 Z3216 94),Z4400⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4684,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u94 Z1538 94),Z6464,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u49 Z2544 49),Z7465,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3578⟩,⟨⟨(R u76 Z607 76),(R (R Z5251 u84 84) u106 106),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u104 104),(R Z6704 u118 118),(R (R u100 (R Z1867 u68 68) 100) u104 104),(R (R u100 (R Z1867 u68 68) 100) u104 104)⟩,⟨(R u127 Z2846 127),(R Z7739 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3774⟩,⟨⟨(R Z965 u84 84),(R Z5732 u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2134 u106 106),(R (R Z6872 u68 68) u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3085,(R Z4206 u84 84)⟩,⟨⟨Z1318,Z6138,Z1318,Z1318⟩,⟨(R u48 Z2349 48),(R Z7172 u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u127 Z3254 127),Z4450⟩⟩,⟨⟨⟨(R u72 (R u70 Z277 70) 72),(R (R Z5066 u84 84) u106 106),(R u72 (R u70 Z277 70) 72),(R u72 (R u70 Z277 70) 72)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6552,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),Z7575,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3635⟩,⟨⟨(R u79 Z658 79),(R (R Z5292 u84 84) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1919,(R Z6767 u68 68),Z1919,Z1919⟩,⟨(R u49 Z2920 49),(R Z7764 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3848⟩,⟨⟨(R u22 Z1027 22),(R Z5818 u106 106),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2152,Z7065,Z2152,Z2152⟩,Z3113,(R Z4250 u84 84)⟩,⟨⟨Z1376,Z6236,Z1376,Z1376⟩,⟨Z2365,Z7339,Z2365,Z2365⟩,(R u63 Z3273 63),Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4596 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1412,Z6318,Z1412,Z1412⟩,⟨(R u48 (R Z2475 u47 47) 48),Z7392,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,Z3412⟩,⟨⟨Z459,Z5167,Z459,Z459⟩,⟨Z1712,Z6616,Z1712,Z1712⟩,⟨(R u100 Z2687 100),Z7647,(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3696⟩,⟨⟨(R u15 Z729 15),Z5554,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1977,(R Z6814 u68 68),Z1977,Z1977⟩,⟨Z2981,(R Z7802 u104 104),Z2981,Z2981⟩,(R Z4122 u84 84)⟩,⟨⟨(R u88 (R u72 Z1228 72) 88),(R Z5982 u68 68),(R u88 (R u72 Z1228 72) 88),(R u88 (R u72 Z1228 72) 88)⟩,⟨Z2241,Z7128,Z2241,Z2241⟩,(R u127 Z3165 127),Z4362⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4642,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u94 Z1481 94),(R Z6424 u104 104),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2531 113),Z7444,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3512⟩,⟨⟨(R u15 Z531 15),(R Z5229 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1789 u36 36),(R Z6668 u118 118),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u22 Z2773 22),Z7677,(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3758⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5606,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u48 Z2044 48),(R Z6853 u68 68),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u63 Z3025 63),(R Z7835 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4170⟩,⟨⟨Z1287,(R Z6028 u68 68),Z1287,Z1287⟩,⟨(R Z2319 u47 47),(R (R Z7156 u104 104) u118 118),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u63 Z3232 63),Z4416⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z4700,(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨(R u94 (R Z1547 u86 86) 94),Z6474,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z7472 u104 104) u118 118),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3595⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u80 80),(R Z5265 u84 84),(R (R u76 (R Z616 u68 68) 76) u80 80),(R (R u76 (R Z616 u68 68) 76) u80 80)⟩,⟨Z1871,(R Z6732 u68 68),Z1871,Z1871⟩,⟨(R u127 Z2852 127),Z7744,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3800⟩,⟨⟨(R u18 Z972 18),Z5744,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2139,(R (R Z6876 u68 68) u118 118),Z2139,Z2139⟩,Z3092,(R Z4218 u84 84)⟩,⟨⟨(R u94 Z1326 94),Z6148,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2353,Z7298,Z2353,Z2353⟩,(R u127 Z3260 127),Z4466⟩⟩,⟨⟨⟨(R (R u70 Z298 70) u86 86),(R Z5071 u84 84),(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,⟨(R Z1629 u30 30),(R Z6564 u118 118),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2624 113),Z7593,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3642⟩,⟨⟨Z671,(R (R Z5297 u84 84) u106 106),Z671,Z671⟩,⟨Z1924,(R Z6776 u68 68),Z1924,Z1924⟩,⟨(R u113 Z2943 113),(R Z7768 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3860⟩,⟨⟨(R Z1071 u86 86),Z5829,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2156,Z7072,Z2156,Z2156⟩,Z3118,Z4318⟩,⟨⟨Z1383,Z6260,Z1383,Z1383⟩,⟨Z2382,Z7356,Z2382,Z2382⟩,(R u127 Z3295 127),Z4520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4612,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z1426 76),Z6334,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u48 (R Z2479 u47 47) 48),Z7396,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,Z3451⟩,⟨⟨(R Z481 u12 12),(R Z5176 u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1734 u36 36),Z6626,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2706 49),Z7651,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3704⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z5561,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1989,(R (R Z6822 u68 68) u104 104),Z1989,Z1989⟩,⟨Z2991,Z7814,Z2991,Z2991⟩,Z4136⟩,⟨⟨Z1239,(R Z5996 u68 68),Z1239,Z1239⟩,⟨(R u48 Z2248 48),Z7133,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3198,Z4372⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4652 u106 106),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1493,Z6436,Z1493,Z1493⟩,⟨(R u113 Z2535 113),Z7449,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3542⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5236 u84 84),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u100 Z1800 100),Z6680,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 Z2815 63),Z7682,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3762⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R Z5632 u106 106),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z2086,(R (R Z6861 u68 68) u118 118),Z2086,Z2086⟩,⟨(R u127 Z3050 127),Z7841,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4184⟩,⟨⟨(R u18 Z1297 18),Z6118,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2338,(R Z7161 u118 118),Z2338,Z2338⟩,(R u63 Z3241 63),Z4426⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4726,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z6486 u118 118),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u113 Z2569 113),Z7482,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3615⟩,⟨⟨(R u15 Z622 15),(R (R Z5278 u84 84) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1887,(R Z6740 u68 68),Z1887,Z1887⟩,⟨Z2871,(R Z7750 u104 104),Z2871,Z2871⟩,Z3826⟩,⟨⟨Z980,Z5793,Z980,Z980⟩,⟨Z2143,(R (R Z6881 u68 68) u118 118),Z2143,Z2143⟩,Z3096,(R (R Z4228 u84 84) u106 106)⟩,⟨⟨(R Z1338 u82 82),Z6156,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2357,Z7303,Z2357,Z2357⟩,(R u63 Z3265 63),Z4478⟩⟩,⟨⟨⟨(R u1 Z415 1),Z5113,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1645 94),(R Z6576 u104 104),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2636 113),(R Z7603 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3651⟩,⟨⟨(R (R Z696 u6 6) u30 30),(R Z5311 u84 84),(R (R Z696 u6 6) u30 30),(R (R Z696 u6 6) u30 30)⟩,⟨Z1929,(R Z6783 u68 68),Z1929,Z1929⟩,⟨(R u113 Z2953 113),(R (R Z7780 u104 104) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3866⟩,⟨⟨(R u22 (R u18 Z1083 18) 22),(R Z5845 u106 106),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨(R Z2210 u47 47),Z7097,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3123,Z4328⟩,⟨⟨Z1392,Z6276,Z1392,Z1392⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z7363 u104 104),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3318,(R Z4528 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4544,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1398,Z6292,Z1398,Z1398⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7380 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3327⟩,⟨⟨(R u65 Z440 65),(R Z5141 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6593 u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2670 u36 36),Z7627,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3680⟩,⟨⟨(R u94 (R u70 Z714 70) 94),(R Z5514 u106 106),(R u94 (R u70 Z714 70) 94),(R u94 (R u70 Z714 70) 94)⟩,⟨Z1938,(R Z6788 u68 68),Z1938,Z1938⟩,⟨Z2965,(R Z7792 u118 118),Z2965,Z2965⟩,Z3876⟩,⟨⟨(R Z1154 u24 24),Z5872,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2224,Z7108,Z2224,Z2224⟩,(R u127 Z3151 127),(R Z4342 u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4622 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1442 u84 84),Z6346,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z7422,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3465⟩,⟨⟨(R u76 Z497 76),(R Z5213 u84 84),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u100 Z1754 100),(R Z6644 u104 104),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2743 113),(R Z7667 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3719⟩,⟨⟨(R u79 Z753 79),(R Z5570 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2024 u104 104),(R (R Z6841 u68 68) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3012 u106 106),(R Z7822 u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z4148⟩,⟨⟨Z1262,(R Z6008 u68 68),Z1262,Z1262⟩,⟨Z2295,(R Z7143 u118 118),Z2295,Z2295⟩,(R Z3203 u30 30),Z4390⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4668 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 Z1532 94),Z6454,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2541,(R Z7454 u104 104),Z2541,Z2541⟩,Z3563⟩,⟨⟨(R u79 Z557 79),(R Z5244 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u100 Z1858 100),(R Z6694 u118 118),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u127 Z2837 127),(R Z7734 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3769⟩,⟨⟨Z960,(R Z5718 u106 106),Z960,Z960⟩,⟨(R Z2130 u106 106),(R (R Z6868 u68 68) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3063 127),(R Z7849 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4200 u84 84)⟩,⟨⟨(R Z1311 u30 30),Z6132,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2345,Z7169,Z2345,Z2345⟩,(R u127 Z3251 127),(R Z4444 u106 106)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5062 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6544 u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2596 49),(R Z7571 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3620⟩,⟨⟨(R u79 Z648 79),(R (R Z5285 u84 84) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1899,(R (R Z6746 u68 68) u118 118),Z1899,Z1899⟩,⟨(R u88 Z2903 88),(R Z7757 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3832⟩,⟨⟨(R Z995 u24 24),Z5804,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2149,Z7059,Z2149,Z2149⟩,Z3110,(R Z4242 u84 84)⟩,⟨⟨Z1366,Z6166,Z1366,Z1366⟩,⟨(R u48 Z2362 48),Z7333,(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u63 (R u48 Z3270 48) 63),Z4490⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4590,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z1405,Z6312,Z1405,Z1405⟩,⟨(R u48 Z2468 48),(R Z7386 u118 118),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3355⟩,⟨⟨(R u65 Z449 65),(R Z5158 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6604 u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2679 100),Z7644,(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3689⟩,⟨⟨(R u15 Z726 15),Z5540,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u70 Z1959 70),(R Z6792 u68 68),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2977,(R Z7797 u104 104),Z2977,Z2977⟩,Z3881⟩,⟨⟨(R Z1181 u71 71),(R Z5970 u68 68),(R Z1181 u71 71),(R Z1181 u71 71)⟩,⟨Z2235,Z7114,Z2235,Z2235⟩,(R u127 Z3162 127),Z4352⟩⟩,⟨⟨⟨Z35,Z4632,Z35,Z35⟩,⟨(R Z1471 u30 30),Z6412,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2528 113),Z7429,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3495⟩,⟨⟨(R u15 Z524 15),(R Z5224 u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1783,Z6656,Z1783,Z1783⟩,⟨Z2767,(R (R Z7671 u104 104) u118 118),Z2767,Z2767⟩,Z3738⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5586,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u48 Z2032 48),(R (R Z6846 u68 68) u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3017 u106 106),(R Z7829 u104 104),(R Z3017 u106 106),(R Z3017 u106 106)⟩,(R Z4162 u106 106)⟩,⟨⟨Z1283,(R (R Z6022 u68 68) u118 118),Z1283,Z1283⟩,⟨Z2312,Z7151,Z2312,Z2312⟩,(R u94 Z3219 94),Z4402⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4690,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 Z1539 94),(R Z6468 u104 104),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z7466 u118 118),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3579⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u80 80),(R Z5253 u84 84),(R (R u76 (R Z612 u68 68) 76) u80 80),(R (R u76 (R Z612 u68 68) 76) u80 80)⟩,⟨(R u100 (R Z1868 u68 68) 100),Z6708,(R u100 (R Z1868 u68 68) 100),(R u100 (R Z1868 u68 68) 100)⟩,⟨(R u127 Z2847 127),Z7740,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3793⟩,⟨⟨(R Z966 u84 84),(R Z5733 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2135,(R Z6873 u68 68),Z2135,Z2135⟩,Z3086,(R Z4208 u84 84)⟩,⟨⟨(R u94 Z1320 94),Z6140,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u48 Z2350 48),Z7294,(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u127 Z3255 127),Z4452⟩⟩,⟨⟨⟨(R u72 (R u70 Z284 70) 72),(R Z5067 u84 84),(R u72 (R u70 Z284 70) 72),(R u72 (R u70 Z284 70) 72)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6556,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2621 113),(R Z7576 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3637⟩,⟨⟨(R u79 Z659 79),(R (R Z5293 u84 84) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1920,(R (R Z6772 u68 68) u104 104),Z1920,Z1920⟩,⟨(R u49 Z2921 49),Z7765,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3849⟩,⟨⟨Z1063,(R Z5822 u106 106),Z1063,Z1063⟩,⟨Z2153,(R Z7066 u118 118),Z2153,Z2153⟩,Z3115,(R Z4252 u84 84)⟩,⟨⟨Z1377,Z6244,Z1377,Z1377⟩,⟨Z2366,Z7340,Z2366,Z2366⟩,(R u63 (R u48 Z3274 48) 63),Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4600,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1421,Z6320,Z1421,Z1421⟩,⟨(R u48 (R Z2476 u47 47) 48),(R Z7393 u118 118),(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,Z3417⟩,⟨⟨Z469,(R Z5172 u106 106),Z469,Z469⟩,⟨Z1729,Z6620,Z1729,Z1729⟩,⟨(R u100 Z2690 100),Z7648,(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3697⟩,⟨⟨(R u15 Z731 15),Z5557,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1978,(R (R Z6816 u68 68) u118 118),Z1978,Z1978⟩,⟨Z2984,Z7804,Z2984,Z2984⟩,Z4130⟩,⟨⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5984 u68 68),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2242,Z7129,Z2242,Z2242⟩,(R u127 Z3166 127),Z4364⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4644,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u94 Z1482 94),Z6428,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2532 113),Z7445,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3515⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5230 u84 84),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u100 Z1796 100),Z6670,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2774,Z7679,Z2774,Z2774⟩,Z3759⟩,⟨⟨(R u22 (R u18 Z875 18) 22),Z5623,(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨(R (R Z2053 u8 8) u36 36),(R (R Z6854 u68 68) u118 118),(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨(R u63 Z3037 63),(R Z7838 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4172⟩,⟨⟨Z1288,Z6108,Z1288,Z1288⟩,⟨Z2326,(R Z7157 u104 104),Z2326,Z2326⟩,(R u63 Z3233 63),Z4420⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4704,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u94 (R Z1548 u86 86) 94),Z6476,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u49 Z2549 49),(R Z7473 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3596⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u80 80),(R Z5266 u84 84),(R (R u76 (R Z617 u68 68) 76) u80 80),(R (R u76 (R Z617 u68 68) 76) u80 80)⟩,⟨Z1873,(R Z6733 u68 68),Z1873,Z1873⟩,⟨Z2855,(R Z7746 u118 118),Z2855,Z2855⟩,Z3811⟩,⟨⟨(R u18 Z973 18),Z5750,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2140,(R Z6878 u68 68),Z2140,Z2140⟩,Z3093,(R Z4222 u84 84)⟩,⟨⟨(R u94 Z1327 94),Z6150,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2354,Z7299,Z2354,Z2354⟩,(R u127 Z3261 127),Z4468⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z5072 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1630 u24 24) u30 30),Z6566,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2632 113),(R Z7595 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3644⟩,⟨⟨(R Z693 u6 6),(R Z5301 u84 84),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1925,(R (R Z6777 u68 68) u118 118),Z1925,Z1925⟩,⟨(R u113 Z2946 113),(R Z7769 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3861⟩,⟨⟨(R Z1072 u86 86),(R Z5838 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2158,(R Z7075 u104 104),Z2158,Z2158⟩,Z3120,Z4320⟩,⟨⟨Z1388,Z6264,Z1388,Z1388⟩,⟨Z2383,Z7357,Z2383,Z2383⟩,(R u127 Z3297 127),Z4522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4614,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z1430 76),Z6336,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2509 49),(R Z7397 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3452⟩,⟨⟨(R Z483 u12 12),(R Z5177 u106 106),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1735 u36 36),Z6628,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2707 49),(R Z7658 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3706⟩,⟨⟨(R u79 Z747 79),Z5564,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1990,(R Z6824 u68 68),Z1990,Z1990⟩,⟨Z2992,(R Z7815 u118 118),Z2992,Z2992⟩,Z4138⟩,⟨⟨(R Z1257 u17 17),(R Z6000 u68 68),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R u48 Z2254 48),Z7134,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3199 u30 30),Z4376⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4654 u106 106),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1499,Z6440,Z1499,Z1499⟩,⟨(R u113 Z2536 113),Z7450,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3553⟩,⟨⟨(R u79 Z550 79),(R Z5238 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1817,(R Z6684 u118 118),Z1817,Z1817⟩,⟨(R u63 Z2820 63),(R Z7683 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3763⟩,⟨⟨Z917,(R Z5635 u106 106),Z917,Z917⟩,⟨Z2095,(R (R Z6863 u68 68) u104 104),Z2095,Z2095⟩,⟨(R u127 Z3051 127),(R Z7842 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4188⟩,⟨⟨Z1298,Z6120,Z1298,Z1298⟩,⟨Z2341,Z7162,Z2341,Z2341⟩,(R u63 (R Z3247 u47 47) 63),Z4428⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z4730,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u94 (R Z1552 u86 86) 94),(R Z6488 u118 118),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R u113 Z2570 113),Z7483,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3616⟩,⟨⟨(R u15 Z634 15),(R Z5280 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1891,(R (R Z6741 u68 68) u104 104),Z1891,Z1891⟩,⟨(R Z2881 u24 24),(R (R Z7752 u104 104) u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3827⟩,⟨⟨(R u18 Z984 18),Z5794,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2144,(R (R Z6883 u68 68) u118 118),Z2144,Z2144⟩,Z3097,(R Z4230 u84 84)⟩,⟨⟨Z1341,Z6158,Z1341,Z1341⟩,⟨Z2358,Z7304,Z2358,Z2358⟩,(R u63 Z3266 63),Z4480⟩⟩,⟨⟨⟨(R u1 Z420 1),Z5116,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z6580,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2647,Z7604,Z2647,Z2647⟩,Z3661⟩,⟨⟨(R (R Z697 u6 6) u30 30),(R Z5312 u84 84),(R (R Z697 u6 6) u30 30),(R (R Z697 u6 6) u30 30)⟩,⟨Z1930,(R Z6784 u68 68),Z1930,Z1930⟩,⟨(R u113 Z2955 113),(R Z7781 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3868⟩,⟨⟨(R (R (R u22 (R Z1100 u6 6) 22) u24 24) u30 30),(R Z5846 u106 106),(R (R (R u22 (R Z1100 u6 6) 22) u24 24) u30 30),(R (R (R u22 (R Z1100 u6 6) 22) u24 24) u30 30)⟩,⟨(R Z2212 u47 47),Z7098,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3124,Z4334⟩,⟨⟨Z1393,Z6280,Z1393,Z1393⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z7368 u118 118),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3320,Z4532⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4548,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1399,Z6298,Z1399,Z1399⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7381 u104 104) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3351⟩,⟨⟨(R u65 Z441 65),Z5143,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6594 u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2671 u36 36),(R Z7628 u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3682⟩,⟨⟨(R u70 Z715 70),Z5519,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1941,(R Z6789 u68 68),Z1941,Z1941⟩,⟨Z2966,Z7793,Z2966,Z2966⟩,Z3878⟩,⟨⟨(R u88 Z1156 88),(R Z5958 u68 68),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2225,(R Z7111 u104 104),Z2225,Z2225⟩,(R u127 Z3152 127),(R Z4344 u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4624 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1447,Z6348,Z1447,Z1447⟩,⟨(R u113 Z2525 113),Z7424,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3488⟩,⟨⟨(R u76 Z499 76),(R (R Z5215 u84 84) u106 106),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1763 u106 106),(R (R Z6646 u104 104) u118 118),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2744 113),(R Z7668 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3722⟩,⟨⟨(R (R u79 (R Z757 u71 71) 79) u80 80),Z5575,(R (R u79 (R Z757 u71 71) 79) u80 80),(R (R u79 (R Z757 u71 71) 79) u80 80)⟩,⟨(R (R Z2025 u71 71) u104 104),(R Z6842 u68 68),(R (R Z2025 u71 71) u104 104),(R (R Z2025 u71 71) u104 104)⟩,⟨(R Z3014 u106 106),(R (R Z7825 u104 104) u118 118),(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z4156⟩,⟨⟨Z1267,(R Z6012 u68 68),Z1267,Z1267⟩,⟨Z2300,Z7144,Z2300,Z2300⟩,(R u94 Z3210 94),Z4392⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4672 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u94 Z1533 94),Z6456,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u49 Z2542 49),Z7458,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3572⟩,⟨⟨(R u76 Z595 76),(R Z5245 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R u100 Z1865 100) u104 104),(R Z6696 u118 118),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u127 Z2840 127),Z7735,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3771⟩,⟨⟨Z962,Z5723,Z962,Z962⟩,⟨(R Z2131 u106 106),(R Z6870 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3068,(R Z7851 u118 118),Z3068,Z3068⟩,(R Z4202 u84 84)⟩,⟨⟨(R u94 Z1315 94),Z6134,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2347,(R Z7170 u118 118),Z2347,Z2347⟩,(R u127 Z3252 127),Z4446⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5064 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6546,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2597 49),Z7573,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3632⟩,⟨⟨(R u79 Z656 79),(R Z5289 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1905,(R Z6747 u68 68),Z1905,Z1905⟩,⟨(R (R Z2906 u104 104) u118 118),Z7758,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3842⟩,⟨⟨(R u22 Z1025 22),Z5810,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2150,Z7060,Z2150,Z2150⟩,Z3111,(R Z4246 u84 84)⟩,⟨⟨Z1369,Z6168,Z1369,Z1369⟩,⟨(R u48 Z2363 48),(R Z7336 u104 104),(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u63 Z3271 63),Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4592,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1407,Z6314,Z1407,Z1407⟩,⟨(R u48 Z2469 48),Z7387,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3357⟩,⟨⟨(R u65 Z450 65),Z5160,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6608,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2681 100),(R Z7645 u104 104),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3690⟩,⟨⟨(R u15 Z727 15),Z5551,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u70 Z1968 70),(R (R Z6811 u68 68) u104 104),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2978,(R Z7799 u104 104),Z2978,Z2978⟩,Z3885⟩,⟨⟨(R u88 (R u72 Z1216 72) 88),(R Z5972 u68 68),(R u88 (R u72 Z1216 72) 88),(R u88 (R u72 Z1216 72) 88)⟩,⟨Z2237,Z7115,Z2237,Z2237⟩,(R u127 Z3163 127),Z4358⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4638,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u94 Z1478 94),Z6416,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2529 113),Z7430,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3496⟩,⟨⟨(R u15 Z525 15),(R Z5226 u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1787 u36 36),Z6660,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u22 Z2768 22),(R Z7672 u104 104),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3739⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5599,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2033,(R Z6847 u68 68),Z2033,Z2033⟩,⟨Z3018,(R (R Z7830 u104 104) u118 118),Z3018,Z3018⟩,(R Z4164 u106 106)⟩,⟨⟨Z1285,(R (R Z6024 u68 68) u118 118),Z1285,Z1285⟩,⟨(R Z2317 u47 47),(R Z7152 u104 104),(R Z2317 u47 47),(R Z2317 u47 47)⟩,(R u94 Z3222 94),Z4404⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z4692,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u94 Z1542 94),Z6470,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2546 49),(R Z7470 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3589⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u80 80),(R Z5259 u84 84),(R (R u76 (R Z613 u68 68) 76) u80 80),(R (R u76 (R Z613 u68 68) 76) u80 80)⟩,⟨(R (R u100 (R Z1869 u68 68) 100) u104 104),(R Z6710 u118 118),(R (R u100 (R Z1869 u68 68) 100) u104 104),(R (R u100 (R Z1869 u68 68) 100) u104 104)⟩,⟨(R u127 Z2849 127),(R Z7741 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3794⟩,⟨⟨(R Z967 u84 84),(R Z5735 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2137,(R Z6874 u68 68),Z2137,Z2137⟩,Z3087,(R Z4210 u84 84)⟩,⟨⟨(R u94 Z1321 94),(R Z6144 u104 104),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u48 Z2351 48),Z7295,(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u127 Z3257 127),Z4460⟩⟩,⟨⟨⟨(R u72 (R u70 Z286 70) 72),(R Z5068 u84 84),(R u72 (R u70 Z286 70) 72),(R u72 (R u70 Z286 70) 72)⟩,⟨Z1606,Z6560,Z1606,Z1606⟩,⟨(R u113 Z2622 113),(R Z7590 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3639⟩,⟨⟨(R u79 Z660 79),(R (R Z5295 u84 84) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1922,(R Z6774 u68 68),Z1922,Z1922⟩,⟨(R u49 Z2932 49),(R Z7766 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3854⟩,⟨⟨Z1064,Z5823,Z1064,Z1064⟩,⟨Z2154,Z7067,Z2154,Z2154⟩,Z3116,Z4314⟩,⟨⟨Z1381,Z6248,Z1381,Z1381⟩,⟨Z2367,(R Z7341 u118 118),Z2367,Z2367⟩,(R u127 Z3291 127),Z4512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4604,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z1423 76),(R Z6322 u104 104),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z7394,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3418⟩,⟨⟨Z478,(R Z5173 u106 106),Z478,Z478⟩,⟨Z1730,(R Z6622 u118 118),Z1730,Z1730⟩,⟨(R Z2695 u84 84),Z7649,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3701⟩,⟨⟨(R u15 Z732 15),(R Z5559 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1981,(R Z6817 u68 68),Z1981,Z1981⟩,⟨Z2989,Z7807,Z2989,Z2989⟩,Z4132⟩,⟨⟨Z1235,(R Z5990 u68 68),Z1235,Z1235⟩,⟨(R u48 Z2243 48),(R Z7130 u104 104),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3177,Z4366⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4646,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u94 Z1483 94),Z6432,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2533 113),(R Z7446 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3528⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5232 u84 84),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u100 Z1797 100),Z6672,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2806,(R Z7680 u118 118),Z2806,Z2806⟩,Z3760⟩,⟨⟨(R u22 (R u18 Z876 18) 22),(R Z5625 u106 106),(R u22 (R u18 Z876 18) 22),(R u22 (R u18 Z876 18) 22)⟩,⟨Z2083,(R (R Z6856 u68 68) u104 104),Z2083,Z2083⟩,⟨(R u127 Z3045 127),Z7839,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4178⟩,⟨⟨(R u18 Z1290 18),Z6110,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2329,Z7159,Z2329,Z2329⟩,(R u63 Z3237 63),Z4422⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4708,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u94 Z1549 94),Z6480,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7478,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3613⟩,⟨⟨Z618,(R Z5267 u84 84),Z618,Z618⟩,⟨Z1875,(R Z6735 u68 68),Z1875,Z1875⟩,⟨Z2859,Z7747,Z2859,Z2859⟩,Z3813⟩,⟨⟨(R u18 Z974 18),(R Z5789 u106 106),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2141,(R (R Z6879 u68 68) u118 118),Z2141,Z2141⟩,Z3094,(R Z4224 u84 84)⟩,⟨⟨Z1330,Z6152,Z1330,Z1330⟩,⟨Z2355,(R Z7300 u104 104),Z2355,Z2355⟩,(R u127 Z3263 127),Z4470⟩⟩,⟨⟨⟨Z406,(R Z5108 u106 106),Z406,Z406⟩,⟨(R Z1631 u24 24),Z6568,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2633 113),Z7596,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3645⟩,⟨⟨(R Z694 u30 30),(R Z5304 u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1926,(R Z6780 u68 68),Z1926,Z1926⟩,⟨(R u113 Z2947 113),(R Z7774 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3862⟩,⟨⟨(R Z1074 u86 86),(R Z5840 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2189,Z7079,Z2189,Z2189⟩,Z3121,Z4322⟩,⟨⟨Z1389,(R Z6268 u104 104),Z1389,Z1389⟩,⟨Z2384,(R Z7360 u118 118),Z2384,Z2384⟩,(R Z3316 u112 112),Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4616,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z1432 76),Z6338,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u49 Z2514 49),Z7411,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3456⟩,⟨⟨(R u76 Z486 76),Z5184,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1736 u36 36),(R Z6632 u104 104),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2719 49),(R Z7660 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3710⟩,⟨⟨(R u79 Z749 79),(R Z5566 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2001 u47 47),(R Z6825 u68 68),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2998,(R Z7817 u118 118),Z2998,Z2998⟩,Z4140⟩,⟨⟨(R Z1259 u17 17),(R (R Z6002 u68 68) u104 104),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z7135 u118 118),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,(R Z3200 u30 30),Z4378⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4656 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u94 Z1527 94),(R Z6442 u118 118),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u113 Z2537 113),(R Z7451 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3559⟩,⟨⟨(R u79 Z551 79),(R (R Z5240 u84 84) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u100 Z1846 100),Z6686,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u63 Z2823 63),(R Z7685 u118 118),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3764⟩,⟨⟨Z922,(R Z5636 u106 106),Z922,Z922⟩,⟨Z2096,(R (R Z6864 u68 68) u104 104),Z2096,Z2096⟩,⟨(R u127 Z3056 127),(R Z7844 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4194 u84 84)⟩,⟨⟨(R u18 Z1302 18),Z6122,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2342,(R Z7165 u118 118),Z2342,Z2342⟩,(R u127 Z3248 127),Z4434⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z4732,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6492,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2575 113),Z7485,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3617⟩,⟨⟨(R u79 Z645 79),(R Z5282 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1892,(R Z6742 u68 68),Z1892,Z1892⟩,⟨(R Z2883 u24 24),(R Z7753 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3829⟩,⟨⟨(R u18 Z985 18),(R Z5797 u106 106),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2145,Z7053,Z2145,Z2145⟩,Z3101,(R Z4232 u84 84)⟩,⟨⟨Z1343,Z6160,Z1343,Z1343⟩,⟨(R u48 Z2359 48),(R Z7305 u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u63 (R u48 Z3267 48) 63),Z4482⟩⟩,⟨⟨⟨(R u1 Z426 1),(R Z5120 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u88 Z1650 88),Z6584,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2656,(R Z7610 u118 118),Z2656,Z2656⟩,Z3663⟩,⟨⟨(R u70 Z702 70),(R Z5424 u106 106),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1932,(R Z6785 u68 68),Z1932,Z1932⟩,⟨(R u113 Z2956 113),Z7783,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3873⟩,⟨⟨Z1129,(R Z5851 u106 106),Z1129,Z1129⟩,⟨(R Z2214 u47 47),(R Z7100 u104 104),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u63 Z3127 63),Z4336⟩,⟨⟨Z1394,Z6284,Z1394,Z1394⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z7370 u104 104),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3324,Z4534⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22191 ok22191)
