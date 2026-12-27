import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s31937 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359103) (lf 57349) (lf 57349)) (node (lf 88859811120682653817520134) (lf 1135002771930906670) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 981897982089117834) (lf 108858027245638) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007157) (lf 891820483057057828) (lf 2007157) (lf 2007157))) (node (node (lf 92368171745412) (lf 16107724912) (lf 92368171745412) (lf 92368171745412)) (node (lf 26941055131685) (lf 117661569302606) (lf 26941055131685) (lf 26941055131685)) (node (lf 16443416773) (lf 7231871349203642138632) (lf 16443416773) (lf 16443416773)) (node (lf 114852675792889672121417788) (lf 882798992701292586) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161191059) (lf 116553870278680) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286613) (lf 891817739512496148) (lf 33538930286613) (lf 33538930286613)) (node (lf 12987084341976450695200) (lf 945837291111481364) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3522841) (lf 7305793456577180106802) (lf 3522841) (lf 3522841))) (node (node (lf 51131384569877) (lf 102265856147496) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810925) (lf 105015977410608) (lf 68723570810925) (lf 68723570810925)) (node (lf 15638257833) (lf 9002902902068126203924) (lf 15638257833) (lf 15638257833)) (node (lf 3490127) (lf 8560199085085080240196) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1335435) (lf 878296495806578716) (lf 1335435) (lf 1335435)) (node (lf 31338833174565) (lf 954863182198259764) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893197967) (lf 1044950575089516626) (lf 13893197967) (lf 13893197967)) (node (lf 7986798647) (lf 115454895603748) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537279627) (lf 783705504831881232) (lf 10537279627) (lf 10537279627)) (node (lf 91277957943850287122169870) (lf 963886874261880904) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761493) (lf 6789203534629336137736) (lf 1761493) (lf 1761493)) (node (lf 974959) (lf 97863783039024) (lf 974959) (lf 974959))) (node (node (lf 83418980840616371454885892) (lf 981870486713958428) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101717107957927) (lf 105015306240036) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892547) (lf 765693307761541140) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 846777892263657528) (lf 3326245) (lf 3326245))) (node (node (lf 270359) (lf 7822347321140702724136) (lf 270359) (lf 270359)) (node (lf 516143) (lf 945860937054306354) (lf 516143) (lf 516143)) (node (lf 8389501035) (lf 828753594659684388) (lf 8389501035) (lf 8389501035)) (node (lf 3473751) (lf 1098987168514932806) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1613957) (lf 107213927022636) (lf 1613957) (lf 1613957)) (node (lf 57728186064937) (lf 963886874261880884) (lf 57728186064937) (lf 57728186064937)) (node (lf 102158438020456222141603906) (lf 1099005860212703327) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 17248985321) (lf 91266713255974) (lf 17248985321) (lf 17248985321))) (node (node (lf 5301985295) (lf 1008892084880637976) (lf 5301985295) (lf 5301985295)) (node (lf 62125695688721) (lf 860280996443275272) (lf 62125695688721) (lf 62125695688721)) (node (lf 9224371956382669815962) (lf 846751502910849032) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067553) (lf 891820483057057840) (lf 8658067553) (lf 8658067553))) (node (node (lf 12282159239) (lf 9298140883638609985564) (lf 12282159239) (lf 12282159239)) (node (lf 12416639145) (lf 127550328922148) (lf 12416639145) (lf 12416639145)) (node (lf 7315693605) (lf 7305712375291212873748) (lf 7315693605) (lf 7315693605)) (node (lf 3359031) (lf 1044936275599786040) (lf 3359031) (lf 3359031))) (node (node (lf 8191210140627507527822) (lf 94562832252972) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 116561454579844) (lf 101162318291000) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040943791) (lf 97859890708516) (lf 16040943791) (lf 16040943791)) (node (lf 3539297) (lf 1098993765584830546) (lf 3539297) (lf 3539297)))) (node (node (node (lf 7305658333200028598407) (lf 548916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 32438747504683) (lf 12482838586) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995625029) (lf 747672307484622856) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980599003) (lf 846770192460939306) (lf 16980599003) (lf 16980599003))) (node (node (lf 10035244966473436872712) (lf 11677319192) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 837769598262853778) (lf 105012488142856) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8389369941) (lf 945830694713180168) (lf 8389369941) (lf 8389369941)) (node (lf 3293449) (lf 115455969345584) (lf 3293449) (lf 3293449))) (node (node (lf 3959660571) (lf 783718698971414568) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109995) (lf 91266713640998) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040911047) (lf 7453331363877431509012) (lf 16040911047) (lf 16040911047)) (node (lf 3342661) (lf 909830484996472892) (lf 3342661) (lf 3342661))) (node (node (lf 1368227) (lf 123156845821996) (lf 1368227) (lf 1368227)) (node (lf 1035945575395639430) (lf 945863686705791044) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 140753663541480) (lf 97863783039012) (lf 140753663541480) (lf 140753663541480)) (lf 3457393)))) (node (node (node (node (lf 155659) (lf 89619861536784) (lf 155659) (lf 155659)) (node (lf 100616656707719) (lf 8855274920576303972398) (lf 100616656707719) (lf 100616656707719)) (node (lf 6241738821) (lf 1098987168514957382) (lf 6241738821) (lf 6241738821)) (node (lf 13724936101522781667380) (lf 1044942872669356068) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 2885804043) (lf 119859854393416) (lf 2885804043) (lf 2885804043)) (node (lf 59926403964965) (lf 119860995244116) (lf 59926403964965) (lf 59926403964965)) (node (lf 1098995421161226388) (lf 7453250292487068925960) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141304224719037) (lf 7748542331546732412970) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14161240211) (lf 756690504137375772) (lf 14161240211) (lf 14161240211)) (node (lf 64325255864341) (lf 945860935041040404) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843361) (lf 1098959680723779604) (lf 1843361) (lf 1843361)) (node (lf 3490077) (lf 8560181060790966075442) (lf 3490077) (lf 3490077))) (node (node (lf 10478164998020239958042) (lf 116559507521576) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 103916399599773) (lf 111063492804656) (lf 103916399599773) (lf 103916399599773)) (node (lf 16175145129) (lf 909808495837659156) (lf 16175145129) (lf 16175145129)) (node (lf 3277139) (lf 107759388033092) (lf 3277139) (lf 3277139)))) (node (node (node (lf 7158066364012550996100) (lf 981891931620196380) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 589876) (lf 26940786663433) (lf 26940786663433)) (node (lf 16175079631) (lf 1098993770618060882) (lf 16175079631) (lf 16175079631)) (node (lf 2023639) (lf 7248511012) (lf 2023639) (lf 2023639))) (node (node (lf 11611021445) (lf 102264245534736) (lf 11611021445) (lf 11611021445)) (node (lf 131403384971407) (lf 1135039055815114824) (lf 131403384971407) (lf 131403384971407)) (node (lf 1794139) (lf 8560090965708674318344) (lf 1794139) (lf 1794139)) (node (lf 2105583) (lf 891813885987192880) (lf 2105583) (lf 2105583))) (node (node (lf 85771907383428) (lf 102265050841116) (lf 85771907383428) (lf 85771907383428)) (node (lf 135801968418967) (lf 107764957872164) (lf 135801968418967) (lf 135801968418967)) (node (lf 1925283) (lf 846758097833033748) (lf 1925283) (lf 1925283)) (node (lf 3309863) (lf 882806688208945208) (lf 3309863) (lf 3309863))) (node (node (lf 188431) (lf 8265123222106065813544) (lf 188431) (lf 188431)) (node (lf 565315) (lf 1044932977064927282) (lf 565315) (lf 565315)) (node (lf 8389500973) (lf 1044926379994693668) (lf 8389500973) (lf 8389500973)) (node (lf 3490139) (lf 945866978596896842) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2617319431) (lf 954870334929666092) (lf 2617319431) (lf 2617319431)) (node (lf 89464347826477860678565896) (lf 1135023662652096564) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 102158438020456222074355730) (lf 666607514862911496) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443580601) (lf 828753598149492774) (lf 16443580601) (lf 16443580601))) (node (node (lf 13892722831) (lf 92363808899096) (lf 13892722831) (lf 13892722831)) (node (lf 62125695639569) (lf 828737104602660872) (lf 62125695639569) (lf 62125695639569)) (node (lf 53332555816989) (lf 7748515291257270468616) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050849) (lf 1044942872669356080) (lf 17249050849) (lf 17249050849))) (node (node (lf 13745439023113) (lf 94569274638376) (lf 13745439023113) (lf 13745439023113)) (node (lf 32439015923739) (lf 134148203995172) (lf 32439015923739) (lf 32439015923739)) (node (lf 16443580645) (lf 9002812830075578630164) (lf 16443580645) (lf 16443580645)) (node (lf 3277113) (lf 1098979471933669432) (lf 3277113) (lf 3277113))) (node (node (lf 6509830173) (lf 981879282806980652) (lf 6509830173) (lf 6509830173)) (node (lf 47834058006599) (lf 909832140706365500) (lf 47834058006599) (lf 47834058006599)) (node (lf 8855513644349823500462) (lf 108856349163556) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3309923) (lf 1099005860212736104) (lf 3309923) (lf 3309923)))) (node (node (node (lf 40134926016521) (lf 13087719478) (lf 40134926016521) (lf 40134926016521)) (node (lf 90068884532266470469812234) (lf 123157785346106) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 46734814781461) (lf 828737101985251336) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846250203) (lf 93464662769706) (lf 16846250203) (lf 16846250203))) (node (node (lf 9731956873) (lf 131948911951896) (lf 9731956873) (lf 9731956873)) (node (lf 8929061901273685835922) (lf 105013292859412) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 105181121531399715726983196) (lf 1098953083654471688) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3440913) (lf 134148203970608) (lf 3440913) (lf 3440913))) (node (node (lf 10537361555) (lf 819747494782468136) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 860288695306485802) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15503777959) (lf 846758101054357524) (lf 15503777959) (lf 15503777959)) (node (lf 3293511) (lf 945859283089244220) (lf 3293511) (lf 3293511))) (node (node (lf 88253503491431971867082756) (lf 1080958476085690412) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729259986953) (lf 122608700588100) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986896979) (lf 891813885987192868) (lf 7986896979) (lf 7986896979)) (lf 3178869)))) (node (node (node (node (lf 1204357) (lf 927848735286345744) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 116559910174766) (lf 127005875364007) (lf 127005875364007)) (node (lf 182526178721866) (lf 122609103241290) (lf 182526178721866) (lf 182526178721866)) (node (lf 16980549875) (lf 1044943972181000228) (lf 16980549875) (lf 16980549875))) (node (node (lf 1171595) (lf 85771570872336) (lf 1171595) (lf 1171595)) (node (lf 59927477755949) (lf 123159664394326) (lf 59927477755949) (lf 59927477755949)) (node (lf 12618104422856248573974) (lf 846751500763267080) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140754468946108) (lf 945849386410852394) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 29139004497941) (lf 8855193845887406506012) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987297813) (lf 1044940126843371540) (lf 64324987297813) (lf 64324987297813)) (node (lf 106994141370981130044981282) (lf 747678909252026388) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440927) (lf 1044932977064902706) (lf 3440927) (lf 3440927))) (node (node (lf 103914386186389) (lf 131952670539816) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916332482716) (lf 12818677808) (lf 103916332482716) (lf 103916332482716)) (node (lf 7315742763) (lf 9002956945263654748180) (lf 7315742763) (lf 7315742763)) (node (lf 3391829) (lf 1098986069003436100) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630585349) (lf 92369916067880) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 14630469684) (lf 57727112241161) (lf 57727112241161)) (node (lf 16107962574) (lf 7248535644) (lf 16107962574) (lf 16107962574)) (node (lf 16577781943) (lf 134148204101668) (lf 16577781943) (lf 16577781943))) (node (node (lf 85771571773572) (lf 123154966773776) (lf 85771571773572) (lf 85771571773572)) (node (lf 1071961176664260750) (lf 9298240000213807661152) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138003407855819) (lf 7305739390291907379208) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056431) (lf 101162317971504) (lf 2056431) (lf 2056431))) (node (node (lf 954848892909928580) (lf 117658213859356) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 111063492804644) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8929278100447367282850) (lf 945837291111579668) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162411) (lf 891813887463702584) (lf 3162411) (lf 3162411))) (node (node (lf 1319055) (lf 9298239969427482083368) (lf 1319055) (lf 1319055)) (node (lf 1614019) (lf 882810542673657912) (lf 1614019) (lf 1614019)) (node (lf 7584211023) (lf 828755793682972708) (lf 7584211023) (lf 7584211023)) (node (lf 3342685) (lf 111057922916426) (lf 3342685) (lf 3342685)))) (node (node (node (lf 10134560903) (lf 1135001675037114412) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160329) (lf 1135039055815114804) (lf 128105521160329) (lf 128105521160329)) (node (lf 133605361377491) (lf 7231790284410349322248) (lf 133605361377491) (lf 133605361377491)) (node (lf 2105529) (lf 882796792604295206) (lf 2105529) (lf 2105529))) (node (node (lf 13892706439) (lf 94561490010136) (lf 13892706439) (lf 13892706439)) (node (lf 32439284441139) (lf 891817738707189768) (lf 32439284441139) (lf 32439284441139)) (node (lf 6241869853) (lf 9002893888271801679880) (lf 6241869853) (lf 6241869853)) (node (lf 3162371) (lf 1044943972181000240) (lf 3162371) (lf 3162371))) (node (node (lf 84626873552489231146975240) (lf 7895981175048344272936) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124558541550600218) (lf 882810541465698342) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892455) (lf 7453313349478921994260) (lf 1892455) (lf 1892455)) (node (lf 3277117) (lf 882808887232200764) (lf 3277117) (lf 3277117))) (node (node (lf 10805813393) (lf 100067101294636) (lf 10805813393) (lf 10805813393)) (node (lf 98531217785703672605851654) (lf 105015977803836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 70926084186161) (lf 7248150564) (lf 70926084186161) (lf 70926084186161)) (lf 3309929))) (node (node (node (lf 79791760605869319544422404) (lf 1597512) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 102815948431499) (lf 13825065032) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327672045589) (lf 909801896485879816) (lf 64327672045589) (lf 64327672045589)) (node (lf 2072701) (lf 7453286339975785627690) (lf 2072701) (lf 2072701))) (node (node (lf 10805715081) (lf 589848) (lf 10805715081) (lf 10805715081)) (node (lf 64325255864371) (lf 105013292957716) (lf 64325255864371) (lf 64325255864371)) (node (lf 778319) (lf 765693303332306964) (lf 778319) (lf 778319)) (node (lf 3178773) (lf 6936804531906789441586) (lf 3178773) (lf 3178773))) (node (node (lf 12550627475) (lf 954855485616848936) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 909832139498405930) (lf 1548349) (lf 1548349)) (node (lf 62129453998121) (lf 7748515297854340235284) (lf 62129453998121) (lf 62129453998121)) (node (lf 3539273) (lf 1098981670956793916) (lf 3539273) (lf 3539273))) (node (node (lf 88255274414894044026257412) (lf 9298113870836938735660) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1477237857281671176) (lf 107759388057668) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16443662547) (lf 1098979471933243428) (lf 16443662547) (lf 16443662547)) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 10939170840) (lf 1204359) (lf 1204359)) (node (lf 8486322021408760414342) (lf 131953073193006) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12322920488879339945998) (lf 122609103372362) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443547861) (lf 111056849027108) (lf 16443547861) (lf 16443547861))) (node (node (lf 11476787339) (lf 8855193839290336739344) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 131956428636256) (lf 1433647) (lf 1433647)) (node (lf 16577650887) (lf 74772965097480) (lf 16577650887) (lf 16577650887)) (node (lf 1056887) (lf 828760191729549360) (lf 1056887) (lf 1056887))) (node (node (lf 46732801187861) (lf 10469408796) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633258023) (lf 1098983322371915796) (lf 65424633258023) (lf 65424633258023)) (node (lf 1876163) (lf 6789167512429386874900) (lf 1876163) (lf 1876163)) (node (lf 3195173) (lf 7231970454783723536440) (lf 3195173) (lf 3195173))) (node (node (lf 12684894365) (lf 963862685005971496) (lf 12684894365) (lf 12684894365)) (node (lf 138551150084252) (lf 860290894866645042) (lf 138551150084252) (lf 138551150084252)) (node (lf 16846250187) (lf 1044916484659019796) (lf 16846250187) (lf 16846250187)) (node (lf 3539285) (lf 945864779573641286) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1122437) (lf 107213926858796) (lf 1122437) (lf 1122437)) (node (lf 31338833158153) (lf 116553870278708) (lf 31338833158153) (lf 31338833158153)) (node (lf 131956429406352) (lf 134148203995228) (lf 131956429406352) (lf 131956429406352)) (node (lf 16577896633) (lf 882796790993518630) (lf 16577896633) (lf 16577896633))) (node (node (lf 94568470151300) (lf 756690501989793816) (lf 94568470151300) (lf 94568470151300)) (node (lf 26941189365777) (lf 666607518017028104) (lf 26941189365777) (lf 26941189365777)) (node (lf 1126021967331868874) (lf 9002839845076273135624) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1958111) (lf 103360267518000) (lf 1958111) (lf 1958111))) (node (node (lf 5838675991) (lf 138548935098396) (lf 5838675991) (lf 5838675991)) (node (lf 31339772813337) (lf 115455096930340) (lf 31339772813337) (lf 31339772813337)) (node (lf 7047258181) (lf 1098959680723877908) (lf 7047258181) (lf 7047258181)) (node (lf 3408175) (lf 909828287046959160) (lf 3408175) (lf 3408175))) (node (node (lf 1564827) (lf 7822203208151649861676) (lf 1564827) (lf 1564827)) (node (lf 1613893) (lf 105015709237304) (lf 1613893) (lf 1613893)) (node (lf 16175194343) (lf 909820588183601188) (lf 16175194343) (lf 16175194343)) (node (lf 3440993) (lf 1044950569250947154) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13355835527) (lf 13087653934) (lf 13355835527) (lf 13355835527)) (node (lf 1044936279962468488) (lf 117659958689846) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8929188018558074372242) (lf 666607517815701512) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389615675) (lf 1098969576328888358) (lf 8389615675) (lf 8389615675))) (node (node (lf 26939175854089) (lf 954857684640038936) (lf 26939175854089) (lf 26939175854089)) (node (lf 92487031319405306755432466) (lf 105012488011784) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53332555767837) (lf 909801897694150664) (lf 53332555767837) (lf 53332555767837)) (node (lf 3293443) (lf 111056849027120) (lf 3293443) (lf 3293443))) (node (node (lf 10330428900450345598984) (lf 783718697629237288) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103916399583387) (lf 91265841201190) (lf 103916399583387) (lf 103916399583387)) (node (lf 6912794663) (lf 828743702544842772) (lf 6912794663) (lf 6912794663)) (node (lf 3178821) (lf 891816086486958140) (lf 3178821) (lf 3178821))) (node (node (lf 303139) (lf 113261241024556) (lf 303139) (lf 303139)) (node (lf 127007486173319) (lf 891820484734795844) (lf 127007486173319) (lf 127007486173319)) (node (lf 13577380161132323209264) (lf 882803388063301668) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3285391))) (node (node (node (lf 92918464454789) (lf 14631329882) (lf 92918464454789) (lf 92918464454789)) (node (lf 8633859947400709554314) (lf 15033172040) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916741) (lf 1098953083654012936) (lf 14295916741) (lf 14295916741)) (node (lf 68727329235005) (lf 828755797172748330) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5570453523) (lf 14630469656) (lf 5570453523) (lf 5570453523)) (node (lf 29140480991253) (lf 860288693830090772) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827023) (lf 846758097832935444) (lf 1827023) (lf 1827023)) (node (lf 3375385) (lf 7231970451485188653106) (lf 3375385) (lf 3375385))) (node (node (lf 14698373275) (lf 100066832859176) (lf 14698373275) (lf 14698373275)) (node (lf 33539064438813) (lf 105014769844266) (lf 33539064438813) (lf 33539064438813)) (node (lf 13282160193960348811304) (lf 9002893894868871446548) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3359055) (lf 8560181070686570725444) (lf 3359055) (lf 3359055))) (node (node (lf 56628540203047) (lf 837765192095268910) (lf 56628540203047) (lf 56628540203047)) (node (lf 7181393995) (lf 909835989198389318) (lf 7181393995) (lf 7181393995)) (node (lf 16846315731) (lf 103360267517988) (lf 16846315731) (lf 16846315731)) (lf 3391869))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (node (lf 100617059377319) (lf 100067235512366) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053955576127045770) (lf 108864469827654) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727329169461) (lf 909834881834975268) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 92368641532038) (lf 16913031292) (lf 92368641532038) (lf 92368641532038)) (node (lf 33538393350187) (lf 123159127523406) (lf 33538393350187) (lf 33538393350187)) (node (lf 14295802005) (lf 8560036922513145774088) (lf 14295802005) (lf 14295802005)) (node (lf 114852565098911132447113276) (lf 7453376411968333201450) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12013723795) (lf 1008922871206674456) (lf 12013723795) (lf 12013723795)) (node (lf 64325524332597) (lf 891794096455729172) (lf 64325524332597) (lf 64325524332597)) (node (lf 12987084341976450695200) (lf 81370034765844) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3375389) (lf 8560172053591711318066) (lf 3375389) (lf 3375389))) (node (node (lf 10478020867438799962132) (lf 837761894499958824) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 68723570810909) (lf 107756703440944) (lf 68723570810909) (lf 68723570810909)) (node (lf 16175145189) (lf 7748542319452104507412) (lf 16175145189) (lf 16175145189)) (node (lf 3162451) (lf 945863680062013508) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1597579) (lf 13087506460) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 12482723892) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714439) (lf 1044950569250971730) (lf 16040714439) (lf 16040714439)) (node (lf 7986667575) (lf 115455969345572) (lf 7986667575) (lf 7986667575))) (node (node (lf 11611021451) (lf 9664102416) (lf 11611021451) (lf 11611021451)) (node (lf 91277957943849737030778894) (lf 981901273039798344) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1843415) (lf 7231925392399170682888) (lf 1843415) (lf 1843415)) (node (lf 115457138689183988937637950) (lf 1098976173398310960) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 83418980840616371656237060) (lf 1008892084880834588) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 101717107957911) (lf 105015708942372) (lf 101717107957911) (lf 101717107957911)) (node (lf 1892515) (lf 9002776801278559600660) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 9002857885863061717048) (lf 3162407) (lf 3162407))) (node (node (lf 270351) (lf 8855392010868080934952) (lf 270351) (lf 270351)) (node (lf 1564859) (lf 105015306584114) (lf 1564859) (lf 1564859)) (node (lf 8389533805) (lf 846767993437601828) (lf 8389533805) (lf 8389533805)) (node (lf 3539287) (lf 1044943972449714246) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13221666949) (lf 927836092177694764) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128457) (lf 981901273039798324) (lf 57727649128457) (lf 57727649128457)) (node (lf 102157552558725185994768402) (lf 134153237332076) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2105589) (lf 6789203551122010554406) (lf 2105589) (lf 2105589))) (node (node (lf 9731956875) (lf 92362466721816) (lf 9731956875) (lf 9731956875)) (node (lf 26941055115281) (lf 105012487651336) (lf 26941055115281) (lf 26941055115281)) (node (lf 53332555817045) (lf 8560136001704948105224) (lf 53332555817045) (lf 53332555817045)) (node (lf 8657969249) (lf 909834881834975280) (lf 8657969249) (lf 8657969249))) (node (node (lf 14429642887) (lf 9298167905236374257692) (lf 14429642887) (lf 14429642887)) (node (lf 12416630952) (lf 12818677796) (lf 12416630952) (lf 12416630952)) (node (lf 7852564549) (lf 801722103706828820) (lf 7852564549) (lf 7852564549)) (node (lf 3408183) (lf 101162318266424) (lf 3408183) (lf 3408183))) (node (node (lf 1318945) (lf 927836086473228332) (lf 1318945) (lf 1318945)) (node (lf 125357547602052) (lf 1098983324787834936) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911055) (lf 101158828245028) (lf 16040911055) (lf 16040911055)) (node (lf 3162467) (lf 127550597431388) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1122313) (lf 1597492) (lf 1122313) (lf 1122313)) (node (lf 58827831894059) (lf 116560715481146) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327672045651) (lf 765686706262540296) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980598971) (lf 882798990016774186) (lf 16980598971) (lf 16980598971))) (node (node (lf 1225005489071464456) (lf 426008) (lf 1225005489071464456) (lf 1225005489071464456)) (node (lf 1089973376620322978) (lf 74774039224328) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6241820701) (lf 945830695786921992) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 1098993765584617520) (lf 3326217) (lf 3326217))) (node (node (lf 6107144219) (lf 7600842277067709333544) (lf 6107144219) (lf 6107144219)) (node (lf 138001260109979) (lf 1098983323579875366) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040911015) (lf 7748479269057321205780) (lf 16040911015) (lf 16040911015)) (node (lf 3162439) (lf 909830486070214716) (lf 3162439) (lf 3162439))) (node (node (lf 1400995) (lf 131952938975276) (lf 1400995) (lf 1400995)) (node (lf 8486466157489704943750) (lf 945863680263340100) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990771) (lf 1098976173398310948) (lf 1990771) (lf 1990771)) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878287698908119056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 9297996778346138517550) (lf 127005875314855) (lf 127005875314855)) (node (lf 7315480645) (lf 945866978798223434) (lf 7315480645) (lf 7315480645)) (node (lf 13724904574675183108148) (lf 107759387836452) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 5033287691) (lf 1008926176385433690) (lf 5033287691) (lf 5033287691)) (node (lf 59927477723179) (lf 123159530176596) (lf 59927477723179) (lf 59927477723179)) (node (lf 1761367) (lf 8560054936911655288840) (lf 1761367) (lf 1761367)) (node (lf 140754468946164) (lf 8560199070791429079082) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14161436819) (lf 7822176177757792567324) (lf 14161436819) (lf 14161436819)) (node (lf 33538661720085) (lf 945837291984273428) (lf 33538661720085) (lf 33538661720085)) (node (lf 843877) (lf 6567788569145960087572) (lf 843877) (lf 843877)) (node (lf 3522845) (lf 9002902918560800620594) (lf 3522845) (lf 3522845))) (node (node (lf 10478164998020038606868) (lf 117659019165736) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 139100906021037) (lf 115461539381296) (lf 139100906021037) (lf 139100906021037)) (node (lf 1080992019110461608) (lf 9002920916466635718676) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3293523) (lf 1098986069003305028) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1089541) (lf 1008913529384468508) (lf 1089541) (lf 1089541)) (node (lf 57727649128487) (lf 13825065012) (lf 57727649128487) (lf 57727649128487)) (node (lf 15101190289) (lf 127556167467100) (lf 15101190289) (lf 15101190289)) (node (lf 2023607) (lf 134148203970596) (lf 2023607) (lf 2023607))) (node (node (lf 11611119761) (lf 9664266256) (lf 11611119761) (lf 11611119761)) (node (lf 131403384938639) (lf 8265105228598277226574) (lf 131403384938639) (lf 131403384938639)) (node (lf 51133398278219) (lf 9002812823478508863496) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105567) (lf 909828284765110320) (lf 2105567) (lf 2105567))) (node (node (lf 954848892909928580) (lf 10469572636) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 107758515421220) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990851) (lf 882786895388868628) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 8560172056890246201400) (lf 3326247) (lf 3326247))) (node (node (lf 86441664369572614215221262) (lf 9298140890235679752232) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 581699) (lf 105015306715186) (lf 581699) (lf 581699)) (node (lf 110016824881924623630630956) (lf 91266713174052) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3178845) (lf 8560235117180634153034) (lf 3178845) (lf 3178845)))) (node (node (node (lf 4764803079) (lf 963864889196724268) (lf 4764803079) (lf 4764803079)) (node (lf 101716168335497) (lf 1008926169741606964) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410953392339) (lf 6567707497755597504520) (lf 120410953392339) (lf 120410953392339)) (node (lf 2007225) (lf 9002839861568947552294) (lf 2007225) (lf 2007225))) (node (node (lf 11745222795) (lf 954855485616750616) (lf 11745222795) (lf 11745222795)) (node (lf 11216124826914795126824) (lf 860290892048072712) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6241869909) (lf 882780299929878536) (lf 6241869909) (lf 6241869909)) (node (lf 2105585) (lf 107759387836464) (lf 2105585) (lf 2105585))) (node (node (lf 31337759301641) (lf 774711499716657192) (lf 31337759301641) (lf 31337759301641)) (node (lf 67623924949035) (lf 105014500917286) (lf 67623924949035) (lf 67623924949035)) (node (lf 15638241477) (lf 6936804515414115024916) (lf 15638241477) (lf 15638241477)) (node (lf 3359035) (lf 7305793462074738245692) (lf 3359035) (lf 3359035))) (node (node (lf 2214797329) (lf 1008900880973856812) (lf 2214797329) (lf 2214797329)) (node (lf 56630687883271) (lf 945860937725395004) (lf 56630687883271) (lf 56630687883271)) (node (lf 1974385) (lf 111055640854564) (lf 1974385) (lf 1974385)) (lf 3342691))) (node (node (node (lf 40134926082057) (lf 12483584058) (lf 40134926082057) (lf 40134926082057)) (node (lf 102816082665643) (lf 131953878499386) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327135158293) (lf 846751500763168776) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846250171) (lf 1044928579018031146) (lf 16846250171) (lf 16846250171))) (node (node (lf 10805715081) (lf 138546787024920) (lf 10805715081) (lf 10805715081)) (node (lf 33538930286643) (lf 81370236092436) (lf 33538930286643) (lf 33538930286643)) (node (lf 794719) (lf 1044909887589253128) (lf 794719) (lf 794719)) (node (lf 3457297) (lf 127550597431344) (lf 3457297) (lf 3457297))) (node (node (lf 10537361547) (lf 837761893560385576) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 860290894329774122) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076870068535266164902) (lf 9002857866071852417044) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342663) (lf 9002956967253887303740) (lf 3342663) (lf 3342663))) (node (node (lf 88255274414894044227608610) (lf 1135001672419442732) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729259970569) (lf 1044942878508122180) (lf 57729259970569) (lf 57729259970569)) (node (lf 7718199347) (lf 101161244229668) (lf 7718199347) (lf 7718199347)) (lf 3277173)))) (node (node (node (node (lf 1335429) (lf 107212852920344) (lf 1335429) (lf 1335429)) (node (lf 6715398561535624495238) (lf 117659421818926) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 182526178721860) (lf 1044946171204460618) (lf 182526178721860) (lf 182526178721860)) (node (lf 16443662549) (lf 108858899480612) (lf 16443662549) (lf 16443662549))) (node (node (lf 1269899) (lf 92368640737296) (lf 1269899) (lf 1269899)) (node (lf 59927477723173) (lf 131955757547606) (lf 59927477723173) (lf 59927477723173)) (node (lf 14430134471) (lf 882780298319101960) (lf 14430134471) (lf 14430134471)) (node (lf 139105000128700) (lf 1044928579018391594) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 46731190542357) (lf 94568469331996) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 1044916484390510612) (lf 1499191) (lf 1499191)) (node (lf 1892581) (lf 9002758786880050085908) (lf 1892581) (lf 1892581)) (node (lf 3473695) (lf 1098976173398655026) (lf 3473695) (lf 3473695))) (node (node (lf 12684861595) (lf 138549740404776) (lf 12684861595) (lf 12684861595)) (node (lf 138551150198956) (lf 7248535600) (lf 138551150198956) (lf 138551150198956)) (node (lf 7181262891) (lf 1044916484390486036) (lf 7181262891) (lf 7181262891)) (node (lf 3424597) (lf 909835982554611782) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483200005) (lf 783720904101576748) (lf 2483200005) (lf 2483200005)) (node (lf 31339370061861) (lf 15033172020) (lf 31339370061861) (lf 31339370061861)) (node (lf 15034073232) (lf 14966161500) (lf 15034073232) (lf 15034073232)) (node (lf 16577650871) (lf 7453250308979743342630) (lf 16577650871) (lf 16577650871))) (node (node (lf 94567664795780) (lf 131951059927056) (lf 94567664795780) (lf 94567664795780)) (node (lf 1071961176664227982) (lf 107764958093380) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410684874907) (lf 828737104401334280) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056383) (lf 1098979471933243440) (lf 2056383) (lf 2056383))) (node (node (lf 116558702747780) (lf 119857237147676) (lf 116558702747780) (lf 116558702747780)) (node (lf 9076653868811560468630) (lf 111057050353700) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876069) (lf 81370034864148) (lf 1876069) (lf 1876069)) (node (lf 3195179) (lf 8560181064089500958776) (lf 3195179) (lf 3195179))) (node (node (lf 1564833) (lf 783720896652492844) (lf 1564833) (lf 1564833)) (node (lf 1630403) (lf 882806688410271800) (lf 1630403) (lf 1630403)) (node (lf 7584210991) (lf 846770192460890148) (lf 7584210991) (lf 7584210991)) (node (lf 3318163) (lf 1098989367538188362) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208302727) (lf 1135014320024813612) (lf 11208302727) (lf 11208302727)) (node (lf 101166412513416) (lf 12214403126) (lf 101166412513416) (lf 101166412513416)) (node (lf 133605092909203) (lf 7305577260705321746440) (lf 133605092909203) (lf 133605092909203)) (node (lf 1908921) (lf 7748542329347709157414) (lf 1908921) (lf 1908921))) (node (node (lf 13892968591) (lf 11543085080) (lf 13892968591) (lf 13892968591)) (node (lf 63225610018867) (lf 909832137216704520) (lf 63225610018867) (lf 63225610018867)) (node (lf 68725718605853) (lf 891787500258377736) (lf 68725718605853) (lf 68725718605853)) (node (lf 3187075) (lf 108858899480624) (lf 3187075) (lf 3187075))) (node (node (lf 10330320810210796666888) (lf 8264916056523206393896) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 103916399648939) (lf 882796792805621798) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047274567) (lf 7748461254658811691028) (lf 7047274567) (lf 7047274567)) (node (lf 3326269) (lf 8560172059089269456956) (lf 3326269) (lf 3326269))) (node (node (lf 15100813469) (lf 8264961094718503436332) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821732469624815622) (lf 103361341546556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13577380161132323242088) (lf 134148203610148) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3342697))) (node (node (node (lf 79791760605869320014209030) (lf 13826023502) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 129205167038635) (lf 14227767368) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327135043605) (lf 74772964999176) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926889558125) (lf 801734199408476202) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1204243) (lf 13825064984) (lf 1204243) (lf 1204243)) (node (lf 33538661834789) (lf 81370236190740) (lf 33538661834789) (lf 33538661834789)) (node (lf 1843423) (lf 81367081975828) (lf 1843423) (lf 1843423)) (node (lf 3277077) (lf 828760194145517618) (lf 3277077) (lf 3277077))) (node (node (lf 14698111123) (lf 1008898681950601256) (lf 14698111123) (lf 14698111123)) (node (lf 33539064504365) (lf 945860936517435434) (lf 33539064504365) (lf 33539064504365)) (node (lf 13282160193960349040680) (lf 882786896999645204) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162443) (lf 1044938474891575356) (lf 3162443) (lf 3162443))) (node (node (lf 1368103) (lf 8855446056262632734764) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 122608700719172) (lf 1663051) (lf 1663051)) (node (lf 16443662515) (lf 882808885621522468) (lf 16443662515) (lf 16443662515)) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 100066497314840) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 138550143057966) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12322920488879339913230) (lf 1098989372571549770) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104664461525) (lf 1044946171204288548) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11476885643) (lf 94567664025616) (lf 11476885643) (lf 11476885643)) (node (lf 26941189349415) (lf 138553498501216) (lf 26941189349415) (lf 26941189349415)) (node (lf 14430036119) (lf 1044909887320358920) (lf 14430036119) (lf 14430036119)) (node (lf 1056879) (lf 846774590507466800) (lf 1056879) (lf 1056879))) (node (node (lf 83417800140907063963435012) (lf 85766739230748) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93694038668630720082395158) (lf 105014500835364) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1876131) (lf 6936741465019331723284) (lf 1876131) (lf 1876131)) (node (lf 3227941) (lf 7305757431078695960632) (lf 3227941) (lf 3227941))) (node (node (lf 12684861589) (lf 1008898681950765096) (lf 12684861589) (lf 12684861589)) (node (lf 1564735) (lf 882810542271004722) (lf 1564735) (lf 1564735)) (node (lf 16846250155) (lf 9003056024455457079316) (lf 16846250155) (lf 16846250155)) (node (lf 3359063) (lf 945864780647383110) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000343173) (lf 11544059948) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999397) (lf 131948912115764) (lf 57728185999397) (lf 57728185999397)) (node (lf 16107962512) (lf 127556167499880) (lf 16107962512) (lf 16107962512)) (node (lf 2023657) (lf 891803990382477350) (lf 2023657) (lf 2023657))) (node (node (lf 1171471) (lf 783712100156669976) (lf 1171471) (lf 1171471)) (node (lf 62125695688749) (lf 105012487553032) (lf 62125695688749) (lf 62125695688749)) (node (lf 999919527894007962) (lf 7231970428395444469768) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1958079) (lf 1044938474622779440) (lf 1958079) (lf 1958079))) (node (node (lf 5838921751) (lf 954848888547246108) (lf 5838921751) (lf 5838921751)) (node (lf 31339772715033) (lf 12818546724) (lf 31339772715033) (lf 31339772715033)) (node (lf 7047258149) (lf 6789203541226405904404) (lf 7047258149) (lf 7047258149)) (node (lf 3244337) (lf 9002920936257845018680) (lf 3244337) (lf 3244337))) (node (node (lf 1826971) (lf 819749693805723692) (lf 1826971) (lf 1826971)) (node (lf 5704851525) (lf 1044940129259290680) (lf 5704851525) (lf 5704851525)) (node (lf 16175194319) (lf 93464662720548) (lf 16175194319) (lf 16175194319)) (node (lf 3473761) (lf 115455969427538) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11208417415) (lf 100066497314868) (lf 11208417415) (lf 11208417415)) (node (lf 1044936279962468488) (lf 123157516910646) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8929206032956583854226) (lf 8559955857719852957704) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255135803) (lf 1044926380263669798) (lf 8255135803) (lf 8255135803))) (node (node (lf 1224996691971784712) (lf 963864884028997656) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 102816619585683) (lf 74773166784520) (lf 102816619585683) (lf 102816619585683)) (node (lf 8389402717) (lf 8560199052099731406856) (lf 8389402717) (lf 8389402717)) (node (lf 3350935) (lf 111057922768944) (lf 3350935) (lf 3350935))) (node (node (lf 10330428900450345582600) (lf 6715398561528040243240) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 138001394393259) (lf 1044940128051331110) (lf 138001394393259) (lf 138001394393259)) (node (lf 16040927463) (lf 9002839851673342902292) (lf 16040927463) (lf 16040927463)) (node (lf 3195205) (lf 8560181066288524214332) (lf 3195205) (lf 3195205))) (node (node (lf 319523) (lf 116559775957036) (lf 319523) (lf 319523)) (node (lf 1035945575865442498) (lf 909834889686761540) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13577380161132188991536) (lf 891810587452260388) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3375473))) (node (node (node (lf 756683911430455428) (lf 15033720928) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8633913990596238000266) (lf 16107044936) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16443416787) (lf 747672308155727880) (lf 16443416787) (lf 16443416787)) (node (lf 68726792364093) (lf 9002839863767970807850) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10134659219) (lf 15033171992) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412517) (lf 860290892853379092) (lf 64324987412517) (lf 64324987412517)) (node (lf 1843297) (lf 882786895388770324) (lf 1843297) (lf 1843297)) (node (lf 3408153) (lf 846774592655032370) (lf 3408153) (lf 3408153))) (node (node (lf 8043618171440365453450) (lf 819747495990444072) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860077) (lf 1098983323848310826) (lf 68723570860077) (lf 68723570860077)) (node (lf 13282160193960214593576) (lf 891794096254402580) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3408207) (lf 891820485607211076) (lf 3408207) (lf 3408207))) (node (node (lf 88858040197222780681601030) (lf 11677368366) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107521035) (lf 945864786217418822) (lf 6107521035) (lf 6107521035)) (node (lf 16846315699) (lf 1044938474622779428) (lf 16846315699) (lf 16846315699)) (lf 3416479))))) (node (node (node (node (node (lf 90119) (lf 3506559) (lf 90119) (lf 90119)) (node (lf 96218610196615) (lf 8855256906177794457646) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053962173196812426) (lf 108858899685446) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13724936101522781798484) (lf 945863679390810148) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 92368641532036) (lf 113262784528456) (lf 92368641532036) (lf 92368641532036)) (node (lf 59926672416811) (lf 138552290541646) (lf 59926672416811) (lf 59926672416811)) (node (lf 16443416725) (lf 747672312182259720) (lf 16443416725) (lf 16443416725)) (node (lf 114852675792886373586534460) (lf 8560181056392919564330) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14161207443) (lf 756690502795198492) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 909832138022010900) (lf 31339638464533) (lf 31339638464533)) (node (lf 1585337444088922144) (lf 1044916484390027284) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3391773) (lf 9002893911361545863218) (lf 3391773) (lf 3391773))) (node (node (lf 10478164982626875818004) (lf 11274879016) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 68723570745373) (lf 107764957872176) (lf 68723570745373) (lf 68723570745373)) (node (lf 132506789388457) (lf 909808494763917332) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195219) (lf 9002956971651933814852) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1335443) (lf 107212853280796) (lf 1335443) (lf 1335443)) (node (lf 57727112241189) (lf 102259413696564) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893165199) (lf 115461539594322) (lf 13893165199) (lf 13893165199)) (node (lf 2023667) (lf 1098993765584617508) (lf 2023667) (lf 2023667))) (node (node (lf 11611119755) (lf 954842291477315600) (lf 11611119755) (lf 11611119755)) (node (lf 96218744414351) (lf 1080980466318344264) (lf 96218744414351) (lf 96218744414351)) (node (lf 1843413) (lf 7305712368694143107080) (lf 1843413) (lf 1843413)) (node (lf 2105595) (lf 846777889042399280) (lf 2105595) (lf 2105595))) (node (node (lf 117108525670547) (lf 1134992876326256668) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107859607) (lf 101161445556260) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990891) (lf 801722100888240148) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 7305793459875714990136) (lf 3211559) (lf 3211559))) (node (node (lf 221207) (lf 9298113868637915480104) (lf 221207) (lf 221207)) (node (lf 1564855) (lf 97862910967858) (lf 1564855) (lf 1564855)) (node (lf 68727060930605) (lf 909818389160312868) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359067) (lf 9003056051943247773766) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1105927) (lf 927848737165393964) (lf 1105927) (lf 1105927)) (node (lf 57728185999369) (lf 1008922871206674484) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438002440724053245970) (lf 134148204101727) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17248985273) (lf 9002812839971183280166) (lf 17248985273) (lf 17248985273))) (node (node (lf 9731956871) (lf 819747494782369816) (lf 9731956871) (lf 9731956871)) (node (lf 62125695672361) (lf 860285394489851912) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510321755) (lf 846751503984590856) (lf 6510321755) (lf 6510321755)) (node (lf 2105597) (lf 945863679390810160) (lf 2105597) (lf 2105597))) (node (node (lf 14429905047) (lf 6420241649148895789096) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 7248535588) (lf 1531963) (lf 1531963)) (node (lf 7852564517) (lf 8560090972305744085012) (lf 7852564517) (lf 7852564517)) (node (lf 3424567) (lf 1098979471933538360) (lf 3424567) (lf 3424567))) (node (node (lf 2214830105) (lf 954857684640104492) (lf 2214830105) (lf 2214830105)) (node (lf 1026937276495052932) (lf 882810542942093372) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911023) (lf 103358119936036) (lf 16040911023) (lf 16040911023)) (node (lf 3195235) (lf 1099005860212703324) (lf 3195235) (lf 3195235)))) (node (node (node (lf 22541666230281) (lf 116559171977268) (lf 22541666230281) (lf 22541666230281)) (node (lf 90068884532267570048622626) (lf 117660227125306) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 51132995624981) (lf 74770012209160) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315739) (lf 891806189405732906) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731956873) (lf 4832264216) (lf 9731956873) (lf 9731956873)) (node (lf 1089971177395601554) (lf 1098983321566609416) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 68725718556701) (lf 1044909887320719368) (lf 68725718556701) (lf 68725718556701)) (node (lf 3375377) (lf 127550328897584) (lf 3375377) (lf 3375377))) (node (node (lf 3959644179) (lf 8264925063722461151272) (lf 3959644179) (lf 3959644179)) (node (lf 138001260044443) (lf 105014769352746) (lf 138001260044443) (lf 138001260044443)) (node (lf 16577781959) (lf 846758099980615700) (lf 16577781959) (lf 16577781959)) (node (lf 3211591) (lf 9002920938456868274236) (lf 3211591) (lf 3211591))) (node (node (lf 1466531) (lf 138550008840236) (lf 1466531) (lf 1466531)) (node (lf 57729259987013) (lf 107764958068804) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852679251) (lf 846777889042399268) (lf 7852679251) (lf 7852679251)) (lf 3506545)))) (node (node (node (node (lf 1106053) (lf 10939924496) (lf 1106053) (lf 1106053)) (node (lf 127004935774343) (lf 11677532206) (lf 127004935774343) (lf 127004935774343)) (node (lf 7315628107) (lf 111063492952138) (lf 7315628107) (lf 7315628107)) (node (lf 112434676543674628493180980) (lf 1098986069003108388) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 2885902347) (lf 9663873040) (lf 2885902347) (lf 2885902347)) (node (lf 33538393350181) (lf 131955623329876) (lf 33538393350181) (lf 33538393350181)) (node (lf 12617996332616565440534) (lf 765686710691774472) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1153060609606975676) (lf 909820590465564714) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 7748434236364146507923) (lf 8043537106642709839900) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325524299813) (lf 105013293318164) (lf 64325524299813) (lf 64325524299813)) (node (lf 942181) (lf 6789149498030877360148) (lf 942181) (lf 942181)) (node (lf 3359007) (lf 9002920932959310135346) (lf 3359007) (lf 3359007))) (node (node (lf 10478164998020239958036) (lf 119858042454056) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 139100906021021) (lf 12818546736) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925227) (lf 945837291782946836) (lf 1925227) (lf 1925227)) (node (lf 3342675) (lf 1044942872938086468) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1409359877) (lf 11275624488) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174537) (lf 14227767348) (lf 31338833174537) (lf 31338833174537)) (node (lf 16174932113) (lf 127550328922204) (lf 16174932113) (lf 16174932113)) (node (lf 16577880279) (lf 127550597431332) (lf 16577880279) (lf 16577880279))) (node (node (lf 11611119749) (lf 116557896908816) (lf 11611119749) (lf 11611119749)) (node (lf 855780147877691534) (lf 9298167936022699835476) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 104576584825608357357961242) (lf 6936804508817045258248) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105535) (lf 101161244229680) (lf 2105535) (lf 2105535))) (node (node (lf 116558702747794) (lf 113260167282716) (lf 116558702747794) (lf 116558702747794)) (node (lf 9076653869361651925158) (lf 108864469516324) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990819) (lf 891794094777827348) (lf 1990819) (lf 1990819)) (node (lf 3424553) (lf 882806689282687032) (lf 3424553) (lf 3424553))) (node (node (lf 1319067) (lf 8855446054063609479208) (lf 1319067) (lf 1319067)) (node (lf 614467) (lf 1098983324385181746) (lf 614467) (lf 614467)) (node (lf 1957999) (lf 1098969576328445988) (lf 1957999) (lf 1957999)) (node (lf 3244381) (lf 9002956974950468698186) (lf 3244381) (lf 3244381)))) (node (node (node (lf 4765048839) (lf 963877534184423468) (lf 4765048839) (lf 4765048839)) (node (lf 128105521160359) (lf 1135026961187029044) (lf 128105521160359) (lf 128105521160359)) (node (lf 133605361361107) (lf 6789068426640514777096) (lf 133605361361107) (lf 133605361361107)) (node (lf 2105577) (lf 8560136018197622521894) (lf 2105577) (lf 2105577))) (node (node (lf 13892706443) (lf 1080956277062172696) (lf 13892706443) (lf 13892706443)) (node (lf 91882494582086001678942224) (lf 882810539452432392) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 68725718605909) (lf 8560172030501967134728) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105569) (lf 1098986069003108400) (lf 2105569) (lf 2105569))) (node (node (lf 18143619751945) (lf 7600833269868454576168) (lf 18143619751945) (lf 18143619751945)) (node (lf 94905178124558541550665770) (lf 860285396503117862) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16443547845) (lf 7231952420594004721684) (lf 16443547845) (lf 16443547845)) (node (lf 3391803) (lf 7453367414664683094076) (lf 3391803) (lf 3391803))) (node (node (lf 6509830169) (lf 1080958476085526572) (lf 6509830169) (lf 6509830169)) (node (lf 98531217821735768226848834) (lf 105015977672764) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 62129856946281) (lf 6174408740) (lf 62129856946281) (lf 62129856946281)) (lf 3178857))) (node (node (node (lf 79790579942186610048679940) (lf 13087752250) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218878664843) (lf 138550948364346) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327672045637) (lf 882780298319003656) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846119099) (lf 93465736511530) (lf 16846119099) (lf 16846119099))) (node (node (lf 1187977) (lf 12214255640) (lf 1187977) (lf 1187977)) (node (lf 31339638579237) (lf 860278798225293332) (lf 31339638579237) (lf 31339638579237)) (node (lf 778331) (lf 9003056017858387312648) (lf 778331) (lf 778331)) (node (lf 3490065) (lf 1099005860212703280) (lf 3490065) (lf 3490065))) (node (node (lf 12550643867) (lf 11274715176) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 882810541734133802) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1908841) (lf 7305793440084505690132) (lf 1908841) (lf 1908841)) (node (lf 3375433) (lf 1044938474623041596) (lf 3375433) (lf 3375433))) (node (node (lf 88255274378863047984037892) (lf 7896161321232462676012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1477237857281687620) (lf 1044942872669577284) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16577896691) (lf 1044936275599491108) (lf 16577896691) (lf 16577896691)) (lf 3309941)))) (node (node (node (node (lf 1597573) (lf 94568939094040) (lf 1597573) (lf 1597573)) (node (lf 8486322024707362447522) (lf 119858445107246) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1695823) (lf 111063493083210) (lf 1695823) (lf 1695823)) (node (lf 16980549861) (lf 1098987168514752548) (lf 16980549861) (lf 16980549861))) (node (node (lf 1400971) (lf 756683907067609104) (lf 1400971) (lf 1400971)) (node (lf 12684992683) (lf 138552827412566) (lf 12684992683) (lf 12684992683)) (node (lf 16577650899) (lf 891787497708060680) (lf 16577650899) (lf 16577650899)) (node (lf 140754468896956) (lf 1044928579286925354) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 29138736029701) (lf 783712100559470620) (lf 29138736029701) (lf 29138736029701)) (node (lf 31339772796967) (lf 105013293449236) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925349) (lf 765693303735009300) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 9003056040948131495986) (lf 3490079) (lf 3490079))) (node (node (lf 10805813397) (lf 927833887450136616) (lf 10805813397) (lf 10805813397)) (node (lf 138551150198940) (lf 134153237332016) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040943819) (lf 81371108966420) (lf 16040943819) (lf 16040943819)) (node (lf 3473749) (lf 8560199086184591867974) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630683653) (lf 878297596391964716) (lf 4630683653) (lf 4630683653)) (node (lf 26940786647049) (lf 16107044916) (lf 26940786647049) (lf 26940786647049)) (node (lf 16107815056) (lf 134148203970623) (lf 16107815056) (lf 16107815056)) (node (lf 16577896681) (lf 828753594659766310) (lf 16577896681) (lf 16577896681))) (node (node (lf 94568470151306) (lf 138548129792016) (lf 94568470151306) (lf 94568470151306)) (node (lf 8781505959233624260750) (lf 134153237332063) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003407855771) (lf 8560117987306438590472) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023663) (lf 882808885621522480) (lf 2023663) (lf 2023663))) (node (node (lf 1237015) (lf 123155772080156) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 122609103093796) (lf 1515577) (lf 1515577)) (node (lf 7315726437) (lf 1044916484390125588) (lf 7315726437) (lf 7315726437)) (node (lf 3326251) (lf 9002902921859335503928) (lf 3326251) (lf 3326251))) (node (node (lf 1269911) (lf 95669054717996) (lf 1269911) (lf 1269911)) (node (lf 1663171) (lf 909832140437930040) (lf 1663171) (lf 1663171)) (node (lf 7449731119) (lf 882798990016725028) (lf 7449731119) (lf 7449731119)) (node (lf 3375457) (lf 1044946171472969802) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13355786375) (lf 11678277678) (lf 13355786375) (lf 13355786375)) (node (lf 127555698237606) (lf 113261912113206) (lf 127555698237606) (lf 127555698237606)) (node (lf 8929206034056162730178) (lf 7453151213295266594824) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1153056760913526968) (lf 9002920926362240368678) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 7600842263877932630150) (lf 94562832187416) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 63225878470707) (lf 945860934235734024) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510321749) (lf 9002902895471056437256) (lf 6510321749) (lf 6510321749)) (node (lf 3219847) (lf 1098987168514752560) (lf 3219847) (lf 3219847))) (node (node (lf 10330428900450345598996) (lf 8855211866882985787432) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103916399648923) (lf 945860936248999974) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047274535) (lf 828743701471100948) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 882808888305942588) (lf 3350935) (lf 3350935))) (node (node (lf 15100813457) (lf 102266124582956) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821735768159698950) (lf 1098983325056270396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13577312605488510992432) (lf 828760191729549348) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3244397))) (node (node (node (lf 79791760605869320014209028) (lf 14228676692) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 6862972516324592599178) (lf 14362001480) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12544308438262509879316) (lf 1044909887320260616) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727329366109) (lf 9002812842170206535722) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3422724115) (lf 14227767320) (lf 3422724115) (lf 3422724115)) (node (lf 33538661834773) (lf 860285395295158292) (lf 33538661834773) (lf 33538661834773)) (node (lf 1827035) (lf 801722100888141844) (lf 1827035) (lf 1827035)) (node (lf 3293461) (lf 828760195219259442) (lf 3293461) (lf 3293461))) (node (node (lf 12550627467) (lf 1080956277062271016) (lf 12550627467) (lf 12550627467)) (node (lf 33539064504349) (lf 105014769713194) (lf 33539064504349) (lf 33539064504349)) (node (lf 108807456308923179341512744) (lf 8560172037099036901396) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391821) (lf 1098981670956924988) (lf 3391821) (lf 3391821))) (node (node (lf 30239724216359) (lf 9298167914032467279916) (lf 30239724216359) (lf 30239724216359)) (node (lf 6107553867) (lf 1098986074036666436) (lf 6107553867) (lf 6107553867)) (node (lf 16577880275) (lf 891816085010481188) (lf 16577880275) (lf 16577880275)) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 1597464) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 954858784151896110) (lf 1384489) (lf 1384489)) (node (lf 13893198023) (lf 1098989367538212938) (lf 13893198023) (lf 13893198023)) (node (lf 1135041812513980628) (lf 111057922768932) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 13624369291) (lf 774698305577123856) (lf 13624369291) (lf 13624369291)) (node (lf 26941189316623) (lf 138554572243056) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076798001593970114710) (lf 74774038839304) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007735) (lf 882803388063301680) (lf 1007735) (lf 1007735))) (node (node (lf 83418980840616371656237074) (lf 927827290380206108) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 93696104730989123407855638) (lf 105014769303588) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925351) (lf 7453250299084138692628) (lf 1925351) (lf 1925351)) (node (lf 3260709) (lf 846777891189915704) (lf 3260709) (lf 3260709))) (node (node (lf 846764701413228692) (lf 1080956277062434856) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 516155) (lf 882803389875388466) (lf 516155) (lf 516155)) (node (lf 15772246187) (lf 1098959680724369428) (lf 15772246187) (lf 15772246187)) (node (lf 3408215) (lf 1044943972181180486) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221568645) (lf 13087637548) (lf 13221568645) (lf 13221568645)) (node (lf 57727112224777) (lf 138546787188788) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728595) (lf 127550597431391) (lf 1728595) (lf 1728595)) (node (lf 16577798329) (lf 909818389160394790) (lf 16577798329) (lf 16577798329))) (node (node (lf 3154255887) (lf 10469212184) (lf 3154255887) (lf 3154255887)) (node (lf 26941189333009) (lf 74773166325768) (lf 26941189333009) (lf 26941189333009)) (node (lf 1126021967331868826) (lf 7305757404690416893960) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9445859000902036996286) (lf 103361341259824) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12282159251) (lf 8265096193911231774748) (lf 12282159251) (lf 12282159251)) (node (lf 31339638497305) (lf 6376095780) (lf 31339638497305) (lf 31339638497305)) (node (lf 7852630117) (lf 6936777493816350752788) (lf 7852630117) (lf 7852630117)) (node (lf 3162419) (lf 945857082992246840) (lf 3162419) (lf 3162419))) (node (node (lf 1237135) (lf 837764092583641132) (lf 1237135) (lf 1237135)) (node (lf 97926681115941660810297348) (lf 1044936275599810616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175194287) (lf 1044928579017981988) (lf 16175194287) (lf 16175194287)) (node (lf 3490145) (lf 1098993765584699474) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13355901063) (lf 426019) (lf 13355901063) (lf 13355901063)) (node (lf 127555698237576) (lf 131953610063926) (lf 127555698237576) (lf 127555698237576)) (node (lf 8929206034056095482002) (lf 666607518889443336) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599027) (lf 1098969576329019430) (lf 16980599027) (lf 16980599027))) (node (node (lf 1225005488064806920) (lf 1135001672419213336) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 133603213631667) (lf 1044940126038065160) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510321693) (lf 909801898767892488) (lf 6510321693) (lf 6510321693)) (node (lf 3178761) (lf 1098989367538040880) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 6862972514117985091624) (lf 1269787) (lf 1269787)) (node (lf 138001394393243) (lf 1044926379995160614) (lf 138001394393243) (lf 138001394393243)) (node (lf 15638257863) (lf 7231970434992514236436) (lf 15638257863) (lf 15638257863)) (node (lf 3260741) (lf 891816087560699964) (lf 3260741) (lf 3260741))) (node (node (lf 352291) (lf 117659287601196) (lf 352291) (lf 352291)) (node (lf 963883583311200390) (lf 909834883244310596) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194345) (lf 97862709297188) (lf 16175194345) (lf 16175194345)) (lf 3408241))) (node (node (node (lf 79174032212100) (lf 15033983072) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633913991695749628042) (lf 16912449608) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14295916693) (lf 6789149491433807593480) (lf 14295916693) (lf 14295916693)) (node (lf 114852675792889672658419804) (lf 846770195682263082) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10403094675) (lf 16107044888) (lf 10403094675) (lf 10403094675)) (node (lf 64324987412501) (lf 882810540257738772) (lf 64324987412501) (lf 64324987412501)) (node (lf 1585337444088922204) (lf 891794094777729044) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3424537) (lf 846774593728774194) (lf 3424537) (lf 3424537))) (node (node (lf 1286173) (lf 7600878305864728363048) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 105015306240048) (lf 68723570860061) (lf 68723570860061)) (node (lf 16175145191) (lf 8560181044298291658772) (lf 16175145191) (lf 16175145191)) (node (lf 3440975) (lf 9002902928456405270596) (lf 3440975) (lf 3440975))) (node (node (lf 88859811120685952419553314) (lf 954858784151732270) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 99740291233317385788735498) (lf 945864779774967878) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16309182643) (lf 103361341259812) (lf 16309182643) (lf 16309182643)) (lf 3506557))))) (node (node (node (node (node (lf 155655) (lf 3539327) (lf 155655) (lf 155655)) (node (lf 127005338443943) (lf 102266258800686) (lf 127005338443943) (lf 127005338443943)) (node (lf 8634058124478159274122) (lf 1098987173548294214) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13724936101522781798452) (lf 107758314094628) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1138699) (lf 116559171977288) (lf 1138699) (lf 1138699)) (node (lf 33538124898341) (lf 117661971955796) (lf 33538124898341) (lf 33538124898341)) (node (lf 134704470204565) (lf 765686706665242632) (lf 134704470204565) (lf 134704470204565)) (node (lf 139105067245757) (lf 891806191956049962) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12013756563) (lf 92369446043676) (lf 12013756563) (lf 12013756563)) (node (lf 64325255864357) (lf 909808494965243924) (lf 64325255864357) (lf 64325255864357)) (node (lf 2105569) (lf 81371108507668) (lf 2105569) (lf 2105569)) (node (lf 3440925) (lf 891810588928819250) (lf 3440925) (lf 3440925))) (node (node (lf 85837127663781805736280084) (lf 113260972589096) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11658900734476825231388) (lf 107758515421232) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 15638241449) (lf 8560199058696801173524) (lf 15638241449) (lf 15638241449)) (node (lf 3227987) (lf 1044942872669552708) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1597587) (lf 927848736091652124) (lf 1597587) (lf 1597587)) (node (lf 31339370061863) (lf 954865381221548084) (lf 31339370061863) (lf 31339370061863)) (node (lf 8781650092016033906830) (lf 115455969452114) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023655) (lf 127550328897572) (lf 2023655) (lf 2023655))) (node (node (lf 10537279621) (lf 100065222246416) (lf 10537279621) (lf 10537279621)) (node (lf 131403384971431) (lf 1135023662652096584) (lf 131403384971431) (lf 131403384971431)) (node (lf 15034138836) (lf 801715506637062152) (lf 15034138836) (lf 15034138836)) (node (lf 2105591) (lf 882806686598234160) (lf 2105591) (lf 2105591))) (node (node (lf 117108525670533) (lf 100066027552796) (lf 117108525670533) (lf 117108525670533)) (node (lf 100617327796375) (lf 105015977410596) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925315) (lf 828743699055116308) (lf 1925315) (lf 1925315)) (node (lf 3227943) (lf 7453367412465659838520) (lf 3227943) (lf 3227943))) (node (node (lf 221199) (lf 8855401018067335692328) (lf 221199) (lf 221199)) (node (lf 1564847) (lf 1044940128856637490) (lf 1564847) (lf 1564847)) (node (lf 7584194605) (lf 91265639432228) (lf 7584194605) (lf 7584194605)) (node (lf 3391835) (lf 1098987168515063878) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1006706695) (lf 954857689941966892) (lf 1006706695) (lf 1006706695)) (node (lf 89464347826477860678582280) (lf 1080980466318344244) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 102158438020455122562727954) (lf 666607514057605128) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2007273) (lf 8560118003799113007142) (lf 2007273) (lf 2007273))) (node (node (lf 11745239183) (lf 11274616856) (lf 11745239183) (lf 11745239183)) (node (lf 62125695672337) (lf 860288693024784392) (lf 62125695672337) (lf 62125695672337)) (node (lf 68725987057755) (lf 7453367386077380771848) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050865) (lf 107758314094640) (lf 17249050865) (lf 17249050865))) (node (node (lf 963870385950048390) (lf 774711498374479912) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 33539064487979) (lf 134153237332004) (lf 33539064487979) (lf 33539064487979)) (node (lf 6778560549) (lf 801722104780570644) (lf 6778560549) (lf 6778560549)) (node (lf 3522871) (lf 1044936275868319800) (lf 3522871) (lf 3522871))) (node (node (lf 2214830097) (lf 963864884029063212) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 882808887433527356) (lf 1630279) (lf 1630279)) (node (lf 16040714415) (lf 107756703318052) (lf 16040714415) (lf 16040714415)) (node (lf 3260771) (lf 134148204101724) (lf 3260771) (lf 3260771)))) (node (node (node (lf 40133852274697) (lf 12215148598) (lf 40133852274697) (lf 40133852274697)) (node (lf 90068884478223274941366282) (lf 119859250413626) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327135158341) (lf 801715503818375176) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315707) (lf 909820588183650346) (lf 16846315707) (lf 16846315707))) (node (node (lf 1187983) (lf 123151745187864) (lf 1187983) (lf 1187983)) (node (lf 1089973376418857106) (lf 1098953083654496264) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8389369885) (lf 74774039199752) (lf 8389369885) (lf 8389369885)) (node (lf 3408145) (lf 7248511024) (lf 3408145) (lf 3408145))) (node (node (lf 6107389979) (lf 9297942731852075089960) (lf 6107389979) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 860285396771553322) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16577781927) (lf 8560136008302017871892) (lf 16577781927) (lf 16577781927)) (node (lf 3260743) (lf 945859282015502396) (lf 3260743) (lf 3260743))) (node (node (lf 29140078370853) (lf 954857684640268332) (lf 29140078370853) (lf 29140078370853)) (node (lf 40136939708425) (lf 107758515617860) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852679219) (lf 882806686598234148) (lf 7852679219) (lf 7852679219)) (lf 3539313)))) (node (node (node (node (lf 1138821) (lf 13087408144) (lf 1138821) (lf 1138821)) (node (lf 100617059360903) (lf 113261375242286) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315628101) (lf 111057050501194) (lf 7315628101) (lf 7315628101)) (node (lf 13724936101521842143284) (lf 108857825738788) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 5033517067) (lf 954842291477086224) (lf 5033517067) (lf 5033517067)) (node (lf 59926672416805) (lf 138552693194836) (lf 59926672416805) (lf 59926672416805)) (node (lf 12618104422856248672278) (lf 828737101985349640) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153060609606975676) (lf 9002920928561263624234) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1220629) (lf 8264898035527627112476) (lf 1220629) (lf 1220629)) (node (lf 64325524299797) (lf 81370236551188) (lf 64325524299797) (lf 64325524299797)) (node (lf 942183) (lf 747678908178284564) (lf 942183) (lf 942183)) (node (lf 3408159) (lf 9002956961756329164850) (lf 3408159) (lf 3408159))) (node (node (lf 10537361557) (lf 123156577386536) (lf 10537361557) (lf 10537361557)) (node (lf 139100905906333) (lf 127556167467056) (lf 139100905906333) (lf 139100905906333)) (node (lf 7315742795) (lf 945837292856688660) (lf 7315742795) (lf 7315742795)) (node (lf 3375445) (lf 9003056050843736145988) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483101701) (lf 13087604776) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999399) (lf 14362001460) (lf 57728185999399) (lf 57728185999399)) (node (lf 16175079569) (lf 12818677852) (lf 16175079569) (lf 16175079569)) (node (lf 16577880247) (lf 1099005860212703268) (lf 16577880247) (lf 16577880247))) (node (node (lf 774704907479498884) (lf 117657408552976) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 1071961176664260774) (lf 9298239993616737894484) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 104576584825608357357895706) (lf 7231952413996934955016) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056439) (lf 1044936275599491120) (lf 2056439) (lf 2056439))) (node (node (lf 116558232961156) (lf 116558702215196) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651925142) (lf 108858027065380) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1597603) (lf 909808493555744788) (lf 1597603) (lf 1597603)) (node (lf 3457321) (lf 9002893914660080746552) (lf 3457321) (lf 3457321))) (node (node (lf 1319063) (lf 9298167911833444024360) (lf 1319063) (lf 1319063)) (node (lf 680003) (lf 860290895269298232) (lf 680003) (lf 680003)) (node (lf 7584211047) (lf 93461709930532) (lf 7584211047) (lf 7584211047)) (node (lf 3293533) (lf 1044946171204436042) (lf 3293533) (lf 3293533)))) (node (node (node (lf 9597689991) (lf 981891932693938220) (lf 9597689991) (lf 9597689991)) (node (lf 128104447402121) (lf 1135030259721961524) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410819158163) (lf 6936642379230459625480) (lf 120410819158163) (lf 120410819158163)) (node (lf 17248886969) (lf 846767996659007526) (lf 17248886969) (lf 17248886969))) (node (node (lf 11745222791) (lf 1134999473395925016) (lf 11745222791) (lf 11745222791)) (node (lf 1466419) (lf 882780300131205128) (lf 1466419) (lf 1466419)) (node (lf 8389369947) (lf 882780301003620360) (lf 8389369947) (lf 8389369947)) (node (lf 17248952545) (lf 108857825738800) (lf 17248952545) (lf 17248952545))) (node (node (lf 31337759285257) (lf 7822194198753371848744) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550665754) (lf 860288695038050342) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134155989721284) (lf 7305739396888977145876) (lf 134155989721284) (lf 134155989721284)) (node (lf 3506491) (lf 7748515319844572790844) (lf 3506491) (lf 3506491))) (node (node (lf 6509830161) (lf 1135001672419278892) (lf 6509830161) (lf 6509830161)) (node (lf 98530627489893313900199942) (lf 103360469106748) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129722695729) (lf 127550328537124) (lf 62129722695729) (lf 62129722695729)) (lf 3211625))) (node (node (node (lf 79791760605864921497911300) (lf 1335368) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129204361732267) (lf 954865381221662778) (lf 129204361732267) (lf 129204361732267)) (node (lf 51132995510293) (lf 891787497707962376) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298289549712696230074) (lf 6789203553321033809962) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319057) (lf 12482723864) (lf 1319057) (lf 1319057)) (node (lf 31339638579221) (lf 860280997248581652) (lf 31339638579221) (lf 31339638579221)) (node (lf 778327) (lf 1098953083654602760) (lf 778327) (lf 778327)) (node (lf 3522833) (lf 134148204101680) (lf 3522833) (lf 3522833))) (node (node (lf 14698127515) (lf 92363808997416) (lf 14698127515) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 882798991828877354) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 62129454243913) (lf 7453367392674450538516) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424585) (lf 103361341521980) (lf 3424585) (lf 3424585))) (node (node (lf 88255274414891845003001860) (lf 8043735273822407524396) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1477220814650114056) (lf 107764958199876) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16846332147) (lf 101162317971492) (lf 16846332147) (lf 16846332147)) (lf 3342709)))) (node (node (node (node (lf 1138823) (lf 107213926793240) (lf 1138823) (lf 1138823)) (node (lf 8486285992611741450374) (lf 123156980039726) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12322920488879339946054) (lf 111057922941002) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16980549845) (lf 945866977925742628) (lf 16980549845) (lf 16980549845))) (node (node (lf 1663115) (lf 7822176171160722800656) (lf 1663115) (lf 1663115)) (node (lf 12617883818) (lf 131956025983066) (lf 12617883818) (lf 12617883818)) (node (lf 14430134423) (lf 945830694041813000) (lf 14430134423) (lf 14430134423)) (node (lf 1056891) (lf 1098971775352274986) (lf 1056891) (lf 1056891))) (node (node (lf 46732801155093) (lf 95667980976156) (lf 46732801155093) (lf 46732801155093)) (node (lf 30239992635415) (lf 81371108990996) (lf 30239992635415) (lf 30239992635415)) (node (lf 1990885) (lf 6567806583544469602324) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 1098976173398786098) (lf 3178789) (lf 3178789))) (node (node (lf 103914654638229) (lf 954855485617012776) (lf 103914654638229) (lf 103914654638229)) (node (lf 1135011022429847708) (lf 134148203995184) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16040943787) (lf 1098959680724238356) (lf 16040943787) (lf 16040943787)) (node (lf 3490133) (lf 909835983628353606) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630814725) (lf 94568939159596) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128485) (lf 16912449588) (lf 57727649128485) (lf 57727649128485)) (node (lf 131956429406352) (lf 134153237332060) (lf 131956429406352) (lf 131956429406352)) (node (lf 2023669) (lf 846767993437683750) (lf 2023669) (lf 2023669))) (node (node (lf 94568470102148) (lf 954842291477479440) (lf 94568470102148) (lf 94568470102148)) (node (lf 26941189365801) (lf 860268901815189512) (lf 26941189365801) (lf 26941189365801)) (node (lf 138003407790235) (lf 828737105475076104) (lf 138003407790235) (lf 138003407790235)) (node (lf 2023615) (lf 891816085010481200) (lf 2023615) (lf 2023615))) (node (node (lf 3691192343) (lf 131951865233436) (lf 3691192343) (lf 3691192343)) (node (lf 31339772813353) (lf 115461539381284) (lf 31339772813353) (lf 31339772813353)) (node (lf 7852597349) (lf 81371108605972) (lf 7852597349) (lf 7852597349)) (node (lf 3359023) (lf 909828285973217336) (lf 3359023) (lf 3359023))) (node (node (lf 1269903) (lf 783720897994670124) (lf 1269903) (lf 1269903)) (node (lf 1728707) (lf 945860937456959544) (lf 1728707) (lf 1728707)) (node (lf 16175194347) (lf 891806189405683748) (lf 16175194347) (lf 16175194347)) (node (lf 3408225) (lf 9003056054142271029322) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11208351879) (lf 11677491246) (lf 11208351879) (lf 11208351879)) (node (lf 127554691580040) (lf 116560447045686) (lf 127554691580040) (lf 127554691580040)) (node (lf 8043744303020015894674) (lf 7748299118475156291592) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389615707) (lf 945847187387596838) (lf 8389615707) (lf 8389615707))) (node (node (lf 1187857) (lf 927836086473162776) (lf 1187857) (lf 1187857)) (node (lf 92487031301390908245950482) (lf 945830694914506760) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725987057749) (lf 7748542312855034740744) (lf 68725987057749) (lf 68725987057749)) (node (lf 3285391) (lf 945866977925742640) (lf 3285391) (lf 3285391))) (node (node (lf 10330428896601853558792) (lf 9297933724652820332584) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001394393267) (lf 105014501277734) (lf 138001394393267) (lf 138001394393267)) (node (lf 7986798663) (lf 8560117993903508357140) (lf 7986798663) (lf 7986798663)) (node (lf 3547567) (lf 9002893916859104002108) (lf 3547567) (lf 3547567))) (node (node (lf 123156108116112) (lf 11543314476) (lf 123156108116112) (lf 123156108116112)) (node (lf 118211393151111) (lf 891820491177246788) (lf 118211393151111) (lf 118211393151111)) (node (lf 13577380161132323242032) (lf 846774590507466788) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3260781))) (node (node (node (lf 92918464454791) (lf 14362894422) (lf 92918464454791) (lf 92918464454791)) (node (lf 8633913991695816810658) (lf 14630469704) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12544308438262509764628) (lf 74774038741000) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 68727329366077) (lf 7453313361573549899818) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5570207763) (lf 14362001432) (lf 5570207763) (lf 5570207763)) (node (lf 64325524299827) (lf 801722103908155412) (lf 64325524299827) (lf 64325524299827)) (node (lf 1827031) (lf 828743699055018004) (lf 1827031) (lf 1827031)) (node (lf 3326229) (lf 9002839868166017318962) (lf 3326229) (lf 3326229))) (node (node (lf 14698111115) (lf 1134999473396023336) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860085) (lf 1044940128319766570) (lf 68723570860085) (lf 68723570860085)) (node (lf 13282128667113555558440) (lf 882786898073387028) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3490125) (lf 891820484533469252) (lf 3490125) (lf 3490125))) (node (node (lf 30239724199943) (lf 819750793317351470) (lf 30239724199943) (lf 30239724199943)) (node (lf 7181295691) (lf 1098986069003329604) (lf 7181295691) (lf 7181295691)) (node (lf 16577880243) (lf 909830483788398628) (lf 16577880243) (lf 16577880243)) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 113262784528408) (lf 1204363) (lf 1204363)) (node (lf 26940786663461) (lf 12214255668) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040714443) (lf 115455097012306) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 1098989367538040868) (lf 2023543) (lf 2023543))) (node (node (lf 13624500363) (lf 95667175669776) (lf 13624500363) (lf 13624500363)) (node (lf 61026184060967) (lf 954876376337989704) (lf 61026184060967) (lf 61026184060967)) (node (lf 15101255893) (lf 1098953083654111240) (lf 15101255893) (lf 15101255893)) (node (lf 1007727) (lf 945853783786012720) (lf 1007727) (lf 1007727))) (node (node (lf 83418980840614172431630340) (lf 954848888547082268) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407757334) (lf 12818186276) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990887) (lf 765693306687799316) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 8560136028093227171896) (lf 3309861) (lf 3309861))) (node (node (lf 270363) (lf 1134999473396187176) (lf 270363) (lf 270363)) (node (lf 516151) (lf 891817741525762098) (lf 516151) (lf 516151)) (node (lf 1126030764498567338) (lf 91262686642212) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3424599) (lf 108858899660870) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1220741) (lf 94568939323436) (lf 1220741) (lf 1220741)) (node (lf 31339370061833) (lf 954876376337989684) (lf 31339370061833) (lf 31339370061833)) (node (lf 50033618231379) (lf 1099005865245966440) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023609) (lf 1044926379994775590) (lf 2023609) (lf 2023609))) (node (node (lf 5301739535) (lf 85766739034136) (lf 5301739535) (lf 5301739535)) (node (lf 62125695688745) (lf 860278797419986952) (lf 62125695688745) (lf 62125695688745)) (node (lf 1126021967331803290) (lf 7453331357280361742344) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8658067569) (lf 1098981670956531760) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429642899) (lf 9298113862040845713436) (lf 14429642899) (lf 14429642899)) (node (lf 11511025036863824265240) (lf 127556167467044) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 7315693637) (lf 7231925398996240449556) (lf 7315693637) (lf 7315693637)) (node (lf 3195187) (lf 945857084065988664) (lf 3195187) (lf 3195187))) (node (node (lf 1564815) (lf 11543150636) (lf 1564815) (lf 1564815)) (node (lf 125358554259650) (lf 105015709368376) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040943823) (lf 93465736462372) (lf 16040943823) (lf 16040943823)) (node (lf 3514795) (lf 1044950569519480914) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 1335348) (lf 13356032135) (lf 13356032135)) (node (lf 1400875) (lf 138550679928886) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 9002677715489687502856) (lf 1744981) (lf 1744981)) (node (lf 16980599019) (lf 828755793683021866) (lf 16980599019) (lf 16980599019))) (node (node (lf 1225005489071464462) (lf 95661001654296) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 133603213598867) (lf 1044909887320743944) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725987057693) (lf 9002920909869565952008) (lf 68725987057693) (lf 68725987057693)) (node (lf 3211529) (lf 115454895603760) (lf 3211529) (lf 3211529))) (node (node (lf 1946378251) (lf 95668786282536) (lf 1946378251) (lf 1946378251)) (node (lf 102816351084699) (lf 105014501408806) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638257831) (lf 7305757411287486660628) (lf 15638257831) (lf 15638257831)) (node (lf 3293509) (lf 7748542341442337062972) (lf 3293509) (lf 3293509))) (node (node (lf 417827) (lf 119858310889516) (lf 417827) (lf 417827)) (node (lf 1035941177349128326) (lf 1004413780731969604) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17248952553) (lf 1044932977064558628) (lf 17248952553) (lf 17248952553)) (lf 3441009))) (node (node (node (lf 756683911430455428) (lf 16107462768) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1417261) (lf 116562057658446) (lf 1417261) (lf 1417261)) (node (lf 134704470319253) (lf 6936723444023752441864) (lf 134704470319253) (lf 134704470319253)) (node (lf 114852675792889672658288700) (lf 7453367404769078444074) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12013707411) (lf 16912449560) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286629) (lf 882786897200971796) (lf 33538930286629) (lf 33538930286629)) (node (lf 1585320401457348640) (lf 909808493555646484) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3473689) (lf 9002857882564526833714) (lf 3473689) (lf 3473689))) (node (node (lf 33537051025429) (lf 7896026211044618059816) (lf 33537051025429) (lf 33537051025429)) (node (lf 33538661785629) (lf 105015708942384) (lf 33538661785629) (lf 33538661785629)) (node (lf 132506789404841) (lf 891794097328144404) (lf 132506789404841) (lf 132506789404841)) (node (lf 3457359) (lf 909834883042984004) (lf 3457359) (lf 3457359))) (node (node (lf 88859811084653856798556166) (lf 1080959575597154350) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053962173398212802) (lf 108864469696582) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9224480056519836713138) (lf 1098981670956531748) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p31937 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe9c15a442789f2109a13ac1e304e909e60f1827884ef078c13b44b989ea12e21e0c3b107810efe1d883be880f0ed42034401876a10021ffc3b507fd13de0f28fde865b0e941964331874a0cc2199c3a5066511561db845486df0e8c1b7436987460da21b3c3a306cd08660f08218842b078410a421b83c2086a13dc1e304f50b860f282e085cb0794172445d876e117222bc3b708ad084e0f0821287c30ecc1f0449d89ee1272195c3a506550cbe1d2832e85d3079417442e383ca0b8a173c1e505cd09f60f1827c87c70ecc1f143df87660f7a1edc3b307b50f761d983dc88070ed42014405876a101222dc3b708b5130627a84c0897b13d425e44bb89ea12ea25fc4f5097d3f6e1da8fdaa12b0edc856452f83c64252290c52f0a4140fe0f2903ea0230e9480850e580820f0a243c043090d438e0aa90e18f721bf63f986fca1bf0404098470f8e1e06aa86ec03507791cb63f9872c8e8b1fcc3a250db80ae070286cc5bd0bc1435e30590d5877a1d7c3f650d38dea1fb2868c5670abe1952867c6bd05560702866c0cf019600a2865d05f21750ef61d483bca1930b0c16288b2a18f23c4529833b130911661db8458a18b0e9c0638ffca18711ac7c150c182ee030c0e047c183921f040c3870b8eae1c2a85fc1670cb610fc25650a3a146381467d84651c0d14162758504878b00f41e250bd8b7216dc29850bb89d6072426c8500a173365c7c584691f7942de35386af0d1511662fe8458a16b1b1c3464f6b9ad63dac2348f56a1673b3469c84691dc511660858458a1630ed42ce85308a43148400e821886d70e8c1b5407b80a601ea39ac7550e6942be3548690a15b13d427b8454a157159c2b186bca15309ac1b442d783be0b5a853c3b702021162852c66306d5428e8518d0108c2340a851c46f08d23882822c6c7208942861db8458a13f1f44370c7b30dc1427601d8080a1370ecc2ae83dea13307842af821486db0e8c1b650978746198c1b650958b3a027c13d42b3874e0aca849c5390aed4246157908f8b8a1704298508d87d614e41de508b83ba023c134475f8f661d7a844c0f700660c4423590090de6047a37ac7b30de91bde3b087550ded421e6708ce908ce332a842c51d0a3e19ba7f0c5691fc1420e08c81868dd71eec3f186eb01bd42062d983a1058202f4150507f8d7e195c2d184cf0d02175c3fc87fb0fb941f62d985a50bad41ee27586c30a051a5605580a50d2a015c01450318a7a00bc81850798e621c5a327d05b0d8a1af231ec63d0c9e1af283bc08f04cd41d6136826f08091cf63fa873c93eb169c2d189f4a0e70afc44f5071a0e215142a08f90a0e3382c29e8e0ca0df042c22e431d873e0c72836c6df0eb541ae1d9805901a60f8a834c3211fc1419e04b8400a0cb05bc0b58400a0c713dc7f3802902d2070239bc8030e6d41862758503030a417e3db905d8ff61c1282dc65f0cba14c205cc5950b9102d605a800f0171085e0f08216a0b3025c2014fe183c23f8282bc59908060ffc01086650a6141563308690a0a7058c25750518b660afc2ec504f812e1012826c38f0d251ef63df87bca09700fc3b98028a093196c0b3834ea08f0e8c33590458b6e1af2821c4f5074619b435e50418c2e1a3a81fc5fd02160b9281ec2fd08e603d4090503b8a7607ba81cc559009a0f4a81bc223206b07b4819c06f0fef1c6436fc7f70dbd40c60ec830d052607c2817c0ed016140b63e68576a057198c35e50298d8e1a2a813c6610d15409611e81eca0471b4c3ac5021846e0a040f6501f8a32144c1ef501d8cea11c4306501b82fa048280cc0af031e06540e0501786b207023eac7f10fa940560cc80eb015d404e18686770c1940463198145065d403e2e58434a01b03b403e500b88d603dc09050098a8a0c440f85007839206ac280870d10061ed2802c1210de71c743ec86f2a00718d432086bca00312140964fff836206bc15986b506613ff62de82b28267198425e412d826600440964085812a02ba041c085001a020a7fdc63b0c9a1af27e6c3b51f993fe63b981289f9b167404f84028ee703f407d81c08e473fe439142b1874e0ac23b4c4f90b8e109a34ac18f032a02940e080fb0ed11a4e34986a50d291da60f080b10052063c0ca8fcc8e573b1c2068ec28db71b6c39547298e521ecc3b447638fea1dca369c6d30ec53fe63fa87cc890f0ec424347318fea1cc23c4c40d1d8d1b5e36b87888f9f154c1e846d58daa1f3a3b2c6d50ec91cfe1d8848307811c9639287f70e7d121e2a6848687870ec42a583c2890f121c1e242ad874e0ab27fbc4831feb0ec41e24ff38fea1c8a7f8c3b107853fbe080847d02613fb60718feb8f763fa63f186ea9fcf04fc0a180289fcb050409e80289fc719840b784bc9fc3017c10c4fdf81fe0b9203cc07700f200a2261cfdf1fc20dcc4ef84c313c13f8653484c314cd3f7e4ed8fdd86e6298a7edc16b02de10127ebc6ab0d520ecc1da842683db07640f64fd183c2147c16e821a9def3bdc7e88fd71bfe0bb477f4ef79dee0c0c17582ff1bc53f4e7e9830305fe374a7ecc6ad0d4a05b41b54fd785e20c1c6eb4fd59102203c16088589fa33f4477bcef705ee0c346ea4ef79be20bcc77b4fd39b860c347594fd19bca3bc417d8f229f9f015c7e6c05b03813f2e01f813085170a2c14882931b5d) (ReplayFast.packedGroup 6 0x415e0e49056a33f195c340519d8582175a8cdc74d0df51ffe3ff818ca33317ec25e5197807601f28cac13d0655464e844807ca3231dfc3dd518f85a2412233fc4d7039a19fa351c13b0d451d1e07f82e08cff1404854867e8d4713bc1ce862305a20c743a386a2a17f117424450818d8242fa39cc3b7076a12ea1a8c0d30565098613090810e720d428c6c6230639462e00c8128a313180c08c8d96a1e743cc0c15139a2721df239cc74d0e711c2e0b086590e1606228c3c0490aaa41f28c2c03f015d140e26f8502a30709b4158517f84060abc15686b522fd460610182b322ff06f4198517d83ea0cdc71a517b84d6433e06990cea2f30ce489851778d661a428bac773025d45261d19148a2e700ec8448028a2e342a4280516f807a0f028aac1c90226455485d516d81fe04ba876d0ed083145ae05f80dea2d3448c1de50778b4641da887c6b1221d459e10782db005145963de8500a2c7029c831513d84be058489e416b82d205ac014513d86fa44f28b0c13702b1457e2f890a6a2bb0f1c213515b864e0b92386cfe90e191dee3d3877a81c31ba4070509782da425a8acc169024a06728abc50522ab43840ad51538d4e1abc3485151890a04ba8a7c10108fa04ba8a6c3f5229716d420c51498cce0dac2fbc5f70d790a862da82a0a28f1b5438c514580aa01f28a1c59b04f941de05e85b320ed43b687680dea2831b04280513f826640fc852513d8cb20d4289dc54d1fe944e63cf8490a26f019c07051358d021ff4899c7bd09f944c60e78067225f14148708158a25b01041e0512b855a0acc2e0827a8dd31bf4374512982c2449e0c49125a0ba1edc27f51238e421d82890c06701c63fac282511f8cb60fd4257511d9fca0cc288dc0c10835446633684c0a22f02a40518028a22b0f24311813b09211f160e487b720ba0622310c73d0e2a0b5c31085af0f89444e01f80b085bf199c0b882df06dd4446063910f84d60ac280ac5a30d7e139c0b1865707ea1a0480a84ae8fff1c1c37e81548e1f4174387470b8d021c2c3ff510d82ce12ba885c053042d442636084db0b5242fa883c55f042d44168798152a20705bc25f51018ad20f8280ac7550ff91f6e0bc83908d3743c42eb41a78cb240542d982610fb61cdc3a581a70541176e0bc866d097d17562ed869b0ba943fe06382b0a1fb031c86b50fb812e02da87cc18921ef417c28050f58b620f2420d50f3a0ba1bea878d0ef0a09069e0d38350a1df1ef43f250ed8ef21b92875c0c704d6435e2de82b0a19f171c15850c18a960efa3aec6d70eb942fe280868121531f2c3db50919fd60382846c2311b9d1c463af87108e6b1cd43895089809e01440e0507d80161c427f6cfed21cd06ae0d587c6a0ef037c2eb87e78dde1f9a83ac54321ad14463e485108fe3195c3f85073817e0382830cdc70a86374a82bc6c109be1402829c4671a5541162de82aea07b042c2fe82e68d2b00fc34a503b874e433a80cc03f2031401e2759006a06f0e9c84850218392418280ec02f206d405635f907ca02714f480e50098a8a404a7ffc4f52181201e27690be900b00c484648038cbe4112400c3a721511fee16490728ff3076484447f58b2641da3f9c3b520e91fc627690528fd706cc7ff47cf87561f3a3f1c03320111f860ec903a8f7f00e480a47b3876a415a3d4c03520791d5e362904087fb14ec81041e983b207a2150c3a1054109960ee826484d30774134426783ba099a1e9c3ad07f90f361d583cc873f0eac1e9431f873e0c7a100c1db040107f60ed81fc83ff076c0ff41fb83b607ea18dc39f06350d361ce834c85470e8415141ef83b207ba0f5c1d903d507c60ec81f085b3077c16c4445875e11121e7c3ab079d0f461d583d087ab0eac1ea4441875e1102224c3af0891110e1d78442895f13b4257441989e210623a3c7570e8d1c063ab87008ddf1d5c37741ab8f7e06aa3cbc7bf0f2d1c263df87088eef1efc3bb47818f7e1e023aac7bf0f511bb63df86ec8ea71d543a947218eaa1c82371c7550dc5002e3d9800a8f5f1ecc3d7478b8f661e2a3ecc7e30fc11dfe3f1877e8e5f1f8c39747938fe61e4a3cfc7f30f3d1dbe3f9876e8f971fec3fc47a78ff61e9a3c8c7fb0f211dd63fd87748e9b1fec3a647c590061f1236cc8030db11e9640187a48f37200c3cd477990061de23a5c8030e951d0640187408f931f643f547518fb21d423a4c7d90e911eb63f887ac8e771fc439d47158fea1c52368c7f50da11e0e3fa87828d47201c35147c7900a1a8a3e2c8010d4514463e385108f871f1428847158f861442389c7cb0a211c463e4851083571c540d5470d8e2606aa382c71103551b6638681aa80171b6400546d18da2002a281c1c909d6140c3db87fb0e0a05840c387f90cb219fc3da834f90061d2c17e839d069d0d461ce8350895b13b4256448f89de123a246c4ef091912462778490882f13c420b441b89e2106a223c3af088d1406275850089fb13ac27e44ff89d613fa1e2c3b1078904ce27a8132a15f1ac485750b183c642c2852c3a3214943a62a58e0aa0d315a483450e7839e41ea845c593211541961da9064a0cf0ed4833506f8bfa41ba827c3b5209d42b602a901ea0930e748245059876a416281cc3ab20713ff61d38ffc9fef01047f84fdf8a963fda39fc0430e7d0abe1d382ae856b)) (q (ReplayFast.packedGroup 6 0x6fc5eb902d980648342078bfe837f06fc807cb2916372d0c2e6c40f16750e7e018840b0b9906fe2a983e90096483435d81bf005e0e7c5f78b1b23821c7c38c8b6d0dc21b54910806f0aea109c8074b1b87461f840f682f905e609fc57e8b1b17892e262a983e917110e7e2a983e907560e7c4028b8997f21d6a1cfc02f07d2012c1d1845f17120e7c20585cd0fc207b417c82f304fe0a245778b1b16d517362a983e900961c5c38f87190da61b8436a87cf00e201bc2ba81cb017e173c2e690ec873f117c2a983e9009640b4369839f091630bc2378461162a457c612502d8aa60fa48164b898aa60eac0ef83a3074a0e9c5c48b4f012a09fc13e81ed0b1a1474292871704361b4c38a8019073e17ac24590a1184948861d183a70c0d2e26205809507460e9c13e82750b3a09fc0f6871917121b54908c5cf0ae9479e1d183a717ea301c5a38c43006e0fac8e08b7b0816306c303c0970c0d47062a9828903da1c645fcc6d50aed2dde2a983ab24492b76015920d1fee14cc2a5854d074e0e942898215043a086c02983a30a2a005c13e851700320ba456e8045001a0f045bb91c1180648445ff8405081a2fe25bbcb3f187e30ec5bb8ba708f2120c14482fb1842479c58851c187460e9c13e91c1163a2dec5b38b79090600bc91082fb15de2dd43f091e5202547062a983ab03ba47045a38b431642488424185910e2a2ba459d87e905fa404a8e0c1dd07d2154c1d5802f24462eb462184790b220a2461481ed0bd64702911c1dd0aa60eac910922305f61f8438b92258da61c543e785930b2210542018c14a44748840ee8bab0906164457a8ba30e2a0c443f49012a443179c2f2847917412b765728ae115a22b7455d8ac1158a16441d5855303b20a242f382fb243f1c5438b81eaa43b164438a521b8a3a100a90cc51f05d11d9e07b85e508891b5e36b87668fef1fdc0f6521784ea2d9a90ac27716cd403e06b900ea4271e2c38f400b80161c7a908c6b30372483e23c84bca41b0e941d3920b8ad2017c10d4b5f80660c140a78b5ea41301f4903c0170161481614b80b6a40710747e643cd8aa60f32900c05507c147a62a683bea3cf179c01981f11fbf1c743e48b6388d6182a5adc3a3074a042c2fe82e896af152c8f74b5580863f7a5a8c7d50b552d3e1d183a716952d36869860a9637066c1c84aed8be60b8a015c02b16352afe00f812e8c0f167413e402ba3d22d348f3802b0ca600ac8f48b4d169e08745ad853b0c0e2d4401b87e10e3e1c743af87c916ae0fac55f864b16c6179c305847308be119c5768b55007647d25abc3bd0c962d8c2368b568c0f2d3c30382569697025413a46078c0e117c01e8b4b1fe12d7e08f86f30fc12d2e5a78b4b16b614ec8f48b4d043a15345b18b5f0bce0a3c8f881ea8c0f181c8b78abe8c0f2d6c29d91e9169a2d3c10e802f0fc21c743e483bf0a9a2d8c5af85e70c0e19d45ab51ff87d2154c025839ea3fb00cc08f86f303dd47ee1f28553212547e624990a6a3ef124c8f6c55d07c100ae015864723d947d6080812ea3db09545a743c58a9a12041e2402b8d5a1adc5b1865523ea2bb48f6802b006e3f7c5a851ed96c61ab435b865523ea2bb45a791e9169a179c2a2821d03de1c743e4860b08be47dc8f6803b16a204bc233810116a947de1298b4ea3eb2d3c2c391e9169a179c2a2821d006607bc38e87c90c16117c23983bf16a147a65a7821d07460e94171903f0e8e17cc5aa8aed16c611ac18880330a8a07bc38e87c923d147ce0f891f18c1647963e4871c969f2c6c8f283a5169e287a8f7c03d1fe147a61d183a505c6178c2f9860b16c52d3e1d2834323d247ac5a751ed8a960f128f5c96d0676238a8f2d1e523ce2d328f4d1e5169a2c6c8f3c2ed05f62d3c3258b62a3cb0e8c1d282e30e8e17cc5768b6306222c6a8f1c3a5074e014c109519d8b6646728f0ca2906ee2982891d12303d9477e28f83df08a547760f181e1055d114e229849ca3b71b2c2c485e08bef17ec2fb46818cb21a028c1c029219a460a8ecc03303d1475e2a68ff6a3ab0ac4159826f040e14c28a5c0c12295474e35386b50bc112be3de87550a02067c25751d1805e08e42a28307239f01c48e6c7f703dd472e0bc866d0979030e06180c50051057e0af8188a2d7073c8b551c9839e14128e3c62302760c7a8e2c4df0311470e6fe8cc5046a3af2385c4e70e15470639087129da33b441f38ec8a37f3bac67582351c59412e11c8dce8e170df43854ab19562412c6f682351d5d412e121823d1b852ac66478cb5046e31a24fac09503c6412a4f9cab113ea27ca558c9f50b522ac28dec5a50d0946ee0a2849ca373195c84051b7839a05628dac109020a07024a0c4db09ba13144a051b3884e10c249fc4db09ba135449f51b1801e005c040512f839a44ba8d7c00d002e02da8d6c3a302da07028d5c16d06d945860339160a2b73f448ad518d82764632886c7471ded425e1c69096a14b196c886507782da4292130c65b04c11fce0e386bf20ed1c362e390cf01a60acc3f98205040e0f842134707819e083c15941838e1a037a070c1c70222019c070815a81b305841ce81c703061c1c38186fd0db203640a85199a33205cc17051a9809208028d3c43506a3171c1a851a5a19e10d28ccd03f23320b8a8d1c59b04f5468608881c5030d) (ReplayFast.packedGroup 6 0x8943f0802b0aaa0e8c1d28b9f05c52e9e0768ae4973f178c2f98b9e87fb2ddc01b802b0aaa0e8c1d283a706220b84171801f0bc614942f9827d16f62e7c1fe8b94973f0ea401581db0e2e1c542c88c4296ef0b3c1d183a516ee1d1c8e0831115f92dde5ad8be1075e00ac2aa822503b60e8c1d283a705c21d1c171801f15fa178c292803304fa1f845b687170e2a16445f74b2d96da2c8614d8b8496370a3c1448b64960301bc84f857495bb1f342ba4ad985722862569c5530ae92b16029919688ff0b0447041bf8be2428208dc30706222be2015c02b074a0e9c56e81bf2132093c569811b08fe2b1456c803700622aea56ccb1b074a0e9c2af821b0032003456c82ff05da48945cc8bad033612140984ad98a8e0e941d39099043a07bc38f875f074a0e9c2af821b0032003484c824f15b245445724ad9874a0e9c2af821b003200349068ad9180e0f9c59083bc95b30e941d3855f043600640069150958b11fc08d83a5074e157c10d8019001a45445fa47538a4a09f223fc11b15a611fc3238bf488ff0e941d39099049e157c10d8019002e0114006821d0ea611fc3fcc647163111fe01b8547060a07bc38f86f50dc211fc56c811f024603d407b817d16021fe45624ad9829e2b62580c3a3074a2d6c17485f3185111fe2a3830516020eec23f4b018c8e2b923fcc06d01ae02c23a9c647168d046e56983a5074e157c10d8017008a003484c821d049e48343a9811b0a861fe45968abb15d20f9c018814f08e6154483683bc8ff30c1c3fc8ad9029e2c041f38a288ff3150c01b830703de1c7c37086f50ff2035c0368ab708e6047c07a80f7158a2d6c56a47f98a8600dc18381ef0e3e1b8437a87f9156e11cc0918ae182fa02c23fcc07107ce02c4580817d08e6048a08dcb29159a2bf42a28307005e053c0f7871f0dea1b8403680d7016602c413f817d0ff2046c5f080f516b62e6a3a9cad3074a0e9c2af821b21320874127875316521514566802f060e07bc38e87510f922e1400c800d17ca0c1c2a28ae1173e066c5e2828d16ed2e7e095845f025611f45f08b898bca182a570cbe502fa04ac22f847d17c21794273860c8ea70e941d3855f0436006400b8045001a426410e824d049e4834590854315b200c457083bd167e1d8406b87210ea618041d183a5016602c413f817d033607b48868b2716762dde33c838695c30f9c5ff840f18052b6656c840f15c12cfe01883bd20da01ba590c45f025d2b4e1d283a7213209345d883a5074e42641268bb9081e2efa568c47b21411cd62c98735211516862d08c42837f2b740df8ad10a7614e45944ad197d6151c59f41bf95ba06fc015496981da465a3e1c2c114211c468f589688b9b0e941a14551809601c223fc033029e08e48e7439f8be2040423f90a083bf003400c812e837f06fc0ef92250aa20e7c59f82fb174d0e7e58d9225241a0e941d382fb006e2e7c5d583e5073e084c10e922703da0a3c5be455196520bec5cd41dfa41a077c5eb8beb16522fbc2a98551159a0fa411e802f242e07ba2a8d20d17ae154c8f1821d170a0a3c2e78ad283bf06fc9068551205a1f0c0ef8b43006e173457091e3043a2b422e6c03707ca08f45c483bd0b4311b461741df8f8617342f383a3074a0e9c61d821d047a084c10a91e303be005c28e859104fa2b022a8c1bf0f860ea49068711165a2e7c60181d9006e2d6c8768bfb043a179423381ef0e2e1c7c38e875f0f92201430685510b421c52388c3e516422d6c876821d0e222d0c612803708ce2c768b481ee8e2343b410e8b5b07ca154c1d483a3074a0e9c61d8b370bca119c5bb821b0a3a147c174801f01fe09f45748b1d006a07742c8871107792dde1f283a907460e941d38045002e006402982e915761494402827d0eb22c740ee8b76a1db0e8c1d283a70426085400c9218987700dc568cad103dd06fe0df8c3b22be43b290bc7190daa15d42e78b84a42b012c0a78070964348341d283a717362e7c5908bab006e0e7c109821d244e1f82876d20d07460e941d390ed238248945908bab006e485c28e839f0426087491381ed04fe0a2490a5227843a154c38c86d50aea173c5be439fa42e147401b83a3074e005c029827d158a2d9c11e839f051207b290bc03707460e941d382150436087400b8053158a0e7c0f6827f0512485a912c3a3074a0e9c911c2e305c2147c8f3c019043543b61d183a521d947061d183a52381457e1d183a522be47065fa8aed1735457e90683a3074a0f94876cb9f15da301a61dc3a3074a30fc5768ba6837f06fc3e18bea96d3025413e47c39876103c61541bf837e403c2a887c3159a2fbc8f1824b043a2e145d8828f0b9e0bb4569c1eb0e321b542b947c3a41a00dc3e18ae11806478c125821d177e0bb43f08ad18e321b548fd47c38f8608748f18ad08f871f0c568c40f15b11f0e01b8551074a0e9c029821b0a3a43b40f687190daa15cc2e7840f1719077e2058037075215440ef83a30f861c4c3b2872115a208743f081ed05da09fc144915f0a5e2da41258ac095a348341d283a7042608548f18045002e14745688ad308060f9420a87ce8aa348341d283a70aa2154c10d805315a1457e35983a30d760e941d3827f21da14742cf821b002e09d2876c3a3074e09fc147828904ee2d920dfc1bf047a403a0dfd20d23ce))) (q (q (ReplayFast.packedGroup 6 0x234387815e8597151c01b85e705960c640f8871f0e3a1bd43e487a90c1a139c617431996762c845bc42cb9676151c01b8b37163607c214fc7d515ea0c445d641fd83fa0a7c58a82f917550a7e16582f90e2507f62a38037053e1c7c37a82cb03fa03d418bc71317550b2e586840f16290a7e1d181f104fe185c1c941fd88be0e8c090817d059506ae131845f201e046c01583a317362bf401982f901ea07f418b8319053e2cec5b6858d17de0a240f8871f0dea04840be81ab17ea0b2e30b8394835700cc08d8b9b01ea0be459d8b6d051207c438f86f50242047c0e2871b0e761c743e487170e7a16441b88ab30056076c1cd83a70bce0b64306901306920d2c3398189170a06ac42b8703043e1884165429f97362bf417c8033178a0a7c582858d8a822fba14fcbc517362bf407a82f900660a7a0fec02b184a0be401981fd178a163450081e88b1b03d414fc45f0e3e1bd4090818117c907f601982f901ea00ac2c681fc84c70a7c13187f915f91c9600f80b28c0b15142f381ef05ae1cf438b41fd8c0a1c5c0f7850d0a160b5c39281fc8c0b3fcc39e86048ff3403c08d8b9b05f20e9c4fd802b0b1b2cec5964263853e403c08d826315d2098c5a3858d15f211bc23687f916212be61318b470b1a2c342398c370c8e30aa2c6c58d161a00ac2aa82250a8e00dc2368b190c962be418a82ed03de1c5c7f98a2503f9163601582250a8e00dc17c846f08e607bc38b8ff3186e192c015855517720c542c681fc968f2cec577846f16e9098e59d826315de2cec5b382f914592cee14a8b4e95cb2b945d38b08966f179c8f847d585f60be458c42638faa2c545d58547006e0be413181f116430a045c842638752098a3eac7d5081e2c3216ac0f905a91f561448547006e0ea438982f903e2098e13187168e27103c5d1458d85362e3216ac5eb088d0a7e807811b053e2e645e28afb075200dc2a382f903f21c5c5e882d508162f24910826316d50b5657d846f1799098e01581db07460e941d38a21144e27f416a826283f300ac0f7821f170107de01581db07460e9c16a89fb03f207dc38986d10b1a021c13e429fa01e046c14f8afd0faa280613f8287169e2db23eac11b17360bcc01583a3074e1f545b68347164227e23eac0f500660bcc35986ad24422e7c5ed8bef0b1a14542928b85075a150458287170e361c8439e87d5140219c434685ab0b9e191c5f54b31862a0cfa500c02b03b60e9c30e8bf50bce19dc38982d703f22802582c02b03de07c410f827f050e2d3c5b24a2585362bc214fc3a3053e2c1457a82f3144e0d1c5124b05861628b214fc29f15d32bd42378ba2853f00ac1d282f3053e2894239846f15d20c5450f4ae995d2102c621864b177d2ba65ba92211836192c5da4a2595de1f5e9108b0508162c5214fc2f3068e0e8c1dd8a24853b1f243eb41ab80560e6c14e829f035523161d28a1e8f17053c462460583fa143c16b43fd81da2c2208dc11b07fa2d6c59b8b2907460e94170874705c603cc57485e30a4a17cc5a38605167619d45a1460588d22d0c3c587ed0c091e2e234878b088e12a4205904f16612d367f981fe87fb0ff42a1853d17dd0ff61d183a5180614fc5768c4282370b3c08d85470a8a470208dc3fd17fe2f84603811b169a3f7c5bb8c42969b00dc5ad83a3074a11cc1888b4d03de1c7c38e86f50f92182c2f182e901e6406c4dc4b4d862211cc01b802b03b6087c5a6827f18761f8a5a6c0b5171605f42f28b4d20152e2600b80b2961300e490449b98022007c058411b962240345ad8b09006e00ac110811b15f60bfc0f7871d0f9226e458c8467171126e61d183a50be60ba4008801f016206cc0dc819c82372d6c1d183a515da00ac1108335161200dc58c811b08ce17940f7871d0e361f2439d860d15e200ac11083a718422d3c577829b050212244dc4c21805609fc14a8aef162a0a6c2d182ca980f2f8401b8bff16b600ac6038335044230845848fdf1632046c23385e523e207ba610c02b180e08845f08037060a07bc38e87c9185200ac01b80d704420c140f7871f0dc22fec61085f3174d30a62398c210bc6182a610c3a3074a0b8a603cbe117fe0ff4614902d006e2d6c1d183a518422edc6038aed1785308601b8b5b1fbe194c6108c3f180f0c4460381eea05b2c44806c65315f13f7e1d183a515d930ee6038b8a985300ac10f821d074a0d0c5bf4be197fe2f8457e4c25843e2e12603c5e51fbd2fee024814f00d92f860158b85043e00cc5ad8be117f609fc0f6871d0f921c7c37a87170f0603dc601831108d61794805860d088e134c5f24c03859e47025fdc02b074e2d3c5b6828117f52ffe1d183a50e8d098e0fc82630e292fee14d89b497af07bc10f822116fd2e7e1d183a716d12dde2078c3687fb0e8c1d2874707f92ade02a896887fb2ddc5ad83a3074a0ff45848ab708ce2f5a55bc3a9005615541128b9f156e0fac402875b0daa424a5ebcaed16312e7e1d183a505c22b5600c8ac1807240321fecb77006e0ea4015822516b60ff43f0871f0e3a1d7c3e48ac108e620141de83e517122b545fd8b73807203b48a24ac1806e00ac11287e10e3e1d7c37a8b9f15820e8c1d283a7012a09f429282e295830ea45ad83a3074a2dcc5bd80f708d217cc090880505d205f45608011003e40ba5cfc0370056) (ReplayFast.packedGroup 6 0xbdc1878de11676341a90bc6b10082485c90f52378a2e145435886b9243e025413c80b701660aa40b680ef06d646b4191922d82060b9290fc36d235605d405b4add95ba173c166822b13c60a441428da323f236ca166c5150d621aa491889550d1a0a44142854d1be636cc2059005059a37da56ecadd1bfa08ac1218dab23f236fc141921e95bb37f428a85330d621aa44a482831b7e47e404a8dab04f2155414c922d0d1a1534705923518ee0fac5bd8bcb1fe60b1c56e4bcb80620fac0248b7b179601ba916d22d1bf948d60769233807202ca166c6b1083e0b34201523192aa16a44d8522f883e4162916c993070225b2915c139225d48a602a83dea44f2a741c08a34a15b108c85651f98a2a144c8fc521f8a2a144c63b805322160e6c15391d51bc236fc90ec34713a9486607a8c3ea42f0a9c5e25215858215d28fcc2a7042e005c13c51d58d620da41b582a7013609e213bc2a704ed2bf628b851306420e6c00c82e88d2b078434a4a2595fa289239ac3ad0e69460e8ee9182a38b423c8ea5157839a455a8b3c1e522cd44860e591208de711943794bfb845a2fea302c2fb0c09280629a8a00a373131c8dc4b5f848a2d7a8adc05b22b546f635f91bca31307248e2467f8d8219fa8b0c1cb22c1069e1bd81a6a29b13948c4450386ee140a80ec10720391bae0e786ea9fbf13247ef4bf58a762fd2610c033184130ee29c8c3a95670e8c559511f81824532837c167223d2de60a0906e8c5b00bc5bc434b84620d2a229c62d08a5201623e91f887530ea440247f583ba1fd23f1c1d90fc53f8e27a8fe2a42320b415b883aa41b07940f19209872647c61cc816d06dd43ee02090fa966f11ac59b51eb956208cc1208c74a3cb44ac13a51e38ee604c28efc03b025d2cc611082ed1661473e1c491c184d62b928ddc09501220ac28d4c5012322106a225c44b22bf05bc25e5151807a01f2880c305061231e2877c06b067646da876c6b50d6217fc85e50e780ba0f72869c019027e477a84ac56107bd41e602c81c0a0df0824198506d9562412e11f8245209540be0e880c5038140b616389d6a05711b42398d9283ff15540ff4d419a820bec17c8d809a8335041888f0a9a8b40ac78a83111a8940ae17d82f91b3540960158223043e2b0a80ec1bb03723d862fb82e69ea307841d9856920b53d367a6840f08163d827a6cf51081a3d3280dd01b203a28b408888f4a03b046408988e2a03722f448c8117125d40362df85308dd70b0405e86eb21cd401604a827a9fdb1aa4358868a9fbf058c6334fd18392061a633c1c903112cde0198311166d0fde1d586d30e2a0fdc1e84c3f8bce0b5a61dc3e521b930ae0cd8095052a4612614c5f306313096019900503dd308618281ee983707643f190790fe9300e01692148de70c3c601411f8de6047a603c19b2309300e0c08679166d2fd611e81ee97c347940f7411f8066047a5ebc1d90b260a0490f4bcb9fe61b7258ec03716392f260cd8128978b025413c4bbf86420b8a5dac1cf1fd92eb60ee853524392e9e172836e95fb11ec57e41f9853607e25d0c01f02612e7e024901c970303fc0944b7b8aaa012411881fe96f314ec8124b778a7607b25b5c53907d608f42bb4b67a1de175a5a3c5f3167703fc17341fd8a8e07f259bc5e5162a402a596d0e30a011176292845c96430dbc1ca4b1b8be60b9a021c043090604ba58ad0d30c190a8606082a08bb343bc2ec4b118fee01d2586c3dd07b600342898ff0960b0a6c0ff4afd8be2425257dc10108ad2be61db906e95eb0c440f74aef80aa0f72574c6c10d092b96336817906d92b460f08254956b017c8804ab38d8e40aa512d1b515a12806121921093f30c847e882e4918b01340ff485790ae0bec17e8c4690af312c1888c668ff31e0c37846d78dae11023ebc66109711f5628f82188e7740140f847278b3a1012389c2431ba51c3e0b784c08ce718a4253462186260b922c6c35305cd0f462a983e900960f421cdc32104310d2e2aa91a88693154c1f4857686330c8417243178b462a9216cc1d90f1a1e0c39087e90fc616a430642cd813a027c1b642cb8c6646ea14fc5150a2610741ef8263802e100a0fec03703e107e60ff82cd0e761c9a0fbc03f026206ce00f80b68357087c0f6415fa01e046c13181ab02be06cc0fb81f905e60be457d41f983ee151c01b845f053e2bec0fc80f50e2e1c7c3c186f50242117c23d8bcb03fa2f3214fc1f70a8e00dc22f802b160a1c5c38f87830dea231418a829f01ea048432582ca853f00ac1d183a7063107de2a3803715ea2e641858b050e3e1bd416c831683670a7c0fb8b9915ea0b640d981b9033a246216cc181174507de2a380370752117c1d182d916322f5407a8b050e2e1c8451188c5068e07dc5bd42d980560e8c1d382d915f60c663eb8aef068e28944fc42d98bce151c01b82d923e207e216cc0f50bce151c01b8b050e2e1c7c38e873d0dea1f2416c87a906fa183218bc45f024203dc23d8ba085ab151c01b8bd700550b2e22f847b176e2ee40fec4d105a9057e80781ab04c6046c59d8547006e117c0fe829f02be2bd45778b1516320a242f391f282bf07f414f8b3b06e2151c01b83a908be00ac0ed839b062e03d41658b7b156a310c14481f10e2e1c7c37a8121023e05f40e2840f15ca01240a486d10112)) (q (ReplayFast.packedGroup 6 0x4a1c6dad2a11b6a0f9c6db52b793224ad611f822718c14aae2e88e15255641aa957ce2d18ee0fac70552ab8b8e145435486b50caa1534954d0591c0541f67a38cb707d63cb270ad07d01da4aa26edce1519fa0bf46ed52a9a0fa432413b4db59b6a382a6dbcdb7050a384a953ca7b058e22aa057c093015d464e04b80b2a19348e401c80af24721aec35c80390f7e464a44cc89921920b1c4494db5850a36d2952ca7b0576283283ec65320f941ae83582bb058a257a874ca7b058a261283ed0e90ba209dc954907d04ae4a942898515178a4a9a952c51304ae4a1c83e82a71b7a29ea83ec2bb04ae144c943907d255e283283ec51304ae4a1c28b85150b8e031c10182a725424a940778dbf03ba416470e8593011e499c6f08e2d1c26154c02583ab0a66380c2a6873f1c624aac2f3802d01ea41f2956c17906dd2aa62d48aa89c07380c70e8e0b081238a2954d2a9255a1742959c05f042d4ab6956899114f623f403592b198c208ac63a52ad8a2647e4953526b80b649aa954c5d121d209dc95482c50576144c4c2895f255a075480b92af8b4e49a2956c2bb058a49cc4af52a9858a0aec95489610b8e4a0c0208431094a0f02874d0e90ba14a9e9538a7aa55734142e78d06a1d343a493e8ad8a553144c8fc92a7a50e36f69509269050a36f41f48db6a1d30b1c15d85150a264a9c93e85c91142108c2d390e8a54f144c16282bb058e224c44f88ab04ae4a1c1539269254b173c1428dbca4c702cc06592628e4715545bd87230ae94a8e5e292a198ee318e1428c62a53f215c63c526d836e49b4156529d8f36496a66accd519da0f94668529b80ba126c1f0528d86aa0b9a913c3c91f3d2b6656c88b2a2f304dc8bc5017a02e0f8a835c991056e286244cd227219222621f1c5c70d761ae41f1906b002e4a3294ac4e11b29405e2e386bb0d72126c84a8017019e405a93acd752056366a939c5c7086137a602980510665379e0e685048ba317444f1494b86de0e422e8c94b253649d42c389bf11a649642e380630a96152494a8def1be2379c92185d11bd249cc25084a313c2276c2399156a537252c93a85871296275c4df88d3252a31a494bc06b12914a5619e8948a4ef379c93b8c68a4eb4a5493a8255252e4a66076825ca52f49244df88d304060ce44e85295a4ea4a4e4a489bf067a234a948c353200902be0c980aea49f00fc9275241826e44ba874d0e9248231da947d0e918ee0f9c70986bb0d72171c84d8017019e4a3602e9017a256405c1565289801a4a12935c325043127ae2d189ea9297194c4a580ed24fd252e289894b0b9e31d49358257250e38444eb83e725123822945ce1b081a389a944c54d24b94a1e211805f07bd4a160498193016d49ae4a585cf18ea49ac46952838c96153a4a5c94b250a108c941528584ae145428985c9040a4254941d26913ad252e7168c770486144c92c894b0b8e49a41f583db07be382c2509281801a0f0293fd24924fb171c21a52699c5a49a463b5239801e48e293dcc7907ce385293cc04b167d49de1f38de8a4eb37bc2e78deca4e727644eb83c913b925464a68951129549c619d8948a4df00b4636526d86b2026c895495187922542935c94900d6275a934c3e91c25499e35d86b905ca0b8c1aa8103038149962d189cea4c7025415652618222497e8718504a4bb3fb490b525b8792124292cc949057e26d292bc19b025949561f483eb1ef5427e84f806ea4a7129421c52518d621aa4101868b24970a9c35886b90d521ad41c9839902da0664925903aa49f066c094924d803e02ba3ffc111038a1ffa925d22d06dd49264da82c11135491e4ec89df248b133c90ec3f51f6142b64df860313b509de13b90ad243a15242a68e090a2a48bc2058e1aa43b1ac4354868d248a4872701d2471c0e103470152478816103c70c52458522278c1489216a43b48746fd524380aa426a913c2c3132148762a585152439487e44d82c91291255e2d18956a42f168c4f250ad84ee145435886a91bfa490c34690ad1bde38c41819217243e0a0c6df809504f20a9c1299227058e03b4451521784ee37f492190ad1bde38c435486b10d1a487c1418dbf23f236ac11392171321487e6f7921f1c61490e2a48e2ca4830f9c709523b818e0ab290bc2c5132619e471450ad84ee194c71642cd8f761f642e942778a2a15b413b90ad0b9e485c14882851bca36cc04a824104f20a9c12a82cc94a316a452850ad84ee15b428a90ad247615347058dfd1bde0a0c1208dbf012a09e414c82a71b5609544c882c71796224c0768c76a4771aa413b856d247548fe4fd8381143542b613b856d1bde09044a4825d215a384c91f854d1c160f944eb523f8ada48f6354923b8d6a195291bc2a70b91487e18189be977f26fc56ec9d506ee279213bc56d0a2a2b7413b921705220a145df8db2a43b37cc205922f1bed485e2e789e284ef2b742b6851504ee37f41418dbf177f025413c82a7246a095a13bcadd0ada485c13b8bbf04ae00e491b51d5812a02ca5dfc5170a2a144c35891d506420b9400c817104360a9c1b642778ada145413b82571bfa48d4802801f1b7e2c6c90e42779bfa145c28a82771b7e2efc90ed21d1bc1485e56e856d0a2e153c718921704ae00f491b921ea473005c03e52179c6215b42a785170a2a485c90fcdfd137e) (ReplayFast.packedGroup 6 0x3e063998f278a3609dc0438281051e056c28a8f2704ae4a945e28cdb8a26323474a83e919b53c9e28a85130b9209dc0438281051e152c9528515178a323474083e708463a1a742c51b0ba22f5c13b808705020a3c0ad8e8501da0974129854b054e36d453d4e858a36174413b808705020a3c0ad92a501da145412e82530a962f146dac5131b69336e9438e8697af2f5c28d815b0ba209dc04382bb19b603b42c38281051e0a3428b82571d0a0a9c30a92511cf933763b9814699170d7c0e04bd799160cd4043851b04ee056c2c3834119ba2f5a749d157225e04dc09c8a1f14b2045c2508a5697af073436182bb140627ec09b850517ae1ee403186fd0e8a095c0aa81f305f20c6a66ec5c709f610c2645c0870576146c13b828d0ba2056c28b85150a261aa435a85870caa095430086190c2a3a142e48c8b0576286c35f81cd19ba42a42824e8585020a3c14682a70406492c73e4cdd9422286c26b91bc99b7145428985c9191710ac50b4c1b8d860b342824b11805e2c425fcc10703812f5e361912e8feb0eec23b4087810e1cce07685d0810f278c28d815b04ee17442c3808683d73c9c2068f28833f15641ea4087843a14542898257010e0a645e29287245e275c0cf85cf0e6614cc01781ed0e3a1f240f587f5075a14cc01781ed0e2e0764047840b081a3e1c02083c11f3a012c36889b78e7e11e46c980f71f7107ae7ca83e71f02153402083c10e7e3edc23c8d871f5e3eac18885e52025067e299819f191a334c6758cdd0756154c1f28ccf0a9a01041e0873f19de11e462e8ce3062217945eb419f83b214cc0178f9703da0eb438b819f1d2a3e8c047804b07ce1b447c6804107821cfc23c8d9901ee3efa0cfc3ad0a6615bc1f483eb1d0e3dec2c9854d00820f0438a8fa708f217947cd408784ae035c10e85150a264a1c91781eb178a26dc0cf85cf010e1cce66d840d19c9021e299802f010d067e299819f191a334c6758cdd07ca333c2a6873f19de306c62e41eb8a2a48bc289928703e614cc15381eb0b9e2fe40178733010f07b438b871f0e621bd40438e8b0feb10347494087805e16443fa82671f2a021c1f38f810a9a01041e0873f1f6e02dc23c8d8702fa3eac188900a97f3322c66d87f50e621c5c0f680370066333439f8c5a8e6700bc0f687170e3e1cc4370806f00963a143fa8f9483d71454917853303d649b48fc8cd319d633742a987f517f21cca0f5c515245e14cc0cf91f919a633ac66e83e50fea333c398854d0e7e1c5c6778c5d062207aa0cfc02f03da1c5c3988f970fea067a7cbcfb507d23e5a936c02f03da1c5c38f87310dc201bc0258e870fea3e5a923c02f0c5a0fa40259032a44f0514198476d8ef21db290ec03703dd2d365a68716a42f006403e51f9991a0a9c64251c785f239ca81dcceb1f1a0f9c7d14b51871a1a4238dcb510e3517462e8903aa2673fac06d48c58ab2231281dd27f13c53f7e7c0840f1f5d215e083928c87c74a444f241a18ca64a0a0adc2770342056c162913282b722640d08277051a0a3c1408857238e41ac2e3851520b2056c07689070b8e145482c89870d6226141f1926d097e2634268921c87c7144c0f991f91fbe4a1c81d854b033f3a1c1f48e9482b7171c4c381d5018e146428986bb0d621ae405080a702b6067c0c98993038212fc9478fe7131a0f8c4c58985099e489a8e3c5151cfa401483585c70a2a1ac44c390591ec60fd44c68179097d44ce0f38a34a07732348fc8c849fbf144c8fc8db5a50e323474083e71d0d215e6da81a08c37215c62f82f9195506864f192ab113209dc4a48233046a068490b80ed196d067e06385190a261aec35c81d10142029c0c9838d0382056c0cf41a193c63f7c13b8949046a087c11b889924b244cc0d0891320761ac4354868b0a92186c07689db09c6339281dc91306e249642e389d903aa144c4f283970b4640544ef8179207603b464251338d621aa4899869113c944ce44c8277129208dc7ef81d5046a087c1199133122649642e389d90a2a471c1be89d501da48bc2d18c8519ba47e41fa8ae513bd471e07685a3238544ce35f92590b8e031c28c85150d761ae42d680a1014e056c82c89d10b46174c3ef8745238e27747f381c102de491a7efc8992266278c28a86b124b227842e386c3215e0dc40d089130392416426e85010f6e41746338fdf02ba12fc4ef513384ee25244f1823713c2279436185ad0b46136c2e991330fc94aae35886a925231854345419fa51e44aa0c5c18b033e063290fc03303d90686063851903a20284053834302b71aec35c8fe5235a07048958169041e00a20abc15b0342055a0c3c1a5030d40ee35886b90d521ad4935903a86a70d4c18882f91d2e4a4478b43539b3a348417d900506a6351a82fc4df20ae417c0c648999132487c4f145038d82140a93ec3df019e0ab2864d2b300be171c84a45d1a4fa2b6213bc5d101da09dc86485d0a5530b1c45652a1850a36c2939c17100f138564638979067225b26dbc241044e36a26dad27320d5174670a85d10a2a144c6db825304ba152c94392a1254a2f146da52a18a9614542e392a895b32b6416382bb113d4a3e02d8218a02f405c65a822b18f9405e12182291c8d36de2e88e1504ee4aac2a590e920d6226428980ef1b6e405c94792770b4e4ada6dbc51323f2)))) (q (q (q (ReplayFast.packedGroup 6 0x4aac043844b11fd021e955844b01b6021c2dd85bd056e16142178a81150a2a6c53e80c1146e318435485ad0d6a18643ed4c6194fa073454784d50776045c27f87b90f2611dc300912d0a9d2a0604385bd14351f6e32a83410942297c3ed8a94856f279450d82b713252956837877b8ef6447a507c1171215261e09b90ee91ef045c089891491e741747e847a3818204ec3d1444b810e036c217844a8fb704dc3d14797826e25e228cc1f304a90d3632c834c892345c4340444b8a32021c2dd85bd089623ec36088e111e223cc47185a909b60e0427e85ad0f6a1edc3bc87cb22361a741e488f5094223da225c44b010e177428c85bb0b7a1aa42d686b50922285c53c8a83146616a406083810fb61a5c4c384e10776045c30187970d051f6e51986a90b5a1ad43ed898795161864250865515220d0409c87a314b51f6e27083bb022e180c34e879788ee1e5c3fe469d89c2180c3424491810e16ec2d686c1039a283c2d484db0a021ed43db87790eea12445158a2922360f2451784a10fb628b2248c6c1039a136c28087b70f961ed43bc87b90f3e16a435886a90b5a1ad41c0910923721a14340869d0c02180c32a8335068231844c3911b14aa29fc09b84a109222a024c3c1cd0a021edc3ba89871d2531865388a7714c2452c0bc83f3097d283e0e686c10b7a283428287b90f3e27ec2d486c10b7616f435486b5070236a450786010c06195450883410942280c88a8a1292a70fd432b84afa33e12bc3fe444b8a32021c2de844b129b231c15b88e08897021c28c85bb0b7a1ac44a28953056e285c0e686c10b5201ac338923f13f636a48dc833d1f2e180c50a894d122e284409c844b1425254e4a9898e930f0f9c2094953839a1b042d6895f130e25b406085a909b60e048d48da90792180c4c584a113111e8e1e486230f45254627083bb022e180c9248154928b261415b8a0c8a33021c06d842f01b6021c2dd85bd0bba251446985130d521ad44a886550c323a0412a825d094e014c07480f10a32051410d4951866a0d044eb89e10d82073428287b50ef21ee43cf85ad13b226d44df89d10182445420d89dd23f212844ed494591a6021c2de89d70bba25244f0806b0a261aa435a89450caa18648f584a72216489c4a8833d137d25463608e92928b021c2de89d70b760cd41a1894513c2021c2de86c1039a14143dc876f00d60cd48ab810f0a26192c0d083b912a20fc48858237045636b46d586751b4d254603586c1039a14143dc876f07e208dc1158c610642186c4df494f846e087c641494d8d8244ba4a2c5ad128a25347d380c112a212844a74951928a25344a9895101821b040e691a89f4f136c4a9494f92a6251c4a786c1039a47e48d44e81a50e48a412b4da989b6073473943e3848608a411a8da881b7036c45580871f4e0f8c2de85151d020a3c8e687992545473604385850b7a1454289806304ae4a1c5e28dbc9d03021c7d383e3239a16f428a8e810f3231dc5e290ad85023232740c063010e16142de85150a26095c943926905022f1474043e39136036e04391cd0b7a0f8c15c88e101b627ea3edc4e10776104a06dc5bd0b76283c05f81cb0d621aa42d690ad1436283403380db0dca1de420c83f307ea285488184bf0fb61a42856c5bd0b76283c05f81cb094a28345088067022e180c27083bb01b611dc3c886e68f3348e491a43e3a39a234c1f189be8e03014c03e43e383961ac435489d700ce12941f189db0776045c85684e108ee1e64251870113ba04e40a9524988ee1e4437d51f9839a1b0428287b90f26045c26b860322ae0f9c23b51cd810e46f62dd8432a2731ee43c98474a153007c00c80d4a0af1ee43da87450e960c6c14d834c9fff438c27f4fb583963a160888e849f4f021c2de8fa39f463e9c44d82b7113d3e9e4498fa39f460b0c15e89b49f47252415c895e912b228415b88949d0316ec28985dd1d2a0fa41f58e871d020f6c1ef849f25013e6e0a283329f2f04441c1905709be1ee43db86fd20ba054c0d28fd09f030dfc088818da24a0632793c2351a093a161c1905e9ce745c45744ddf99b62f5c1f4861a9a8b04ec24747c18f82140260dc243046a306a66dcd451837336c60d8e2e8c37186c94f4c1b85fa0c446ef47a3a272106a28cc51b0a32145c35d86b90d6a12748da80791ffe116a3d0c1cd18351dfe09b83c90c4612443d087a30efe1c0487a81a302b138060d29020999b382411a8ccc9bb70f245eb4db58d8614126a0c6c309f9336e6a28d0497af35046ed47338776138c0898d728dbb2b6492489e28ba341ac92c89e287ef0dfc49b435387d60fa470042d38222062a043c733010d09de47e82bb11c1056e8e6806c810f3c9c28d85d104ee056c043835305a6161c12b42d3851e0a045eb80c70b8e0a3406b821d03b2145c28a853303e6093410282a7040647e484a8e7d1d2a336c0178e8700ea154c36e86df0e322fd4529922f01de499c7468e7305a60fda5ebc5c704ba094c2a4854b03e608141538e9723f2425473c8db523a2012c74343539f02146c13b815b0ba2021c147828117ae3a147cb824b247601dc063851b0a32145435d86b10d7203ac04a900513ea01e40b881c102060dac51a864b06a53e5e2e380d7043a14cc2c3825703e6081415391f9212a3a5466d802f1d0e3e56025909f15a5) (ReplayFast.packedGroup 6 0x239a422c59520b1210e1c28a36908305f405a483f89b23ffa41ac8a105862582410c4dd21f1205e67882851a0d205626f90f723111e7e00b80cf22551df60898970891b0a146d943ef851e0a0469042eb89ba40820a5c881058a20ba05cc3ef094a278404380b905d60fbc2c485b90b7616dc41086a90b5a1ad424686550942184c30b879f102a210c3be8835029607343608852891b16b441080b90b760bac1f78341094221421f7c0b9091a0fbc21784a7094627821f7c48d104202e42dd85ad11a6276c4f089d7094627744da89d91136072c03383ee891b021c05c82eb11a616dc2dd85b9107e13ec253881713b63a4c24648178d6a2de48088145212a205c24e483f91a60cd41a089db091b07344e889bf026e045c26a8ffe85d702e424682eb085e2782175c2eb11a602e42dc85b7010e1aa435a883f108a184c2ee8654907f02e42dd833513ae12844ee8139129201ac89791b70d321be494e89d8906b210441f853085d7234c27d80b90b7216dc41080870d6a20d4175884b24e22742425c821017216e410a89d7010e16dc42285bb13b616b435a89b5129201ac4e889bf10a207d408b90d31a1a477c63e42eb8982205c25382eb244d20d64ed89d7066a07344a4806b137e045c26a815721c213fa419c6c116591e7e426884b21791df641a8833217912364108fa287df0f2409c911b0efa1bf43b7879f02a60fbc234848c91ab158494348538792214c28248478ab6162a0d2c4d90226072c03384ff108e1edc0d288f290a321444eb4853a322446a428c9b513b227743d189d08feb078412945c38a3e14942e445bf93b20fd44ef40b98172278a260c32f065a050410b448f8d82044488a42eba5660b2a0a5c85110a614c205cc8d30172129441088d50172275c2e585d1010e276c0a583bf07763fb4251842b0c96191c4ee89d904ba0f245778f7b0b9e3de20a5c9db13ae021c4f283bf0b460eec2708f8881731ac435480b90296185c345414b81720bac19a89e513c2073436185050f6a1de404386a90b5a1ad441d883d0296170c2df85310c26168c32a856d0f41052e41089b50296275a175c0870b9620844f280b913c207342e886c30a0a1ee435485ad0d6a20ec41e82eb0b8616fc29886130b461e842b68655068212844e8848f13b90bae41089d7136a02e44f081cd0d8614143da87790297276406090f50942277205cc9bf1042276c4f081cd0b96174417586c30a0a1ed43dc87930dfa13ac04385ad022e13045748335067226d441d883d13a213540a5815300c609742b6855b0f42275c3fa838d13aa02e42df85310c22497205cc9b507421ac44ec80b90182440c36c816713bd1fd635886a90d1a18043fa414b866a1ad44f081cd05d61b0c28287b50e6e1ee43b785ad035204d409c814b065e0cc44ee81f30546275c12f9097207a0b2c1e38e8095d320844ed811713c207342e585d10d8614143dc86fd010e055409b89d10682275c1df84d511b30eec79444c19042276c4f081cd05d61b0c28287b70f961ac44f2860309820dc45df88dd2355130626b85a315d111d6211909485d7278417589bf08ea185c7f64475922604440e686c313ca137c1c185010f6e41740c542eb9226278436189db0226136485d87b720ba4634096818b1042073426c86c321761edc82e81131b5a0cd44df908313aa0ce44e8883d107626d43da87790f721e4c04386b105d60c0c23a843d11b213044ec85c30b7e14c430882dd1a9113061d086c30182452c80383f302ba058c26048d99042172c2e886b516f2021c35d86b10d721aa409a8139065e0cc44ee82dd21560b2c46c8530a10705841ba9082a31b278448989db022627944df86c321761edc3e584d90706180c1cc812d15d235ac2e786471acd36b636190bb0f6e417426c8113039a36b40d28184a2e30df44ea4b2d839a045c26b8b2ca22b137c0c3500d807e04a27f1c1e103ca0cb246ec5971789236e35886a90d1923662df9094830f071428087b90f6e1bf482e818702a9235e01790330c5923562e5927e909f170c8064821904216f44f1484789b2044c27f8839a1c2054a410d0ef094a43bc04388210b8217142e386b10d52128c46b881511aa23641ed88db07920efc1dd88390c221a2a41cd18d11b92086877911503aa1f6c06385c10b8a171c04386bb0d621aa425183db13ae467c8f588210d16184451288391086211c2988fe3022e0f2400a8027109e04bc2658d7a90430efc2e285c709460f6c0ea87db018e47342e085c50b8e210c423853107920054410917102260eec6b651eb8946213484791cd8c223fb28cfc08721de128c4eb83bf13ba171c2e283db13ca171c4ec89db07920eec8c6c5a31ef545c635d86b923c544562e385bd0869442e1c18912889b11348af4839907220dc29850ef8b8e16f421850e3826e073419c92609f4f080c1a092269f2f080c1a0825a898313044ef4e9393a2212619c89be908b20ec41e8530902f07941db85fd0a61205640a88170a61210e42188450a61211e42388490a61306e60d861a9d030eec1f74e1180720202247c62302761ac435a879f0e8a123a6d6c1cd0226438c85d4da98cb6059c2564c619c220f9c7044a81887a12223edc1e303c248ea247c48f231a10f416785fe89fb47ac11f8ab08897283415c88aa81b71b0426d84fc810f)) (q (ReplayFast.packedGroup 6 0x472636191c880eb1984039c6c50d15000603a800100e54bbe98689908f871f0c4564e3fa5de38fc11d822f1b3d4c4e1ed8e812623159435e5259a3c229f28e6d1cd11553cd692c8f34a61f0f9c76651f9a3f2228a986c95f0582224a985cab50566171c74051dda3ba00a486680530565391e10f82331c8d01fe009801b00fd4a9e1bb8a62a05b17c422a489da54e227481689e89fbb276c7ee8a2ca553276c9548a8ca61328a41c08a7ca60f147c44a4e379c6e3b1c77484731a654c162378ec4a5df3abc9778dc2a6073b1c1f58c98a6033b1c76f84691a654bfe35886a50bc14bf67538ead081e3ac297dc5830afa416a091c54708d203dc8fe411d8246000c08e400b801607a2580c04b0b9e14d4121855307d22c0297cc90713260df44c052f78d861b0454e4ed19da2263a97ac47322d14bce2b885d4966f151459b4bfb805a2fea8adc10322b51fce16087f2834f0aec0d352378b2e48da970c54725c14a060e592809f4f18ac7d3511b8b6a446a5fac02f17e91136332844ca567198488152278c66489a917c5692565114e2ca922e827f04fc2295077871a41da978ceaf1d4e0f9475445d98bb236d271fce3f0442373a864c56321914bbe1128e349073073441c52ed8022006404052eb8b2a0ffa974c0130036020284ac05521294b664c28a7b057e283286ac05325bd389604e84b302f534066808e251a11340623384731a0142ce2a1803508e643543075053a5b2414c8594d419a823aea71bce371a7211b46954e3788e211bc7664d419b8a089471b4b678d862d9c6a052bb8ac6085264dc6c325750f8e1f18c9a859b1b0c1668500a46f158c91b52e7991e3abc1188e349c9314ec1f4804b206532166428def25ce31da642ce4925ce08846424e49996e088c72452e7847208b46d552e5a5a246fa41fc1c9022620fa968cc9d047a374272dd2d11cb638b41118ceaa5a34b4463b822519094b4611e92d09fff07347ff52b180d605627d2c3eb07ce3e924a7c1e3052d0f8e1f1894f256145a60fe8547006e45a2968cdab046238b263dc23918f5320e968823b0442320a968d2d119694b8e11e82231c8d4b8629f85391c593e3629d85410a8e3e3296fc563042d4b7677784731a6d4b461128c7ca0c341842a285471d992f2e1188bca9c4b11a4712508d84464b42726c5e70c19326e8468c9b1c9a3192846d2dd211a367a96ec23d044638fa96dcc9b0476319296cd2d9216534be6978d33081234aa96cc46b08e63b120d9c0110365393611e822518f5368e2f2860c98ff368c6618c6b044a31fa6d1ce4d1bf608c46d14e4d844608f47264e059c0a33ec2358e0ca5af3274643cc650512321a96ac4dd224f072489352d3857e2382768ca99057e285a64aced1193632541f28c929da33b441f483eb1d814b460249032a59f0a9c4605033805e40cc0f7527183ca49c283ac03508e641d271dc04b009238ea92ec5fd24b94b360198c50a59714fc83852c983924b0a736cea71d520f9c6474e619d963b4c1f38c9c850f0a1c7304e6b9b9e39ac1448eea9ccb398c1448dc6851737241448e64850f0a2c73682871ba139867308ebd051237122ecc6c30bb144a60e49128a5871b0c961469b8d86073434d4cf19d2a33c2963c6bb0d7246d422b52c58026008405b52c38b4e1a6a960cd8d08ce35ca7e8c16309923f4295fc0f50c09414e8298d30a57b1b0c34d52bb96ce13fa1b6c26b02da0e241b652b984d60e2c14b44ad8cae058c26984aca56f1ac40b8914d06dd4aae1c79054a5471aec35c859704fa43dc04c81c09043073c4105191a23e464427f529fa07a0b2a100c04d040144f63a5913ca47f22441be88a88d03168c34048a7a47e229a94ec37506ee24e2948cf4d1e414a362738a9aa50f097419282568fff04e43ff5283812a0a5a3e1c7c315194a060e28890a4ff286c4fd8377140d3bc66a58ef105f23792939c7cb0cf949c68a68028a1b71aec35c8f7921b6086a936c25d04aa1c0601c8700a26744cc280526981fe4032933c9b9201949865b48395052d4976085845aa4b332e41f38f2ea47f48fc52e52518582245a925ca9d0582286a0cfc04d033d492601c807ca47f0b04501520787ae01828fcca35058227ea8e6d1cd14f5284e2d18a1a915f284c45751eba3d622c2509ca1305822a4a8f5d1eb15311fde3fb807088ff23f423f888ca3d70b0450b51cd858228328dbc00d240d467e4dc82e685470304151518d87ca2b4a8c4c3e517ad137e1ba8a608923137c248514d8d761ae40818bf8a22b0e3c85750f982ea49ca87bc09b1d0d0c6e09b831aa1c3168c8404de19a0e0bf46f050d38be60b9285dc2fb1a8d42b60628060a0bf1ac414a836b1d0d40d62a98a00a043012c803c02f20693de602d88529d2b07240e688bc9d271aec35c8ff89d0f165c13e41878d86061a740c56107b5172628985c89b7b006c00b800d04123f940304dad90a6095a686ca9d126e0df45354cf191f6071449a4c8d8392417a2e4c5150b912efe08c8d72965b2a2c54d8a33229a24d2429c6bb0d621ae4354885295df16542014ae99f163f141f28fa092c3024c04881c091e7041c1aa82e0912b01641ef4835906a0ae444a48e7a15a31da460c59704f122866de8281051e3a5474383e91919214e855821a90a30a3c73e484d831e02da425c8c10232) (ReplayFast.packedGroup 6 0x1bb63f286738dda0372290c5c707660ed40698426825706d40d7819c803b204443a812b094e19cc1d983b7059618a424e81b5035e06742908647003a4e3239cc3b3076a16ec213401d803a2b02290c01d07620ecc1db852110163e8457483e70b124274843452187620edc39c90872716162432985211e523944116882e901700741d983b708ce3e641f3896919c11ce61db83b11f06009c7c5846b23be35ca339d38f09aa132c445412b902221d441584d50766009c00a812b101610b441383b1076a0edc1dd8f7f0ce6129c24e81b507ea1ce4414480b902600741d88015101601f440f481190ea009c00e83b1002a10bc408880b104a01f4409812b103f019c40f8885199611a462c488588ca1184628481f87620edc62b8ce108de3322408c42f003a005403e938f085e10a4442887907760ec41da84cb19963dfc1fa881100ce207a442c027076200541da83b7110a222426583f51f523dfc234812f1b094e3e0b78738a71b0eec9c5c3b107663e1c66583e91eed1da60698768a713144c28f857d12b14346315832d21a213022fcc5f908a94e1e2d18c9aa70b4d4c15853839c1a3cbc1828d78a70335a46fe83111ee94dfe9bf830d1dfd4dfe9bf8d0905ee33d29bfc2f5061e378a9bec6bd0962391a9bdc0ed0105391e2fa845a9307242428189829bdb18cc1a14db79c8e36dc6f64c6189b613544d24a0998c228229bcc33912f146a606085b52351448e2a391229ce7180c73952e1a5c228d29bbc8c705922232970c8a3059225b2739c4d71ce5322e1938c8a9f1b0d445778fcd055d297652e88fd067228d229acf8d25c2382c29a8e08a6eb184430a8530a24700dc89183bca6e70d447e65371859226229b7c38314d94db635882ae83ff0a1414d859103fe00141334c33986611fa9b5ca11057e2a329b4ca11057a22b29b1c52526c51fee3fd8a19057a22ca6f6ce471b4208ac6f64e47846e391a58ec54716394d9e06382b2a0a315c436190509f3702e42f046338c663e6a9b2cea305f234e2504ca091c194d8e13790368daf1b5c8ff5361883a31d29afc2192132015c158429f853e10747f8800d001e486c1ef535b883a0f7a995c6d307a14a7e20a83d09a7b0bec18683111a793bfe94f82f906163bfa94fcd6b05e63522923c203056544f627381890e0644f414b418982c20df40c45243a53e40428b2c5150a4a187271ac23d248d33764c982c9116931ee48c929d12512fe624381fa97df17dc17441a388be04b471b40e380764caa06ec0dd0346038a55dc02b157608a458f4beb8a0211dc3c887b68f13102c3c44bdb85fa374a340c6bf0d012ec6289851f0c392e6e3619164970b08841118c8e96db31ec71a4b298a3a149417384c085af03e416b460581f21812566c5810b0e14c2557ccdd038128266308f0505f235e229fc53f0a72150c7e44a058b4e16a455749ff8a260f824fbc3a5027a2fe44aec62b065d256685e85e083f72e14015895d12b22b34114804902362e6c5f78bdb16da16449ad935f04fe0e9c5948541005e07b438b87311fe609940fd82d113f5257608d8b9b170a2f6c9ad8bef07461aec35683a5074e2fac2f085cf1412281416889fe92b3490c5c28bdb26b60e8c1d389f704a225644ae49f796522f6c08d8b9b170a4d6c01583a5074e2ec418a82ed13ed25665ed811b17362e149ad83a5074e256c1688958a4872e14015821f16512f9620e924297b72fbc1d383a30c0e2f6c2068be4a6bf2d3c5f78b8516da4d6c14283a713694d7600f800f02514d6e015829b16d91e8e2da87a2a6b312242534c338672229a5f4cbe9182313cc27c843097d34d5c60890e517d1304627a84f920ce30442058c329b47025491a4be18a8a2f846d153578d721aac2f04e738d8239ca9aac0f708d6179422343498a7608f4316914706912d365a681eca6a748bc0698c74a6a305bc0e9819ca69f41dc0b6819d007e45b23d3c0bd03051e763d3879ca69b045c0e68154a69718643098530a6930e9c2e286bca23315741ed417782ee4462999c039266529160888a44a68f05e4336836aa40315749004317862e2a9a88cc173005119a60bc91188ccb19943348530a68b15142318679061a368a3aec5430eb94d0e009802502552e860078ba0a6830154924533f8082025c058533da66e2cf21e9c4f109da023c2c983d295af11e456b533ba0622f1a99cc19b24d14cde1888bf4987f03d418a8c3e8ebb119c1de875d266b13b427785e508811fe63fc900aa667025c01443cd89e213bc1e6533184763082997c75d265b13b427780f708854cae080802884d3012c1e741658e62023413481650da10b5e2f582d68357151c0d553298c2218544275327874a18ac35e461f8c3e1ad418f81f305651c9e04f87269ffb10b40638ffd18eb017c63a4fcf8b0615f42984dd98c521952392c0110e4931be7e7821a98c3376418882fb1a7d0d4e637835318c131d62b483de98df31d463683e518dd0d6e1ad91a29bb333ec17e8dd88197032c15753258bee0b8a8f9c54523e536266ca8d7708123622991c29501694c8627384cf124117d62fc85f50d794c7e1888c248197032c13d531da136157444a805f1ff94c6e2af82188bdb17bc2f686bca633092c04153178cae133433e5315824a049c866530d8c4e189429850f18b62175a828d0f120a1))) (q (q (ReplayFast.packedGroup 6 0x1d5626c90828e9f1b2c2c490d88e732e145b6470f8c560cc2375c663071642d2340cee70f123b62334cf4d1ec614ae7aa84091edd149e21f8d448a4304447e845038d8e1782263c1cd24bd0b4e1bf82d2895f397c6e182891d610ede0639246876b49cc3db43b397361f921d8c0c9084d0dee2d98c9a859b0fd43f841bb83761af2100c54724390626315832c829713bc276844882631b0440a40db8e62422a013c54703d9008e2ac8200803b36dc71f4015831221f4011882310e2009c1d8801509ba218c00e887502620eec5df401d859a036c44183b710da0e2c00e83b3031221f401188230392137427f87b50ef2052c42c837b10f2447c43980c9076a109c3588fd720810ede0c4887d0046208c0e484dd09fe0dec43c886302c61edc82e8375234220721bdc0db0fae220a166c0db110620f41bd814b10b20b34439818910fa008c41181c909924642166c18910fa008c41181c9003a052c42c842d110216cc15d92c28047062443e801d01b6220c0a58859076a4acc43c802310e610b444085b3098a0b3441e85a70a050b36055801c8047036c441801d02960b34011886c859b052c42c83b501b6220c9598879031221f42628a548047008c2939097015609e20c4c01d029621641d883b3031210bc05580ed110220f443882bb0b4e39820c4c0db11061f5c43c882309a2036c44187d710f20074215887307ea12ba00ec871031221d4166814b003a3f541d883bb1d8d06260c484a510f90b3606d8883031221f43eb88790996129443a418981b6220c3eb8879029600744408859101e1314375401d81b6220c0118015016202cc1c7801d10ea185c349401d81b6220c0be838f08be007443840db876e0b3443e86c10312208c0a58859271e21e406d880f017a073c375850111021ed43dd87791fd2037c15e882f223e21cc2dd91da876f0b3443e81891046131c40f40db81b6062441180ab0b5220f206dc2cd10fa136c1db88810d820624411814b10b24e3c43c80db0f6a1de488f8873085a1ce440788710176073c290913281b70b3406d887c8a43019c40e450385762d9a1dbc2cd10fa0624411814b10b24e3c43c84c7076e02ac41e82bb1dcd0ede0a588590b66172c4078fd5039e326a166c18910460edc44085a305990ede414842910e50b360c48823271e21e4267814b10b20ed47d883f510e610a42158881101e3f5443886bf233a209437641898a0620ac0c482cd085a22020c4c87d03921b04273814b10b20ed41db88730a021ed43db877920ba447c43c8669031221b2166c50310fa0724273814b10b20ec41d985b30b460b344388f9f07ca3e22281c14b10b20ed41db850306fa21b4334852110e610a444087f30856203a290c87909ce052c42c83f50ef61fc2281c503110205f40118015085e02c2281c14b10b21fcc4078503085621ca281c14b10b2139c1da83b70182405443c866910da1a043fe878110e243d425188768297218c0a5852b10460edc1da85030cd221e40b188830a4221f436083830392134c3e0811110391486405842f029614ac1db83b50a0619a443c882311060e0c2908873202a2202281c14b0a56208c4418383072a140c295880b0296220c411842f1102139c32bc5a31edd140e0a5852b10da220c411850310f914ae0a588230a4221cc40587d710f20fd426884af87620ecc1da8f7f1f2603b44098cd886f71f5c43c414b901602ac290880b10e6008c29383b5076e20f42958883029643f4217827b10fa19a42d4886909b61b0443c837112a5052e405852b110612bc41e852110e6031c01183b5076e22042d2814b04061c3c895414b907a14ac44188810b4a148443983b5076e052c1bd866910f20fd476d437b907a052c44188810b6221b41bd907f103d14ae40580c7076a4acc43c84af107a148443981d1074e008c29383f50a5616f486290fd248e09ec417907710c6322c0f38b348a5714844058873076a4acc43c83f5095e20f406380231102169c3a78edb071a052c101912a895f20f42908873095e14ac44185a910d114ae40586570046149c87e827b0a56009c17290768caf12bc41e852110e6220432b85a70e9f0ed49598879107a0fd476d8f63076a0a3470e4657910212bc441852110e620f42d283b5076e195c1bd886d0e1f19a43aa88788caf202c29088730046149c1da83b71ec61d3c13d90ff0d621c3c32b474f8a4221cc1da83b70e9d21a641e80230a4e0ed41db8889111637f47b1828110d239f2445c3b5076e0a341bd8e1d0e9e21b2444c83d0046149c1da83b7050e3b6c434c27b0e9f19a432bc3f510f112be1b8880b107a148443980230a4e0ed41db874f04f619a41c688791106195c434842f10fa16a426783f50d8212ba434c883107a148443988810b4a1d561da92448e9f202c295802721fe1ac43a7816d174d1d3e405886d076a0edc87f86b10e1e21e4354837110d2148443988630726463c3a787550d16185c43a84cb20dd209e69e8efe902338ac17c8f128faf0ed41db87d690171484439880b104e21f40118015016220444148882902320ac4118023002a02cc1c786930c2e2042415c023002a2b82414c3b107660ed49c7887910e20fd42678f7f1f260eec1e48875093e21da413c4fb0a4210ca412c3b107663e7c1f38f88903f4e3c43c481387ce21c2405c5210869) (ReplayFast.packedGroup 6 0x7026c8cbd505f62e626b8d0bb217a36442368d70a17b11842318d78a1774b046cb4aa9a45e482c1a0901093d7026c0e049e9955227ac4f450ab86224bd2554c5a7155142766e98eed047a327a200c4030802166425e509781de27d2847c2a71d0d41b60e0816b1b610ffe1ff906c8af30ffc2bc456187fe158242dc3ff10b521a61ff8868a1130ffc992508387fe4df2723c3ff1c8d2abe1ff8aaea0ef0ffc8ba4bef87fe2fba825c3ff269127de1ff89f69ec30ffc7b0496187fe25822fac3ff0be917b61ff85eca08f0ffc9894c6f87fe31ba817c3ff264d407e1ff91e2a0330ffc8174ab387fe2aca2fbc3ff0bed400e1ff91ac93eb0ffc4fa4ffb87fe46d271fc3ff1c7d3fe61ff91489cf70ffc8444e6f87fe4062401c3ff100539361ff90aa8d2b0ffc34a463d87fe18f2327c3ff0c9d392e1ff90029c870ffc8234de187fe3fea6d8c3ff1ff11dce1ff87728d7b0ffc35e41c187fe070269dc335209613f496d4c1987fe063c7fc4c1187fe41b41ef458d8be616325f9c053049e441a5f4c51f0a2e162a5efc5590e292eb638c86d515a52e262f28bac90e700348c543ff87fe2fa216bc31505ad1ae619c8a5a8d57261419e88f089f300ec094445d8abe162a203c45d080d13d62a282fb1c99131e09c84c687ff304435c86ab0bc22e2427c84f510e60ffc8728bdf18312e26206840926ae43945f9487f801a2e22439c6ab10e621fc5ef8c1908122fca5efc40f081a2f7a43fc5150a521494872895890e713d427c906689e70e8c27986c90cc61582406c3c1077e003480f48099bc20c4485d407f81ee11a4222402588f24302010c4db099e292a009c85f004a01fc406826103ca008400980b10336186c416880910dd009601281e10b1221ca433c85503ca0784433887f0536368472582fb1c852f261888d3a91171afc2d1919c90ff07940f18e6f1b620bec73d402590fe203413081e5004a004c4458dd31b820bf45e48cf29117222c5e4936491170bec1888bc91a49219e0f28eb31b860bec74c480d901a219c445907690cf222c0f281e1105a206c32481892106219a845c1e104ae192412950878c96095206fc1cf01bd222e00d81e10026192c323888aa10721540f0917ca0f334e469282fb19e541de42a82bd105921ce4398256a0df152430e506d80ba41e2831c1790cda472c22c836aa0bf05e489f505b813e167413c5051880a166434850419bfe0bf46eb503781a200a2812c0ad014a2f6a80ac0f7088d16d62c1882f0cca05ea1aec35d07290a8e2da82a295232a0c50b8a5b0f462a42426c917124e24b43d189308127024c4264fe7a47a17823ced24318ea489a005c1d9001515ee26d93868af3157c0f085490c82400c2f6859b0a61142e2bd850b0af115862b093108e531564026829b07aa1ca446245278f3a149a00ac01526e93f9600a93889faf00549b140e3802a038a566c01515993f5600a934a9fa300549994665802a19924acc01512b105de00a81769f9f00548ee4fb1802a4c527ccc01522c505ae00a816a9f17005497d4f83802a4c327a6c01522393cce00a93289e4b00549384eff802a43e26dec0151b79213e00a884e9db300548764e85802a460a061c0150185397e00a91c493eb00544fa4e51802a423a724c01522cd38fe00a91729b6f005488b4d45802a42f269ec015206d1a5600a86948c9f00543274cd9802a418a65ac01520b532c600a8fe497b700547f34079802a01e2014c015005114c600a853090b70054801859b269520ae5ed8dc0903707841f1821d25d1206601985e710551246248881b067a216a248c33b066e20620ddc1b9037507260e4849082630724098475583921d52166c4cf05992226444882c99170dc49bf4b85843e2e12641c1cd20a106ae01b81aa95d32ba46414c5780c641b259ac09516692efe9068260804f00dc0134abba04a2aea5d3c53b26612e6e90888548faf02543eb4b6d802a0a6442a90cc8f8307243e044918d82124259ad05f11b9123e1c1848e91af08f446b4a25838a3a122f8c5f114491cd60ee873495d308e49714ae1847a39224a9c56321b5253e0f080ed07c6194c43cc7391b3e370c1168c6490d71b0489a426184c221e2412cf4d1d790986435882482cf059c130487f90aa2034160887e90d721ac4a7883b06e6217a445c07d04b1222642a82bf10fd220e2688a5491031b2482a486b90d607940f1836702da21e413f92c490fb10346654879929e20ea282c6c10a0920860b08820901301a4035880890ef146c0f085230b16201e32982528f3b1e74403485590aa21d63ed81e106a2078c8228434904b078c143882510a30a04428482583c612362468dfc8f37044403281568d433dc46fc82fb1df51a5e330868e8d0b05e441246838d0a1a5c341441b87921de43cd841b0d42496a439c013003601f2438c493156921b62cd8bc490d318dc32186bc90c7025c88941f9850a07e242cc5550a7608942bb483d8a8e14e46e7456b8c4e15aa417c0150cce19ac7e7482b85f647ca414c37d146d20960f281e30cda0dba3fdc7fb25dd208e54693711159207e9bb88fc903b207465d83e91ea520761f383e51985205600a86130c324712409c5430779203e1f48f24901728248c48cda8fe31b2c86c47d7852a0d6a3bdccb107ca32d2311c3e707d63cca293c6230a4d)) (q (ReplayFast.packedGroup 6 0x2dc0209218851b03bc141848d04fe43a45e580a705192f2e1d380c7040a27d404a82612065201e40388468d4b1abc3528654967f491c495448d810a497c2464971810a428c2448c8b114a0b0c4b8485981de4b023cfca8f070a24ba391c0851a0e0a4467c436b812a36cc8c242b987d23e52146c92b06fe28a2042c28304fe0a34140828f1cfa025415c8085018e1c8c86282b323ca021c42388070d62098401c80eb00ee3bfc792836a8e47021415c828f051a0a0473e82830e46490c06383a70a8e03b466291c307ce3d7402f88710ca6425c7b48f211ad203dc0a78469060a47f2391c283010a0ae4147828d050239f492182a7018e035c1d385470f3e33148e180ef10b23d740258b3f08be1c8c01f909700b642f242cc2a7018e0e9c02f90970e451e7e15380c7012a0e9c01c805301d63f3c4fa8ffb1ad23da47ad823321b63c82042c2b9051e0a341408e7d050609fc42c8bcb24860d449088cc507ce3d742ae83df263a4a6c44a800d0f3e10e4042850920052f2e1d382a5054e01ec66291c32486157c04a854707ce3d74438929b1ed239bc6b4846901ee02d40be8c250af24e0242cc28304fe22742de91db19791c8e2bc8f2280f700e4127807a85730a3c1468283053209fc7b982371b460d4472782b9018e0acc04387231fe61f3442c916724391c8e5bd88c5198a42547ae42b9851a0a3c7b982811cfa025413f82b924e61c8c7aa42b9851e0a346d18e4f05063dcc1408e7d053209fc9398f551a96331415c82c71795368e146828f1ee60a0473e8095050609fc1528da321ba459c7aa804101da03bc7fb8cc5016e144c28a83e9200a3d7494d9002a2cf0fac0768cc4a1bb368c147828d050239f414182a51ee614ec11b8095074e098413f90dd1eaa010407780b702fa3fdc89691d70a2a117c802816d21f2425c0148d69270203cc61250dda1ba331406b82a51ee608dc1d380ef22ce4b0601f92c0a2cf35a479192db060a0be47908efd064217cc17182e506be459a96dcb1d15c211a47ae88711ed14b0684b809321f143761528095074e098401c805301d627d4819c0b702d606727adc469163a436c1828f209b470a3c14682811cfa3dcc13f92731eaa368c1f283eb1eba331402f92489b470a3c146827f050239f49398f5505060a947b98237074e02d43928db31ad23c8c6d18b1d08de3dba791d0dd1ad136ce04a8e6f032a016c4fa4da3860a0be47908c291df9352e13f828f051a0a046d18e7c997b261416188aa968703dc98f4ad39eb60fac65e4851984a001c81947d39e460c446a5475f846e08d4661463d9f06193a295d2a9093e10ea142c0370a762b4c3e887d30dc21d7c39085510752045c5fa42839b6614ac428827f050a0a0c1488dbf168623745e2859b0c7949ce02091d49b6714ac13f9273050a0a0c1488dbf11ba2f1428a8ff7255e4a942f086c726110a16295827f1bfa0a146d98bc50a2a416c6fb8ff7243149ce295927305060a446df80ed04fe4842959ce7b00f949ce076852b04fe37f414292111b6549c610d8c6f02da46ba92fc283052236fa92dc02d0de5491e1c28a7ca3c7126c1ee4f639bf60fac63542b98092155412180310a720ae2295c27f051a0a0414791e31cfa416c2958f62a48743947aa51e3851a0a3c7b991e301da331413f82811cfa2f1428a8ff71eaa0fac017853b2386035c95289450b9610b412b8c751f2a3d728f1c28f05020a3413f8e7d1ee62f1404a85151fee3d5413f844b0e470fac91a8cc48aeb49ac10b9003235d0ae639185750572427a8eec3212415214613f91e310a2416c9218df71bfa4774922d0e52433102c6f951dd90a209fc5e285152486478c8ee8ff71be5477692191e323ba31ac6fd825d2431490e13f885120b6478c1478f63248614ae872852aa487214413f8bc50a2a478c14791dd198a09747b9894507d648767fb8f54a4330fac4a251dd81da09fc42891e32432477412e82532486025413a8bc518d61b7422590e50bbe37cc72183e7243a37d2921c28f198a09fc04a8275178a1b7422590e50bbe3d5472183e71eba487624c8ab4a43309fc4289211807247526ffc3091bfd21468f1848d10a2478e14682830522478c6df520d9c9a086a8f8c9610165478e13f8291051a2d0c46e8bc50b36478c13f8bc50b3623748ed8ad905220a345a18de12531478e83586cb1bc217828eec27f1f45460e07f80288cf719d433d8ebe9057460c41551d98d8a471665a868aa36b0c141848dd2823f047c8ec51ad97b612728cec2730b3d46460818146a31721344955189857a27ea8c1c31126c945f614782851b750a2e1458ed2a2eb373473482891dcd2bd62a2803315e945ce8e58606a2cf040c0e045b58bee0b9200dc0190036005c2be85b4896b12d40dd51638cca12fa57cc3a3105e1af22edd03d0bb62be28a4c30b061a34e289fc6bd0d160e8c1ca4ab395660e6289acdc3060233ca899c2ff05da3a6a0bac17502e200a2895d019235d0da68f88368a23b0d048bf509d83a2400a820c827208233e2676d09d046a08dc67651178d7a0ffc23a42d785e20b5a87cc05b00ae070287ac10b0bfa0c62876c3eb047a2c7203fc5e500fd43767ba938108e62c7286dc24b00a63842866c54321b91ea617e92188def11cc3d486f7102543268649385245d42f680f90bb831e) (q (ReplayFast.packedGroup 6 0x25162fa90a0900f02041ac8ab303a2028405380850326207465e8da3085a09fc5cd894518c6201c8744da384ae4a1c4a991da98c7020413f8b9b128a201c6d14ab3956609fc042835918c6020446e91af08ea22844a24fe78d963f9a559c27f010a46bc559839098c71784363839895670d64040808504fe095c12e83410436214c2b38ab2979743e410943ef997a25840bd435981024a9456c906b010a09fc1ac8041250a095c8b3928703e600ac65e4359810241ac12b825d15b24a948b3808503e600ac13f8bcb0642082494381e11b462ad463a80c901de32f49b089611f320e4484a8e0306b2318c1f75167810209fc8b350e9a1d222828b3d20b1142368c874cbc5008214547f850dd9c9a31ba822d1e705c939be49b82bb122d0da61b48a8c98c70a0414791c691cf239c1478c62997b03bc07381c086d30aec508408186d24dec0408369197a02041b4827f21d22264737923a997b43f465e8081208a39be0408e6ea17b0e9c15782b100ae3fe273ec057043137566f88dd505fa33da709c35107bd13f625183ff07b902063f88080858b0c447a2408184fe0da444c8e1303a20e9c0428193014e0b1473d8080858b025413f83691132384c053829910aa07441d380c7010a064c0e08bdb058a0d44159808721d2439c7f88da2858b09fc1b488991c26029c04a829910aa07441d380c7010a064c0e08cb10fae43e47fc86c5012a09fc1b488991c26029c14c885503a20e9c0638085032607045ed8cb1033643e48c882c5068613f470a8e7d1e47169c9184e7d9bde39f46ac4e13a17a09fc14c8855010a1f5c8d78f230d8a18ac84b904b0b82384a791c0850fae09fc1b48899018e0e9c3628ff905660d0c79150bd84fe0e6404250978d8a40ba791c5c51e4542560d9900c858b25b41628a34a0770a9419950338b7a0a6442a83a70d963e0c35e4ff99c9a0862705ce0b08e211bc7c8828f1c19382e8be8e0b1f8d3f3e2378d709ec735c423990b88d7328cc35c88fa9eb7199c2984e73839a39ca1b4c74f06d13ca60e6888c9e4b17d42444f23853221542e08f1b802a48f277ac5f51afb3fec8504d4b9a9611bc2388f2e9a973ca42398f4498a711b46aa46318c6235d462d83e71af918c631883eb07ca314a318cc5107d235b2317c6310c5e14c225fc66502ee12fa40bc3ef102d18e6362829910aa18e4825801486d3352c1b48ef504aa08149244eff8b321af277ac27f06d2352c01c824b24c5352e12b825d06d20e9c042827f113a39bc1538d4a907320e46f34e7d85f23bd21b4c0ed06d139be8678c751141368e1a9828f0e450da612b8da304fe0a6442a85c1054e1ac41028207018e02140778e1307260e641b480a701423c92709c0151fd9191631c86450d79382e23984711f1137d6504861b07d6336a6d9c01f028d368e12e83a7010a43fc6a5c7d719a718fc32886bc979728d415d89fa962b28a4529833911e12b4e8ed86dc93eb32b478c83e71e3525c604c80d4903b1ab435d85e082432c54090480797b6439a391d03b0e03495466783e519a51aa601885391f2914ae40e8ad31e95123691e91da86d71b1c2f080871a8a184491e42c7911a0b1c47e429183e600ac0e08cb118dd0a36362868c8507142473d4085851a09fc1418291091a025493980851f1a380a148c27f091a0a3493980850d520a446fe8df306d601ec6d98c6a86d7021413f848d051a49cc1488df30d521c047b142918d5209fc14183a7051a1234152836b0e460a9c939808504c20a4470588070abe01ec63b83e71c2621c455a8e23093211a429585df0d7a02d42cd900502da3fe41b085310b0a15244b84807810a09fc246828d24e61aa438092ae8d530214403827f0506123414682a713ea1aa42ef855f1bfa49cc6f98cbd0b0a02d42058df70b3a14bc7ed8ff9216127d63548283010a201c6fe90d90d8e16a453e48078522021413f8283091a0a9414683a706d61c8c35487f1197a09346a58dee8d5309fc44e828d810a0a0c13f80c701da0a3486282b3010e3fdc35489f5052237cc4038f6293eb1aa413f8283018e0a3415980871fee43140768085100e4aba354c27f0506031c14682b3010e3fdc35484530d624314076808521d2095c12986490d1a4c246fe92191bed0a360768283018e123404a8085074e098413f828d1ffa27d46d1829118d62f2c6fa90e507ce37ca6d1c0ed18ee368c70990e507ce382a4fac27f05060e9c063848d051a2164391842d1f9a3ff407680d7010a27d46358dfd1bea37dc0168b01248a37ea4fac27f05060e9c063848d051a2164391842d1f9a3ff42e580ed01ae02141488c771c2600b44fa90e51c05393e10c816b196207024face2d04863e542998ff70a690a360768283018e123404a8085074e09fc14689f518d637f45e590e51be636ce1f38df526c2102c6fb4bcb81da31ac07782611bf63d8c1f48df31bea01045e549f5851a03bc0768283018e123404a8085074e098413f829118ee368c8728e0b07ce384c329805f1bde27d4391814f0602238a6d1c0ed18ee03bc71692af07d201047098bcb816e2ad402f8f98851b02145e590e5051a37f46f9840f1bf1352e1808a28979703bc0768283018e035c2468095010a0e9c130827f051a31ac6fe8dfb0486173c4ce820513ea1c8c0168b011bea4d8455a8df71f32) (ReplayFast.packedGroup 6 0x87400085cb01ae10b434c90d90bc23e6c97f85b70b722efc69d83e3156231d410b8321064a206c00680c51c760f0446084830572322c4df48c1873242741c9481b992a275a34cc1f50d96000407880e90fe23e6c365821d0d3243542f04699843a46c436585e125fe230400e86991a8227944df838315ba46ac489469987320e4c904832320050c7e40d801483eb10bc10e800111a627444eb89e1067604dc71e8987225e1be434c8741063e07cc0fa90c513693aae0a1880699873e2c32390b4995b32b47558dfb0472330a755c23b048a31aa656cf1f1bca08f46564e6f88e611ac7a74e6ba39611641474e4d80563932732c633245e0b2a71ed29711a538ee7ea91e89bb332ec78c814f1ab936ce0bb84ba98af205c48c490d898a1374486437986f224624a6c4db12992a5648488c9133e25bc247899a906704dc4194a8594fa2a1452f8a950f46286a485c2e52411135626e84d51215243e4d484d1121d25ee69d8ab0929b139c48748df9b9638f41108eaa90630e8c0e047d1807e407a0adc02f02b518be1e286548aeb14ec017823d1f290b1e1838b1c851739ec708428581020b1a13bc3a50a6218bc2fb84c0822b166c35e4001850a10b43658001022a1f4487e85e10b72039c07780ed074a020413f8b65050e39ac6ec828b07d226141f18c5703c215d496f926b0722005c13b47d1822a1b2c13f809521b223042f04115800218ac1d2842d050a020413f85dd0afa36cc07680ef21ca0a1c46f8e4f0142029c0c9894d197a32c44a7883080031b2c217842d050a020413f85cb01ae03b40778e65103a43642f085b911ba114c95d8b651cd60a1c1f18dd9051638ec1f4896f12f6266c28587cd0fa21b4c37091ff000201bc09c8339005e04547ff8dd1081a372a732c28504fe03bc076842d010243942be8db3050e252c727894d0ca6431c16148df8b061b2c96288de9b6709fc2ee8db29bb3376423a4e4fa13637669448c109b6718ec36581e3169e2be46f08c918b364012225c3a306be112a643c54d1fe1301e1ff91e303812f163528dd9208d2e861f58c9c90b3216463d42c7858e3b2a5b2c08125ad0ae66e28ebb192208f415c4ad99b8a3aec11e8c90929b02041458e61058e0f9c643494b81022d945c88289163d21661c2837914d90a162c482848d533ff490544af9a520c4475f428581da095c0f9802b095e098406b85cb043a020413f842d050e039c0778c75012a216496785e105720a147fb80410a2a02dc5e29005040a400c7ec810300510a160408c95050a373c6328dc90d52371a142c081192a0a4c7658c9d1dd63b4c1428d368573371475d8c911d6e14ec01782b891ef31946e483e71b8d239e6e78dc907ca371a40bc37f070224e2257c27f0d96162407692ff21b2097412b80ef068212ba336c629028d12be0f9802b241a4a2486e42c781023992161c081095d0aee01a8cf281d74a3449a40e581d60392043c62f065d02160b087c081030204329866d074e09fc04082c7010e021444c82c30b7a020c8dd8c0705763d6a161c8170586231a40bc087111919b613f82c7010e3e8a163c0810ca6239c13f80850102021c1d3866d04a636cc163894b102e3d6c603819b17421294043843891cf36cc0438ad8908f17b4792428191ce094a13bc1d10326029c80c8e4e810f021c3298080810f0a0406383a704ee09fc5cd8081010a211c0e880a10326029c47b82b3218a021a47bc55f21f2393a423c281018e0e9c13b827f0102021447b80870566252c87f4087810e211a47bd0fd218a16f43eb855f235e08642ef902e91bf15f457c864f072d0a0613f80850502066c84a428184ee021447b819303a2253413f808104ee0214872815f05023d6c73d88de91ef09fc8d78277129a41ac5cd808111be2f145a588dd0a3a14542ef863b1141237e7088f5a81cb03943b98078917723dc45d811911bd382e2a18547259638c26edc097084d2f5e872815e94132f5c504861b24f2299e5eb8a0907ce186a473c55f18dd213648c892d1bb624c21b4c84d224e44a40b18a66812700fc0494123829e048a13bc0ed04ed0a065a78e6e84ef36cc040808504fe09dc1d390e50c8e194c1298817086212944a588e705020da40a78e0b11e9252e3eb8095259e378240bc3a7219e171c15dc7d71bc109de6d98081010a09fc13b82bb0ca6129412981f3005639bc473894b05010aee6d980810b0209dc042827f0ca6094c0f9802b1cde239c140814f01ce10c440b803f03364ce415d4e6f8fae23746f0494b829e0da640b819b03ed0aee15d81cd010a09fc9428371235e39bc05b84dd012e13fc3db905d0316044c1b484270d62252a1b4c3e109420da27ccc2a704a53d6e4738281029e205a333c6670cd62b3273ccfed0c9d36ce2c4808091430e8c35e88359c863d6a040c27f106a1e64040466d807202bc91c866d249120d6076808085772a6415d8a16900f02847cc466d8f7e39ea225c1c1020616d2147c66d25590a061478e79050237ba147c28f25410d664b080b684f305c40e0810306dd02061ac880701021b2c2f08279106a112c4508db308e9112e040827f11b909e61ac86cb0bc216dc40380131fca020413f82572142235400b844b04f22282850c25704ba0d0410d4db384fe21fa6d1c0171b65318e29f8a0895673fc412b800d2419)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x192c0ae897d052e097c5f981790572322c5198941059a13fa15cc2b9109a263a4bec15d06e20e540bc8a91109b25044269127094224ac48c912d14cd256e000862b0036031405480a30ca612e215cc2b90ebf1d7c63582431bf52136893884d125512e61978fe319610cae5908260810f021c0f0832a80371b2c00083a50c56031405580e7014607940548cb101de07040838db70036178422992ff12b6041c81e84b902f5006e36585dd00361af22d5c8f1022224aa14ec29d0b55256e1aa891586be0a5a46cc4651f9e3e123edca33070624d2388ca2d151e0e0c49742a380020d0407682a289233f8c7a642a38002162406280a901461fd465883a504b6474c65e8209065e041c6db401da1ca0972000c01d0d96162486c8001003a16248ed82a3190a096a151c01d0002162456886cb1fca01dc10d8254803b1c4400e849110590076151801d0c8e1b1c48a401d8d8e000486c85e10b6e16e495d8f1b003a20b2388c8d9054615f42c1895b074e1f6c2de87110c79256e46c909900020a8c076894f0c8e1b1c41689159f161a2a46cc2a30d8e000486c85e10b6e16e495d80ed123a20b478d48a188163cda1b4c10703810a8e06280ab054615f42c18369074e4314388931b251e245481943698546031487280a9014602ac21688d901da177407780e71a762cb42be86cb0c76160c13088a125f20da44c78cf1218e191c6f08993005607ec08d8acb17a22f545cc86c107ce19d418a895b235225f2596c2a31a76039c07785dd11b210b406280a9014602ac1b8863b0b0615f464683698d662cb441686b3131e431c36588a10cca35044a08368991b263c6f089930262043c64689069a770a8c2ee80ed11b210b484c90e50b0615f40008bd71a7637826a0c4a117b627d424e4d3b8f6608cc7014bd7805608b41138ac2965b15f4365911921363044314801b037528ae0158b7f04522b1a46cc0ed0d9610b41519099018a43942c1857d015600044a788d904c20a5c7e685dd0c76228497c929091b30a8c2c1857d018a02ac2ee863b105a1b2c45083948e23031413790fc8d3300ac1108227163d135634c802a82e305c465e42a39456098415180ed018a02ac00086cb23a63f942f086551c863f5471d845312f6263c26a88d90e222a5633482ff1c0523664c488d9152928ae15180ed01ce031414a80ef0d96178495b90eb257616e48e980011c8619544bd842d06e202ac1d18a2b105a3f546db90ad0286129a075c94101d52ab636586549457301c515815d076a2a120fcc0490aaa07e248ed01725cd0a8e06286cb0bc243642db80ab24c1000632982a3085e194c000481d89c6139c5564001923a0d0c07380ef01da10b406280a9014602ac000829704ae31d497f881d0d96192c8ed90d921ba3a4c847835f152329e46ef8a32923b10b41a180c5052a43f407380ef015202ac000864b23b63a4c48e84a1165928ae90583e3131d24765488a78922b006c65e42a38d8e0a8c2f0400180020d0c354d1db0547192c7f6413197ae2072000c34301da031405480a3015604c474a842d01ce03bc32591db1d26162436590d923b60314000829704ae097c74381f30d52254c0bc835f128213fc55987b519160a8a414c82914450b363da82a38e6e1e9415182cd14550a8e48a82a31239324694e936e859b28dc1668a3095672acc660413186860314076829521fa02a405583710b12476c325842d072a095c07380ef1d26254c354815d02f20d5409889410942449c8968919101624aa435c4db10d52fce04d827c977f42e47b190c31ae12a16893890682632a14098918a95673db46fc83491eb127d67fd8e468f3b08d471343b589b6137449c42cb8d820ed428040e98b122b44363881d23a63f94246880300290316062800117e61fc407440f184a62522074c0e90b1227d2074cbbf03e600ac0f086cb156627d4216842f18ea476c7f2848d0b6e3f542538c8520220514165879d24ba05e412e80f101d20702642c85300a609725dfc0c500022efc5f9c58912912ace559874f13e92ace5f989f5049a092c2168c7503e600ac0f080010d960d044eb92ff1fca476c7cd920d0b6e32540068019078238ec559851709060c646ef89be98fb1b2c7f2482b821e20aa5f9c653177f03b412b89f486fb442c4f241c986fa07225cdd14d05c12e1600a868a9563060461249f5818a00044a4494f8466370c63482291b41237e1a98631061614aa39cc5bd257508ce39c8b85046a08cc63e469996fe087c59145bf86ae0b8a18fc00d21f24a1434942b78142029c01441f589b62792062c0c50bba07d431583a5056e200c062857d0b06087446f863c856f03142be858303ea18ac36585dd205e0adc0f088a1063e324487e431f83ea03142ee82b70d9608742be862b0b06078445083a5220e00642df42b78d321b2c10e81f5018a10b42c1857d0bba40bc3d9862b000243144a782610cca194c198922721ce3fdc642831f056e191c4eb89f504664ad24fac9f50cee3cd24a7c6cb0bba40bc10e8393105e237e5cd894e8d3307d436580c50bba40bc2be85830c5608748d892e911421a645f991a321f91a660fa80c50d9608742be862b0b06177497488a125da0e9486285bf8ca63d84260431f8b7e237a062c1f50c561b2c1d280c51006178497f85b9063e40a2062c1f50d96) (ReplayFast.packedGroup 6 0x15545a644f78e8e13dc2fd91aa86c707041b18fd6a03332c41994fd985c6322a48fc91f09a2290a7c7c6610bf1149e29f85450a763e3a265c4cb0a4d389600c839a89cb28f4272891a92034a9c54748b79202265c03288b68d43008452742f785ee1a823d3c1091c490d861d087a685ef0bdc71582f31e25041e08382e4813f027c1b0827c9f4b166482c4f7d832a47c266accd51f4a3df41f48f8e982326d488d89d8967f0244213422d845a3c724f5c425182124767638c9907ce3b3a3d9ce3900463b023bdc3ff0382304406680288d9f02044eb4099813227aa2edc0112499098e1ed83dd0a3a098a00dc7b304b6006a113c4a307b9006e00d8429123a1dec3d986cf0002474c2f090d908a62cfc64a8a910946129419b82a303121c3c09e8fd90776176c7e582270c62428c182896c967f128c740491d8f66096c355877a901f2cfc4eb477b8f66006c000877b0c4610a40f5905920ce14742cc83db07be124c8af91b68ef71ecc12d891d1309188e40786230ef51ece31d87b30bba162419b83a503121c3c09e86988f6718ec00d84a5094615f42c184290bba006c36781eb012e41643d9906715de14940dd84bd214e057a80bc49521053ff604088d28037006c3658feb80023c6e8de85e099731a1c4344af98002004c2db85b91e35253e03381cf2122379a337c3610cdd006e00d83a503121c3c315813d0bba1a66365800100262be47b0401b8b12000400d83370d31006e2ee85890c760cdc00d86470b0615f400080131bc2193c2df894f112626144b688c700ce32e4650898f13260bf436091568037162419b86470d960004009863b0bba2be4844894f00351a6634c83a716fe2b1c0628e1511253afe75f8ebd0cea3ae279cc595209d3cae0a18f2a9e5b124c74048478942211c85f4ddb8122376a6a0c09f1a813cae06892069a973be45144c539a9635346298d5a822b2d3c08a90048597136c165480f9e56203c65748a18cc60e420f5cf2d03d6103c4504f2d9e5a3d0c2048f3892c725b44c083771325037e27f8feb01be45ac05e89629fb302b405284909fa725840584f2183120cda062c0c51309385603388c6990332e41888c4c88ab17d422a422d9e32103c7904227845a089c11f8c80845b324c1168e3892af00341f04337866e385238dc71b03d925564ab89549db7102476d466f8b3619ba198cc7506613f3e1b482e490f3448c78c456583c61592219c0010865216e7e98fcf1fb23afa2b2c85b0bd912d625a81c0846721e44a7823325690cc691383db21ce15941984ff98b8e034c15a4a1f963a3192307c55f26bd05ee00b817b21f11826260909885d30da417443b38c1e1434304433b8766175219bc33711c60cec50f4b29a1f2441a31ad10700322ca22f6c6410c6a193c2f6906e9fcb16cc95e47d38fa637927ecc3071b893f5e1b482e69f9f3f4c7524ef994fa0e0c4954e0585f23be2680cd011c093e6e19183550381322e64590409f2b044415f4f8584c2066c9a14f638002174405c93669eb706640c981c09e9f0e941b491949cbf397c6794f4d918e4b4c47e4d7180520da60818368977f0784192906c91b32efc6b8847111b13cde78f88c69e6b0d44218496b8d6e1ab432a41c992d607244b942bf857e25b2792ce111fa93c7e19e937893eb08442b54831810208dc89144b5896a27d2083c107020620c41714e939d26370c69383111d653a6e2ca84048fcf1f9c87848ed86160be474d4337867a0cdc47649fb9b8a448c75a42bf946a0afc4fd4de98d8a19525c2d2751bd22e1277fc5f30c393aee18282ef1b8124ee4808a39022224ea5cccdc31a4e0be474c45958b2a3bfa577caef17313ade05c90ff0ba13a561e0920f0809055e0888156839325dc0e489049d2746d467983071a71397e1878dd28d571aac5144e4da05e3fe2257c4af1b8913e608084f89c8718543274e118b36165c3224dfb867a23d2415c82b20f137a693a902b08de3f126d0c41d243648a26a0cf8d18d52e663d986bc8ea72e6449b435f86be1d4c1744b2d84de2cb2297d0cf0a5e1da269ec51d0a2a162a69dcfcd21fd32369b5898897e705b45f94c858862109c635c727268e181a34dc5b30d352f5e72882b297ab433c2184b99920e0afc48b4b859f1e11c47c346f78dee3702596c2110a611cd62f3873495f31b2c57c448d8b121232590c08122e9205643a881495a3020496148178b4e49921bec81706f915d61f485748def00d437b4acb81024b22548c0811f3528ae28a8fd6850f0204143497d90ea397a4adc8751a791a665eb8a2a89ab1a6426a45bf8bf616fa0d5c0810355250e0f98e4c82cb07740b24941871a4d3a416c001086120766938ea71b8642ac75940b9810202e2401c81d09c2250a3edc93f103a24f2217c30b061a356a15ec0d503810ae66958dc705f23a72151d3691311031645582bd14190006217800080373bdc4b640018d96031415c80010c560e94401801b0546256c97f85e10b721f6c05480a3105a07845c2482d86660f8c4168cb0909b05848d047db9bd23842216c7db15350bde18682f71bb90cae47d8a33067a263a166c33d11fd0ae64ad800100361b2c15180c50b9610b497f90d90bc216e42db82b9036a050409e80ab166a0cac6db42b98c5613041d280d7066607cc63a90d525be02ac4398cbd19e2)) (q (ReplayFast.packedGroup 6 0x35f233dc6790cf63bba703cee70cee3ba2337c5f70cde1af2421c8431a552cee8b889e4830f00045148a790b5623c453b892b14f613240c34aa5a13e15da51ec0811bb928ee51e85a314752a1664893012215203e00080d713d2203c7408dfc8ac315841f044df89be28a2520cb3b154928fe5428ed094433ddc70344b79d8e3e1c2e78f88813b194431f842719a6027425b487d877621f23d1c8d9141228e45208a2113fa1e8c51f4c6391b23bec14a8a2d1f26318a77dcc8b14593ade0008eb685030a0412e4e81998a3dcc5708f5c86cb0d940dd4e0f969e18fc3288cd306cb0d9408a480990123c5c71882f91b39382e7059070928b3fec4a24de583c2017c0144aa59eb23db46f28df894df339c7148f9f15c23f0a450c68b11421a4a50ec9e70b4e2a924a2cd7d0b8625120d3c9e7143a29bc55281a7154d12de25b8e9a880b198420249bb9e6632e22fcc9bb0d1e322c2fc88d91459331e1b48cc69c0b2db48504ddd93ae33de46f89be89bf137c49549778d5a45da421cd3507d631221bec37d108525d67028df2839325d44bb85a30391248687589209087210c4df4cc79f9e170c2da4a4f93aa0dd44894a4b99ee0ea215acab5056a3fe4740499f930625ba203c109080d0dce1b9837889671e8c4ee4407813a12cc20349259e8232cc1f48f308f3b42b43ce4921924a137452746a18d42331a39ac92114951a86350899f0aa638d46ee8dbb1c561cd470c4cc79c4e3f1417d8f10933f3c1c70782fb1f4126764ce85a3133d026e0e08369013520667b88df91aca206477d4a4b924613445254bd789f613745eb48b1998e072c45850c39d962c746e84fd1935a168c4d74ccf84e60a5a666cfd11145331e4e488fa81bf073c06f4c6d98da333243ecccf10fa331a6c2c40f0816361241ec83d1b8e14ec7644fd985e6349262bc20306a1210e4218c569e5302e436e83a70d7929561c98fd89393073c79449c38e4a24fa476cd2911da37122dad0c30b6926f64e189b3139229544de48519b8e2144695510ba2163b1a50fca1f1925443604089da9efb02d401f8f7c8def2c7437b8dd2a2172c746e650fd880212ea878c46d08c23b8a74ec09101a9329e7668d2b1d3a4afc6e346f7963a1bdc67946a198e633a417d8ca6804300843504aab89d613bc2788aaa8f3b1e746724a4d8b7a4b7a49fc03f025d200e78e8deb05e63bca010c021098a29323edc7db127e200a875c4db09ce248a874c1250d293f468c4896c9ad704bc8fa8d6a9f073b7c2338ee898fb08dc1218c4692e30a944b84aad9f062ab260ccc4f1ace08f467c4bd7926a13144994b3b9aca37e417c8efa80e31b840038070823f03dc08f42298fa62cec77b41f9845207e2115d12b10fd06e60dc8c1883ff08ac0ff49f5a21a1f4a1afd1b71fa1026e04d835e8b8b17144fa4add90ea2f5a536ca6d15b9027e2ce809e8a47148c63e4a2b90ea28aa828c1e52305393e2ae8e4e87df03bc1f7500d874649c20fcc5cf03f12f164b58bc499870984661429183c20a4260cc1ad183137fe04b905095f72bec28b90a69be31f4c5c08ef69bcb2b84660437386fe0dcc4944a6d86e60e045364127824e049401445db8bb640321fbc3f713c535ae07d849c938f42849a3852e86f3288c1bc89be93771b2434b48a9810226fa265c9bd138e27144e484cb13750b0616088a88d2b07cc015869499ef4cac3ac47d38fa635ac67b8dff19f133de18183011a111f4e3e9842f885e37c41878cf6976b13745da487990f237926b5c30505fe0c1c6b550e786d20b8286ecd651bf20c447b84921898a137449048119022365a86ac4a5077d113e00f810d089e1012109cfe10ed2084a862ccdd1539410676f8d3308d63ba2704ce091dc92bee57d816f20810b7e16f83949c1332646e683491d9d065e252843a8323065c0c88e7a8a7f4a8c21345278022485a25ac5270a7e383429b8e08892b125c24a84b49eaf35741888f56a1870e8c170435d872a0e8c1ae4fd1802626e47e84ed59daa4c3c64f4171874605c27c9d03d24153dfe7bf8faf07ca3e4a85fc3110c6132961f28ca486bb07041ae86bca173492c45a503da19e40f25b6d30b019e034c1ee495b92b60b7c5b650b5a6063b9281ed03d18ea144c93e4e2f9256134453b4ced893e42fa63cc0e723652e6e9b9860693370f8c1908c1a8e2733b4717871318f10aae911908905562e6a4c1c99f1306266a60dcc1b10552db65b682aca15b090c11b8c72a15740f49174c6d848608dc63644e5825a322c2728a38a1473b1476684631d8d0b264c282c91155428686787270ed1427698084652609423e0188035188d18f60f18207054e18f27bbcf771f0d420e12b8341241535c60f9802b03c60a94102826d1ae141e6052906f815a00a2836c32124450bd617a88ed1b8141ae806926701f603f465e4a63945a298c1ba892e9eef3ddc71a8cca98c7318c5045041a14e2bec28f9162857b43e419282bc85930b2453d4d0d9a1a4be466e82c9247d40f68678c7512b64c1c156503784360d0410b4c6f84ae0d04637503396da0ac2648cdcd1dca08f464c4c7b957e04bc65880ff0665243e1d188299052324463d4213a45e084c95d8057084d20a64148c7a819b033481b490d921a243a6c8ccd5061a0d4a593cd91164d40ae185830d1af12afe0078abe8e8f) (ReplayFast.packedGroup 6 0x409c059887f0d6612c479c8b3e81e303c424ec4a5225911762a5845c86bb475c349412b9b1236146b9840d1add03c621a820b0a120d740ce816d036e1b248a990af025602ac0768365056228140788c75203a0cbc14384b3041614240ce81b7215e25dc364849f092a1272078c287046603c21aec43506ba0e3c10585090326229407380ed180e1b2425284a30c96194c3458f8f1d8d0d761ae8193114a219c4f38435197a029c05086ab0dee2c524f3c38f03262294433835d071a082c4f3897b04ba26124f3c9fd1a7a191c252900518a60b0c4f349fd894a191c2c385810c763fb462988870c9d219e284803901da4aca1aec8a506ba1b2425189fd10ce4dec31186470c761a2c3308f3903d5219e364820b114a128c4fe835d071e12943648a1f0c8e161c2c0863b1fda314c327886710c9287e4e592f1017232e24fed119208e1a1c5e2435d86ba10d24e2c68b1396197c32e8acc914b082c0af46f78fea32c21aec193071e082c28486c9014e039c07680a102be32f460386f710ee32c41ae83368def097437b8c9486bb0a04323835d0d15059e41590cf138a22944fe8a43148e059c5134497892e0702105c20b0d92066c4408dfe9413428c8788f8293ff066c34942278a4e477a109c25526f5082e36489ff071e1a4450f861522a625dc13091150c9e142425289410c8e121c55f81df1412089c7a8821323b6081c10580ab249207ac3fb8c951629084e5a380ab007e063c25c82131796436421a4227894a077c284856b044e10943b9893e943f41344ff4a09871e2816325869292df09744b749ff894a066c4bb8093127e270c07d8cbc93971a9434549c784c23aaa24ec2610a12454c4bb8eab0939270610e937b12f50c6628b85131c4a0c624d9d03f239646624aac3af17110d6e349835b00e5251e05c8ad28cdb07cc01581e11c8510ce817866c886310cc21841218c56460207ac5e701ea04824a2c13706724d32372c1392561106e05f907308361b9248fc3c91a5901de03b937a91b7129421848c180022302196cfe3065a17cc29848c191a2251c4e089b3139a320c4e548518c5246b2259c9d913ae26d425989d090331b2c78d480f8002224a406c001237915762ae935a8fef30cc8fc47d7805e1fda3d1cd35047a312239acfe10426405c24e42df8b520b7a388cf2312a91bde05c8eb71ec61f5c726800d250a43e2350d0c30d2f4b7476545f99d9a327c1f58eec8b3335ac25340298ca600a204fc483025900a62cc81d1013e00fc07381b90142066c3b98261005243e412b4599a0d6027a146c28d146515d65d08eca8a5f066c83544f386f204447fe409f8ca6027a272c08113c112fe5028e60896b13cc1ef44b193fe3fc2225cf571be51016289851720890d162cc84b1209d0b7e2d38a9c851b07344714187901a127c586417b86a642fc66a409f81de039c12b81e1043a000406b809f085631d40c383410d9a0a3405384a5078212d40bd8205056e3fec1b488d91412291c51c89c50b4e1c8a0bdc0a7078212d40be842b01de039c00080d7198e05ec51e8c8b1c6e325450f86f710a105ee05080a71eb62f6c0bd428d885631d414682df00021294349912d06fa14ac40789e927010b7e1cc835d00e50a368d786cd085631d407780e70002331c10d8f11241a144c28f8c8b10da3fdc25288a9050e128c67b85f91afa1394542418784ae061c04f40db81b61f320c3c6cd0682028c05480ab04fe10ac63a80ef01ce078410e84a5094618fc1e0854f096a05ec102820712fa36dc57784bf1cf23fec0c3836911b2322c388891f1031061e14a82de82f7000406b8cc7128a1e8a04fc28d04ae0d0404f856925363e4c46a8e0f1979027e328863f06820a340bd80ef01ce095c00083450862027c867852f0b8e101204fc0a101de061c04f82871bba3fdc2898517201a29544df409fa59e027a0c3c0ef030d0d16328863f06820a340bd80ef01ce095c0008431068a433c29782a7080b112c4e34345a35e0004429809f18f20a1c87d8ddc851b028c054817b01de039c12b821d01ae0d0431f8651051a2ad46f2849309420da41e08c62851b0a5c05480ab01de095c00080d708620a348508d7104d61a5c645882912422902146c297015609fc07780e701ae0a3404f8f7912a643dc04d817919161cd45378ab3146e19dc2d18fc519d23e842ba8e2a813f039c000809f0d790a36073800111b60a3404fcc85013e31e20bdc0ef01ce095c0f0817b068a017c46a8ab5100e0e441cc866319a50d160bd8257068218fc328834506ba334c2e3882c86bb1ac43eb90fe868b03bc0738001068a0e4c460900d1ef2147463c9043209d0d160778f110142061e18f840482f7000414a8431219e420c14a80010862433c055827f01de095c10e833501ae0d0431f865102f60e541a28187225a3fdc23c85130a66145428b91cb18de413c42b80eb0d4228dc51a85a314dd061e055839504fe0dc407780e703c2035c7988db700b643e41ae817908a6061c07587231442102c7bf4f319ff60da42448c6282f719441a08295000210c486780a3015603bc1c584050032409c0bd44058002086c429920d0a3a101463c4f11872246bc1cc866324193c1e80d8630949f173c67243798102244a1b9c373149e0de277dcbdb094d3b1e46c910d1d0332545394497892e))) (q (q (ReplayFast.packedGroup 6 0x6f48f685dd084d033692785db032a45642428483002600fc2a784cf03de48f435291d5098a167c066844883df046c17b84cf090612142a7847d0bb6493c252803f01660654009811b03de10ec2188ed9084d133e2ed8195031e1284252811b07fe0f84291843a898b004c91e86a5084e167c224caad24a50e6e75f867b1c0d0d1e2078eda85ef06f47be42d59fee32520fdc93724a2224208dc73f201e046c2e682f7005607cc32984a504ae077c4b4411b868e0bdc39f811b03f60e6c01581f307460e9401f89f505aa1c743e4914f08923c84252825301da077c03e444997862ebc5db934517710bde39f81fb05ee2e342078b9085ef0bdc1a3c19b07361acc35d86ad0d6e44fa17bc39b098a1cfc2248bcd02362e8c61b82f70d5a1acc34783a7068e47e405584ce868f2d3c5ba8c2f0cee0d1a267cbcd0d5a1acc347890e898b1ab41cd86b30d1e11241d384cf098a139454d80ab09ce24d2262c73f074e1124356839b0d661a3c26780810236136c26e8939015613144e744cfa3d6136c85c434780560e8c1d3829b068e282a262c3a314da2c9a224c6bb0d5a1784224802b03e64dec5aa8653003511262628b4f043a000401f894b21ca07ec05980970891131610e827f000243940fd84c508931124606840b185d1316431922108bb066c14b4449a01e07ec013871d0f920e6c08d8001081e310c5d585a109ea19e42048bd1182a066c431439b87360e942248337073617343238bbb164600ac5638b7f147a2fe2224d37b0737191c325851900550e3e241916e86d328dc1c78918842749240298212867f131426789ae846b00a412e42238446283c482422382221df210cd0cb0ea9021e2cd929b0c9e199433780868133368c04c41ef92c2025419184f683d3443c400411f8bca2d8a036c06d1b7101be23990cc80db00045b8806f1c66047c73f806d0446322401781ef03d208d474583e91d0619242b4805f10e23a3c014839b04323a2473883130c09088e036806f21b638ca0f4c06300da047c73f8b7103d2475c01441e980de38cc111806d023e39fc0378e330002035c02581e9046b093422e41e9900a3a2a036ce77046a34740768c89029e08e40378e33060a00cc06b8e67010207a438f871d0dc21d24036833f00960c4c7c98e82846b08d40768c88846b047c73f806f1c66035c0318e6701022d54745825d1c6a088e8648e82843f020411a900683df08d4733412384720c14091411f80de38cc0f08b7101da322407380ef1cce020411a81ef07ce0fac7418e8b0ad2017c55a8f9310e2194c94d90111d1239dc65e83691b6e024c68e8305029e11a408f41ef81da32247338235010203bc073854700de38cc0f080d716e2401c89180450096117c74181ef1a3a1dcc15b87d083df11a4224406f81da07cc644802f0446087c0f78e8f23ae39fc36f804901ae01bc1f586471d15087e644821f0c9215cc017804901ae088c03786df8dbe1c640d58e668c9329043248e8a843f27f47478c8903e6290c1f5821f1cfd290e644804901ae201640288d694830fac2b9d1d71cfd087e7198e67043e02042a28c89005e07b438c86d51cce3a348728e8b0aaa173c2b949fd8ca63a2a402c0811ccd0b5e23e90a683df035c73b81ef0e3e1b8418385451c662fec8468d1d05ae3a2c1f5873f1cfd0b5e73b80d703de1c7c3708e33060e15148468bfb1a3a000438b873d00c62d5473f83e71d06399c1298be91d6e201414b8e8926720b5c73841ef8a8a00bc183823903dd12a611e8be0889321c4744422184423082004cea313fa39146f18081043e3c5c2a080090e2e06ac90f8f050e7e3522004ca411e1a290c6f18f170a8227f4722821f01021cc47f98783118a3c2c14f9203083a3c1473a80370b22099c002800920ce2d3425482630a1e122c22484931e1d290e4fe8e45053639d414c8a411e1a350414a905a947b15540d587190daa1c5c7f98547043e02041f58b7b242a2e7a4fec9fd1956289e0298ac093fb27f478a8a3d144e3c34520cf17081a3c4a51ec9fd1bc63c5475180810c5a1c6436a82371e2e173c2854a39849e4dea4fecf1713fa43947824a2787d60fa4782829f1e15288629d823d0c5a0fa45d64a1f8a7608f41f4804b0fad28163158de893fb103c78941b990e6013c00681b9032a39ea4f5c19913d63d6a4f3cf631f450e0e483838312d912be25791491cbd26ee7758c9d14963b4a259c0ab01e212cc21d4977890a477a4abca23214a28c2452c30b1849219e3088acc88b702ac22d871b81e210ea37bd02b089512ce1c790af0a06116e363838f04c23e2c34843d98106006a078c6c901e2000400983d90c8e1854308895887b303c4364868b00020f0600983659f164bfa1aec5410e350ad63318b5084170efc1e0851312ad059e15a876881e303c4215801304161424364835d02ce22941b292ab071e4454056819d0d2237fc0db816b0cbe109c1ec801486cb129425990af01e2082c3648509033a454c1b290cf01e210ac392820b09664d4436486910cba116c6ff835d041614240ce816d01e210ac36e8d2f104a42747ee44b381e210ac0b380131375059e078835d0856082c36486931fda42dc3458371071e0e3445281150cc219743928ced1ec2391c46c92a902cd0d7621586c906ba475c8968041071e3fb485b868b093e) (ReplayFast.packedGroup 6 0x9f654785a3151909d66838cf30b9e34120f4c26b06ce06dc0f4422f804a01047e9422594122a9a0cbc5410a763baa0afc275022a0a9c8f24131901a10ea08dc8b9011f046446140718b26023a015c545062201c2012c02b004a046c35d91db032d00ae076802502be00ac0f990e504ad00961128025074e04c43fd4225a6f62aec1d3802b03e600944f3811b02be0e8c00080ab1fee26043a98041014614540b0827d240a0dc496a84a51da1046e896815e804b08bc5bf80250c962e52012cb1f02362bc4019802b0a8a0c440128b8f044a1f8438e87c9074a2e2c5ad8b7d0bce182c2388b8c874b00ac58f8025171e089408d8af1062200cc3f0871f0dea1c5c3c185e508d62f8480a900b09a62e32012cb1f02362bc41d28af50e3a1f241888545004a047c5c54025804a057a1d2c15f16ae2aea117c22f171e0e945ca815f066a2d5457885fb00562c7c26a854515ea1c5c38e873d0f92047c5c58b5b187e2df21d2c22f0c8e2e3a117c3a3074a08bc5be8aed045e2df45ff8af116b62e2c5ca85370612047c3f78721174e2c7a117c15f045e121c2b6833512d508be01583150ada0cd40af86ad0d6e18bc578802b045e15b419a81f3074a096c3c58ac28bf70c4458f45ed809200c429c855507d62a920afc11b02bd0f6600083d88bbf124c88c43ad8abe18220dfc493037d023e1d6808f230d176e20e90588b9b39bc7b545bf8cf2365214ec53d053a18322d0c3ab17bd167e0e685d889a30fac20944b19d4a216c6e29133060a2d1c6944283868216fc669403da09e45bc23c803d01da4cfc7ed915f25fe01f4141843a87f7000c0f8407180662bd48fe80710e3d0f2e05892830169056e945854103b21344205840d0b1e0eb47c3804102b644b439f845f08f212044db8d931f723f1401987e305b2179438b83fb0e2a1e0c3688445008a122c1e584b11f391616076857e82b702047724007a3fa001c0ad44d189a23f7a2bfc1b9232d1346268873f1b0d134670d912d23ae3edc23c8faf1f5619d416c84d1166d0b66188853d0bca11ac16c935481cb046c07241b9823606e20b3c0d302cd09e61d1827884331acc10c45738d92409a227c4d7089d15a61a0937a8acb2724458455980ae25c228cc195023642ea21fcc6f04b910661d28bbe857b0e9415e43f58a9217b21d0c63521310d8e1d3863c85eb3e1463d42eba106097216ec1d1100d04c608d813085570cf43cd4271a44a0aaa10cc5fb06c5071608d906a83170dc417a41858a9215920aac1e316590306331838d0ead01360608a77018a01344788a0d0102275c055892b038a058c7178a290b5606143818779223e10ac53840c1809a0314060808113ae22040558a290b5623c449581c50152000453d8a7d1a96168c89e8a61268e2e046b440c5818201340008a7b0102275c53c86c3018a29f4055892b02aa19840c58a61145208643ab8a7283170204026800113ae05540608ae504e609c49a392d910de031453e905f05ba0b6c03c8db704122b3412b4155809a000404089d7015628a42d5892b14ee058c53c8a7b0d860baa062c04d0102275c0558a2911e229e4512892a8183020402689d701560dc402688f1000229ec04089d7125607140628a7d071628a4530816102aa4684381905d0f6e41ec53c892b02c2013447881c5141a0e842158a7109e2030436c8139094629d20aac92b02aa137453c41559256138c074c4a514e5031649584e7009a000453d86bf11e224ac1b885a3145216ac062869d14e612945128a78818b1ff4384818a809b473406291db0b7610c48e680c523b628a42dd8a7101d229f425284a3009a29cc53a8a7725d6138430183f5087e3ecc8168fa881d3473406286a901d1013651480c5239a22ac50680bd02aa129449584e70ce23be42d5818b0e061de4539812d0c0601348f491db085216b4538841907e604aa0aac8ab239a031436788f1039616245068a290ce210a425284a314e229cc53a84f70c06045c09c92590a3205540a9833500c6097228cc4e10df21bec3bc87910f96452c23b840b0d0513de1c4906289eb1b1c7f5444f839a45021c1c0290685093e1c189928357093c0d58d7884a332d46f0424fa1ca013458c824f18be36740768ff7087614542848d9724922c2473d8fdb081a362a127cd391b3636742e780811a1228846c08d9d089e4d8427b8d8a809b34240d58d790a32362c8728d390102013462f85cb1b36288414f8d80835736742078d96809b01340d58d78809b47bc28a8d9d007a01340008ac1002e46dc6cb840d1b163f6c97f8e94835700041dc81ab268236020d5cd091af201346cd85cb1a7200dc29d8081046e2ddc8a3918c80f708749bd404d809a2d5c6bc404d809a03b49bd821d049e09446848d391a26356c0d587171fe613d46c088c500460a6418987f6809b03b403d85df0bba34e46ce8b571af213d46c08d1326f61564026808116320874128857f0b0a34246ad802708161c5c6c58ff300462c1418a8d23001217dc85844f59b3a2f942058d8a899f00e48c9444f9a12344c22784f5099e35e414f8d8b0a33367427bc40d1b2d13d61a48d80899f08c42aa802f16ee1c6436a8b6a898b0bb4004444f810234e2224c10b089d0bde0de832f1cf907be7c48ce707ce3e7a066c03f2326128425280cd02363df443f843b0862)) (q (ReplayFast.packedGroup 6 0x11cc60f803f229d06ee018832f081603bc073840f181e06ec60083e7079e408c4094451962e2e4c040832f186211b401f80e701de13b4277875d184e3fbc23e818f0156125c4f7845113d91d7619780310eba0f9c51e49a3865e27f452089fd1346053c06b832f17e214f45f3847106122e1c11f80071655268e4fe806300020cbc5218bf117ce2ecc2388029170e268c3298bec934713bc27585cf048626b44d1849f134d290e1978a4181de039c5108a3d0816103c60781bb180128f66188c05081206ec60b4a2187ce0f3c811806e941f303c1ee8c0093fb27f40768a0b95b6103c57149fd81da2b3a1e9c097012a0f4a4f5c27f13cf1f8c59549cd85b22af23fcc45f2259067e27884ef033d101e369829f23fe2ff21ffc7f926690f76249841d07ba2aac203850907fd0f4e5b783d317b927265f683e9159d24f62498262923f0f944098903a0460f32374c7210f6108ee11d8abd048a2d0211dc23b04722b7a239c46d08e62c3a2a0c3e507990cbe622832f16910f3e27884ef00960f9c1e7432f865e240c5fb432f865e00bc2a090e5188208f448f87170dd207b248fd0e5188213c436983d118120a7c48f432f95ce240c5fb832f123f30742068c38865f03b401c832f2325240e2078c388dd302045cb432fa1ca310414f8c0904fe2d245cb85cf14422b9c7fb8515004908663578219065d19ee033867b0dd2054a480c95d066d166e2cd863c8d3729f453d8a79141a23c42d1869a902f205c52889cc905b000452e85d90d71208e93d8e0c8f0327dc6de8db68edb240451647698976108487e470b8d62114c8814703a58e42a422b46d18da20f6c381816d210914fe3b4853e8da30ffc1ee45b1991a208c14c807882b3019c0e587b90f761bf47f48159035219ea27ec903148a24f220bc0f1094d0f266738a4f19310dfe3258382843f1afc38541e7807e1df203cc855142228b403c89db03ce24bc096901b06fe087c1cc83910cc60f240008a8d15161b0c33188f5082e425c8718a56882f000454685ad15950f2636280810856128c53f8a73150e1c0c48f41e780f2276c0408001151a28b40e881e7151603c45398a8f04fa1afc1c0842b14fe16c42eb907f0fca2a243c0816f225a128c27e8a8707923dec7cf8409082d079e03c89db145a000454686c3010223d45398de70f721cb436889890ae201ac19e81e704911b460008a8d14e623d436184fb03a20204063876d1392018c41685c706a246ec0538207040a169c36883e1225a39824e4d22b24822a1c7d38a568edb23d419c8a571f4e129a03cca2d0eda2a2c5398079015624ba03cc8f500022a343618de70f721bf48718a5713922624101834100f12726035833d02ad21361ba884c8edb10ac53f8a7300022a342518a8716da0f2405585b1025a406c6968d7b1afe103420785cf082e1db41f649c789462a1a2d2c0810b4a326a01ed041007a34c423181aa8197081c06549af9baa26bc0d589b785f200224d7c2fb179125c66478eaf07d23aa201ed04108ca11c47714025804a00f21c1c02507050a0e012828285d300941744087804a021a4b5c025203d02660128098846b009411a4251804a09420c8c025032125a601289ea8517009414544fd804a13f24b0c025138d00a601280288a5f00942974561804a15824adc0251f351cd60128734813b009404e466f804a19ba4a5c0251cf10a060128280921f00947924905804a439a04dc025013512560128494887f009421f4699804a1a62461c025197111560128454908f009442348b1804a3ce23bdc0250ef522060128b2887eb00941fa486f804a3f5a0c2c025030921a60128e9a85bb009416e4859804a384241ac0251eb516560128594863f009418f480d804a393a403c025180d0fbe01283ee86b300941ac4805804a32f2322c0250c8908ae012822a9003009488b43ff804a0ffa2bcc0250af11f4601288688f3700948444791804a391a3c5c025155d1df601290768ee700945f74757804a3d823a3c02512c117d601285f48e07009482345f1804a17c22fbc0250bed1bee0128e3e8dbf009473d464f804a193a368c02519b11af60128e4a8d7700946d846b7804a1af20e0c02503811ace0128ef4892f009424b406580ca23c21ecc65307b11ab6323825c8d53009415385788d1f0c1c0d5434999e634b469a8349189119ee0e591368197032c56e464990b22cec48940d5804a077c06a90768c7b00946f046358d5e20d2072c0e526f518be29d87468c1709ac14b40798fd6031c43a917f04063d3c136936700f23e62304c1d3014a456483742db80220b6c25c4499993a32642078c92873f31241cf8c9683770094229841d04c610c47d28c070932141c0dd4263883a098a303cf2718b518160ad8eea8bf710c409884268a7f181c29f43e3843a4dec1f144d58bf6359c1d284d48bf7359467c85fb189e00bc2b68c191ad20e946ae860516ee1c5c3698ff70a2a10346b0829f20b24a7c6af460599f20e946ae821f1ad209fc14492731a3517ee0128d69074a35748f78d65081a358428a856d0079164e1a88b6d094610e21d3c3e72041087e69480ed189e33e406b802f1ad215041d38d5f00962c0410f8d6707ce13568728d5c874f35a41d28d5d053e35842068d64874b35a42078d648747031c13582ad015239221b3c26b12b5) (q (ReplayFast.packedGroup 6 0x2d4c8ca8b9d062a25fa07cc11d17da050c595823d0a76067c5d9821315fe07f407f8b9d05da03e49098bf483fb009408e8aff090a07f2109c305029e03dc23291fc8287050c0cfc64b0049050e0a18a0b029703b41094143800600940a183c516e62f620a1c02523ae2b3a071c469265e0ea2061c101007e437c7c2818f032a0adc0618143038101ee02e8019007e063c0ca877a806300fc08091130d2a02ca001c1bb01c6000c08e807a8007000c08e803105b1000e07180030376052c1f283e715bd052e08e89c880070094071811d0c8e000c03dc14b17e1000e04b92350006009408e84f109de088403d8b87144e2d4c7c6819f0e521dac5b786db052a008c63583130216434a110c0250c8e00c607183e50061038e0718003800604745f18c1f081e309a071c11d01c62fc411082d997ba10345f34221868a009422987d081c7009407180ed247248d413f86470442038c03d8b41004e448c38b86d3033e0cbc2378c2c81c70884012847b0c96191c5de80e315be1dac371823b18062c4c134c03f23e90886012856d0a72154c2a086d30f9a0884325857704762c945b58ac88443150436987cd0aa601ec8494031881e30b2001c11d000600940188aff090a0882018c031000613c499687850eca06ec1348bed01da0f4456742698376067c5a984f117da0f445679319042500c6001845f044200c42328be68443000c11080f90f0a1d940cf8b5304d20b645674269804a13bc8ff864717d908860878b9d01fe07f649f8031804a47a457f400380061184234845f006203e43c2876503f900c6018822104d20f3c36985530f9a0f9c58b8a0115e509a601f916d174908860128647185900c656d8b0f01da149c1af400380061d643698783265a07f2001c02509da13bc018932d0886110400180f30a1a0ef41f283e704d208841afc977004900c63c28765006207f62a0819f004a07f4323832f96262d7416cc0ed158907f61e781bb15be0f9407140318f0a1d941e78025006207f4134c64715bd07f601887850eca067c3c6872101da06ec5ae931916822ef49bd8547043a30820ddc6470049052e1f28c3c824b03c409640e3879a038c56f40f98bd603e40a5411da3ae0092018c3e5120630ea012c0310ff200c4872832f09de44b423c8025023a04946118c27183e2ce420693371816101c38b4125865e4cd43c687210376049499e8c2c83770cbc5a293371879049619785e5006213b427781bb081a2d0459986d7053e2cba08ec025006244b423c811d21ca0cbc27684ef162e2c4c5858b0f0bca103436b8b07053e2c0a012c031225a11e408e832f09da13ac0128ab9162e2c2c58780ed266a19d4206878703fa2c1a012c031225a04940768025006244b423c832f09da13ac59c8b45167a4cd433a840d0f0e2ccc0fec7ad267e05f4274402581da00c48968479065e07f46138025183d07f6188803307fe05f45844025806244b423c8ff70a2a4394197840d0376009460541bb89da0b62092c031065e13b456b89cd15c5047639f803081c713c4277826880630cbc0dd80e30062117c08e8bf117ce11c42318aff17c62cac09287172062495c5e341258da604942068bdc824b040401f919310c624f434a8bd9033e2d4a08ec03108be038c197846d08ce11cc6188c1f167a047438b86d3079e102c507411da062495c5e7403183760494018835f023a103c1ea803f065e13b4275919310c609fc0be819b17a619e418684e90dd207f208ec12501c606ec018835f007e0cbc618840b181e464c431827f03362f3c818830d0e2e45a43c183e7023900c609280e3065e08840188a210f0604761e99335023a103c613893d07ab102460b411d9862307c205893d181d00c609280e300620cbc2a181bb0de21c5c3ac83bd023a0d7a1e9cc01081e30121afc75d167904761888af50fc601ac13f8841023908864d18b0e824b06ec19784ed09d62fc45f38675081a2f7409287170f5613a40be8863016a27ac57f4125865e2fc45f3840d17ba19d40dd84ed09d60884274817d10c602d457f812504fe0f4c3f74221865e2fc45f3840d17ba038c0dd87b10f5e1c843f6812510c6066c4094125865e1e0c99a8be30da62fc45f3840d17ba038c57f8125127a2f62092c4f109de012c1ea850f20260c4459540e38376004c19784ed09d604945f88be7159e19d4110840d17ba133c1af827f02fa038c2748aff0f620f4e39089e681c713b4275817d031e065427486df0f561d8c3c183d3266a038c5f14221824a2b3c5f381bb065e11c42318aff04422f8a092c1bb065e0494236846708e62b6c60f8221a32e13e4028804f0a3104960dd8013065e08846188adb08a22c3c59e840b181e025c431819b031e06543498bcf0df619dc18681251491114661881bb065e00d42058c0f012e133c6d0827f1802247c6168a3916b2067c3b587210fc62cf2110c451081e2b8c197840f0376269c61e8a3916c200e42a18653178226b4602819f0ed61c841108b44935b06ec8a249a780720cbc01a840f123e451460243dd87ba2c1a4d1c40f162d1d762078b4488a3103c58b858515c506ee4fe89a303762fc45f38aff007e11443ae914f17c5204e99d8b2a8ebb0cbc33a84ed09d64cd43c387ad09d205f40e24451934606ec57f80e701de117c0f341bb865e11440dd846d08ce) (ReplayFast.packedGroup 6 0x129404885fa81c7000402c86cb021606c4020912d090202cc25280e30ca906c6000879910fe006c52686cb0bc2042e00087990e4a1b2c009857d0b0643942ee863d0c76006c417810b0d32021c17b90d6826701642ee8ddb21ca160c29186cb0002004c31e863b0cca0d148508427036e06c41458881003504c62528430821b1b2c00084a31e35042e00080130d5e18d408a4087842a0e8413b407b90a24d6202bc0571d39017662d8c511062311a02cc0010d96004439f857f00b201740ca818f10021ac403d801b156a31d424d810a80f71b2c32985e080bb08ec00840598026189c1ad807b236d004600886cb000212942508131156a17848ed90e507b10046000912d00b200644dc8b7308ea476c365801906b61adc0008013002205ac291800f0bc24a6c2c1865323ee199400d810d0cde42aa02cc059225a1b2c000801308ea0d6c35b8b7300ba16242be85832136194c8f6929b00361cd404390aa80bb1b2c02c84750bc10166896800100ba016402a805f236e20d400d805f00aa1b2c325869306d6128c099436b894e142421493510da10d863b6866886bf16542ed435b8d5e18a42b040e38d6a038a1a2c6b70cca21a2197cfcd052e464a194c40b1b950c8e01792cc85db00cc17643159a6e3b84016803d1a6e3bbc6e882ed95ea1c7c37a87170f060c445f0935509a6402a0c8c03b232e064409442e5809e20d216cc3050d1d0aee41486688477000493340af807248e405787bf04750a0630a86111ca2425a0f2c8990c161fea0a2c96d120e0dd44c041339e5610c2081c28100020aec2f9885703ca03d440280ed01de039c0a2832702060c8c0a0832904a608cc2f8886f0b1a36dc0658133247602e416c842b096a17244c2864705a90b664a4890d16410af6665888519910aee2f982e515da48b40b88280856b14240eb4281801e0a041c580b4850b0d0412942818be6003c8cf427b8002004c6a2415f85322154728400f82be03d400980f10c96003c13d828108723ccc461428195f2140a13dc64702bd003e0af800f0c9612cc07a801304f62264661836a84f7057c07a801301e21b1430a86110c8e256413d86630fa23ccc21b427b801e4dec0af864b0c8e25ec4b6815f0c961b1482a8617096603c425884c31b9a0bfc75642599dc23b7c2068ed684433a846e882f91a6d000e00183608307000c0c140d980060362106c0030e09080600186d883fb000c3e340cb8d121a1c35b400f82be185c11091db001e07f411084b302be03d400986c50c2a184415a82590d0e197c65a80cb0dba08341a0879b04010836009865f10ce185465a825504ba0834924425982be08843e8400f84b20254007808102be2c8404b913b068e0a1212cc2210966057c07a8259050e1a1c35e92330489096612c82210966057c13d865f0fa1096636282b483fb07f40af822101ea077c009919704ba094c2af83f484a334dc2378ee6848b191412e4221844203d407882450bba10da110c221048b03d40098f3302bd088607a926d0d62057c11085c10c7108868578199032603d412282570442254a122c0f5215e064c0cc823b8dbe4922110c257250e1d1c15e421384260aec6e34213806e00cc6954201937e062e476818b1fb233ca0fec64b02bd078e82884b8837f0954562825c83771b144e2415f8d8a1a2c0af80f50781067e41583211d25057e38d80f582be185c0af80e70142029c34989ff106a03d47f680ed070632c409e90970d8a146c3308ff7108d03d685b80f50a3e145c296894a81eb1a4c1c689ff216e057c22f80e70142029c05581d10ce205f443784b9033e0cdc4d788a91d663a646e18d270a8a00cc07a419f814242dc05380e703a21a4c1c6886f0972064c7f680ed01560a041ad82b082bf057c05080a701ce1a4c41a80ab03a2079c0cf8bdb082d067e28d81e502863fd44158e3710c9057e0e880e703ce03b4055815f03c607940a1908b033e0cdc1a182c3173220da0cfc1e503c2192c0c4415f814e44ec05581d11282039c0f380a10d8a067c0b781931bfe454c0af82870256380c334830b137d067e05380a101e23bec4024143810220ea08ec58704a1042e21281c081f3020444d80011ffa044c04084e509b203e44f141018b9e365207cc33513c21b0c700883e81c7376c21840cd819a270a012c19312d1000e0dd8003004a038c07c91d717b103e600183d301c7040407c819f0286018c01284f101c6042c6168bbd184608ec0918461162612142048c13083a4d8412c89a08217038c08080f9033e050c03184f107d608f408e810b181e102c618410b847a0fac27684ef021611841d487590eb61e0c36a84410a1e424a08ec41d26c209644ca410b8812302a071c10101f2050c01284f109da13bc5a08b39167a0fac071846115d600fc2428a9f110e2a8455183d7083a36ca080c0f9033e050c03184ef02022d04592849310e20fac122810a8203050c031819f037e040407c84ef092621c408e8c2c837f21c4574410181f2067c0a1806309de04045de849310e204761f5810b84b22662080c025020211ec0df410181f2050c080810b03fa080408e871d07d61d245898ba910e2053c5988b5c83fb0c141768af6823b2c74237840907b903e60cf814300c60094277811d17da2cac5d98be7047a03e45f1847b092606fc438845904b2))))) (q (q (q (ReplayFast.packedGroup 6 0x3d9411e830b1561002e1d78335059e076422f811f035633a47d98c351f8a3dc407b80330b1e08f4149830b23fa30940f8814d029205f40bf87171fe60d6c2f4800b040208343da874509fe0c741a58e5900be2ad4834832123ba127c01489d313723a12005c0470116002a1adc783075e1c54222855509162ad472c411f8bca0d6c26a8cc11eda4cdc38e87c921ba047a1adc29320121fbc39090310fc6316212cc31f1f7236347de8ce11f523d9c11e80330b1e0a4c33b835d0b9e096218fc31f081a3eb218fc31f081a335a18fc31f081a3eaa18fc35b17ea1c743a8831e86b70c441868d62863f0c7c2068f5e863f19d4149840d1b0606041c34315830e10c2172c29f1c310b0e1e1800d094247b215fcce318ba33bc1768ce685470c1c262413d827a36da146c2e712010a2e02083ca85130c5464e42799bfa0bb47b4427789aa19dc2df423b8cce18f210bcab504a5080e1988dbc83ef233c2d188cc83df3d0c1768dee83cf35540f38d4d081e35620f3d0e51aae44b48eb81ab08f218042b68d5903ce052c62641e79aa606ac0f38d4f053e07ba0f3c3e90aa6012c0f386d312aa1f3c68c84151f9a07be6a8840d1aa9079e1f487cd206a349a0a1c6030355038e04080e30002278c7fe80e30002174414c937b1d6e02044a4814313c2129421586cf00f244b47e6806b10f9050e04089491ffa038c00085d1017207343618db50f721bf40f381ef13a21c1c0fb80e30002174414c807909f63ff47b18eb7054a050c04086cf094e01ac16e9155122507de04089491ffa12844ee86e50d9d07be04089491ffa261c36741e781024a4a0e8c08113c5038e0718898837302044f241b782b646fa0d8c5e705fa41d20d3c1a705b232020d3cc692202311a083cc7d0c0d03160628107117d067641a828683331c3c19b419383a2456413082b6826704e40e58067083504363958eca820f044c08c88e4818b044c08b891a81370c342a285e5268a12ac3f487ef0f061c841fd844680f7166c56640078c8e439406f855b01da000407780e7000e02e405580a9014610c40e285c7084601ec148815d01364aec0628ed11e9a1d4c15f811125aa299c0d58303064210ba04dc0ef000e02e405480df0862171c05180e70ab601ec14881e1084602ac0e284530c8e439407680290f02031404d8a671fda000451b892103d607bc2d18a5c813706d4479809b240901ee32380ed00f6037c00380b90862108c2e380ab038a028c05480e701de191c87286b501da00045f486530922031415f810714cd001e3238007021a03b43298233026625b2086c0070c8e03d6076807b8052094a003c0070c8e439483088d501de037c2ad80ed01ae10c42e3807b11ba03d410e80291b863aa46478ea705860e9a07ac217110200349428093050e12bc460407b800e235432390e501da09fc05581c50ca639b440e400781da037c32380010d6a0cd487788d503c2039c07785ad0ada04cc03d80070f022fa444083ad10ae245443740078ada16b419a80df0c8e0004076813300f643bc87288d501de035c08680f5063e425400391068267216c098c52f1d25043600088171cc21a6a079c12d03a2079a06fc0df01e602a421580ab108a039c0ea84a512d6042e80d812a81e7191c06f80f3000210ac0768877094a128c88c80e71fda02e40ea842b0d620004422810b00f20a642e188dd021a04c43cf8399104904c613c80a1014e46ac8018cb11215043625f81a6821738dc5048afb03ed03ce00080b9085603b43238fed01be042c07989e91dce3b2c42283468217191c7f680b903aa156c1ef83db112a201c796880d235e127c0c788d9073627c2079c0b91cc224743c4840f108a3b0a06fc54b21a901ee146882c80b7107c218400781720874129820311ba001c02d807b16ca26fa03dc0b90ce201ec0a78ea71d6642cc23a8e6c80f733cc68a8289137d016e46885a711d1001e7058dd11a6e3ac47658c9d029e4b74003405989b626a200dc01b00b22b042c480df0682097202cc01b0e9e000443f91b723b616dc2dd8059010e06e42188509033a2fcc14b4059803616243a7800110fe46dc8ed85b901e616ec00985b70032005c006805904ae097414b85590412016c34a864b1d0e2fcc59a9003080a40fc0e98ff700f503ce0cc8193087d037e3a785891b5a476a043d1b700a20b9202bd0650801006e04387f10d960004009852323a617842db85bb108a03cc32a8af91faa44b4041801b0e724b7c02b84c1003246dc02d8b1b106a400c4e081d3101e07ac1958a9518c2333406f40f3810e1fc4291800101e646dc81b83e324ce1b2c2f085bb108a3c6c252912d0256023e11188b9011e232a079c6cb010e178438580e326f6192c043810d015a029436585e10b761fc402c80011e361294284912d01aa1c0c46c82a31d01021e0438653026604c2043c5dd21ca160c2be80e304fe1b2c000801307ea382c329863d0c7604cc1b2882f1f4a199421880830a12128c00d8455010e042c14b860f072a14bc107817d20f223640f58e03025603cc16c80330e75042e8728013052a156408589f7041e41e415d410ba6360cdc0ef8c5306c1038e000887f00b21b2c3cc80e30c96194c548810b0362129406685e10b7216f410b8c951c6e0f8c4cb41b181c6000432988188217010489691930166) (ReplayFast.packedGroup 6 0x26c07180b921fe21d412e80f78c9a08ec31d811481a30974071409b8136000404084e500c604dc97b8849225d026606380f3053201e404c809b01c602e49b38205018e21d406882dd094d034604080d71226044c07c80811092079a04cd12d01c60264062c0ed013b192c014409983aa038c05c90ff076e02742518099246a1ab204ec29900f21b340ea80b9018e128c35988d8813702e407183b7011702044e8407189aa3bc418282ef1bad01b6062893a808704b4021405b9ba20bec750404986060c040d54043a036079a020c15f056100d601b908e805f00d4019926e8043193431d8344803b03fc021400b801603b401740118a7e10d2005c49d21ca0104643802100163f9c21d400b80164394010849d003a25ec0248041190e1cfc896845f08f2004402d80ab000201847e88985076a2492030d0b71bd1016e07189711309012624e8021003a43947fb8517225a11e40208c87001610c402491cb0d4a12f40da8173051901267fb8515209e48f41d84047940a0cda008c0111e7d008624e80210082321c03a80210082321c017802900024394005806d0e7e3fdc89680e70862144c28b851b08f2472c02481b502ee018457e807112420724023805b013901c660d8ddf130501268e580e701de01040148805097649ac04b83e319620ba4024899e80db00bc0208c87015600a4071802102de05f400090e50e7e3fdc89688050a26117c23c926b07c61c44144806c804312740208c87005e00a400080d721ca002c39f8ff70a2a413c63c8fed0042011c0388dcd1d9e34cc7748ee519320c4457040718002035c04080e3015600b40388e291f3e38d4673407183ee3f442e7896d122228944d84047992242b40db4021808e00841f18319183501b66998ee91dca373476f8537168501663a392871b4500be89684a5005d01266ef896c808f0cfc02c89aa805f439440c843a805b056c7e140258d6e0d5c3ab40119ab207bc7a4400b81a200447fb85132536146c299912d08be0104045873f00da002c8eb829f16e60c54212802502fe011c0d69285045e09fc14a8235219206042f2802f1c5a341c63b8e1d1b7e36ac07b802d03ba01c2017d1d70016022c39f806d16e601047fb8513253644b422f85330a360044068829f004a05fc18a8425008e4a1413f8295035a08bc11a90c90302396c15f809b005e366469b8d21009234420c0ce5b19de38c47e48eef1d2e3974017804882ff05fc7e381ab1eea06040c3417f82fe07640fc81f11a0e060471441f998ba060467341f182fe0c340ec85e50d2600bc0f88be1070a47ca0f8ce5b047a017c7e18db301d500960be8025030e07640bfcdfd1ee6331411e817e83b30764186830f1a0d07660ec8d991a0e317413b802f095107660ec8e2924b631da0ecc0f7006630943798fc3047a339a0c3ccef1c623f240d58f75047a03dc45240d19fee144c94d8515225a127c0c383e101a210ac28491b710fe400c012829716da2da20bfcf6f04f21352008d12d094a01b48eb800b1f821cfc6c78e230622022c7df8fbb225a117c008843b16e6338c7708235266e08f4071871d01561f244a683b280231cfc008404980920a6c317411f86160c340d5408b85864302036c49308f2082a005cb73225a475c005806d1c560a7c2068e1e80db002c03682e50b1e120c68182c31c4e11e404585e508be373404085cf023e37e418786770539047e0058dcd062a109463982c31c4e3fdc289929b0082475c0128047035a4a14117829501ae08d46dd90c903f2369a036c29f00823fdc289929b023e002c16191d7062a00942128047081a06b49428c711c36372c117829501ae08d403690c903f2369208fc4790016022c7fb8533090610346388cff24b637da045ce21053e103470b400b9fee144c94d8041058611e48eb829f062a10940058025008e06b4942822f052a035c11a90c90116047c7dc8ce11dbe3a440fc8e56823f10340ad8cd71d123b5c0fc8e528117002c02082c31fee144c8eb848325360c542128047250a0a5401281ad045e08d486483e304fe0a7c299808b023e06ac90f87170e623fcc2068fb71dba3a3c0ff8e54823f022c005804105863fdc28991d708be120c94d8315084a011c9428295004a06b4117823521920f8c13f829f0a2e19d404d840d1b0e3154017862d17c21c5c17d87311fe6215c6858d1703fe3492045d1d708be120c1618ff70a264a6c0058041062a10940239285052a00940d6822f046a432406b85170a66022c04d8d9318b234cc68f81f91a1d011e94d8025008d026e18880330bca0104942827f23e5022e14f81ab19d23ecc7e2858f0136022c408409b81ee07645fa871706b617ac004808b90ae011e40282b50381002e8eb845f08f2120c1618ff7053e0764299808b04b2002c4138047023e06ac6748fb31f8a002407b8bf50b1e17ac1ad87168117475c22f847909060b0c14f87d301160c7c3498d8d1f7a33847b38f3d0cee053c475408b9fee14cc045811f035633a47e28f4501ee2d7a045c7d3008f0a7c7fb8533008e179433a860d0fde10340ad872117ea315465f80330de5002e8eb845f08f2120c1618ff7062a108c14f853300820964005804701161354149934501361fbc62a87212061022e01986f305da08748348c7e808f0a7c7fb8533035603dc2068fb719be)) (q (ReplayFast.packedGroup 6 0x6d4049816b02d205bc0b6820316961dcc323819d01e6132a04ac55f036646bc1ac80b703f2025465a86670cca0e5c14381c31225017e07680c504b9008606280ed0fea008412e86470375008625280ab008603b421581d501ce0cd43fa82e50146002c0e284a509460b9c010825b00be2ad46db8f0713ee2c5202fc33504062c5402f8f068043037c2c08587004208ec15d42e781da1fd41ca825d01be08ea172c00b08560cd4076837d073219a42298fa50c7a09720dbc067036d0a0e007812c84d3224c70a8984813702040268ffd09ca026c0dc422b926a044451941c3936a277c4ec888313a9035622f803f025a04bc8b6800f01f642e406a81c3115e04e41158951009908ae19a895d0fed070e22f812d001e42e401f8269157e45b4009885109462aa48f58633114e1fdc41940d588be04b401f8abf0386159417380d483570b9485c800f03f61fec0d5864b04561ccc02641ab85ca42e400781fb09c6045c3fd80131a0606ac7f681bb0d260bec1418d4285cb19c408b86030356138417491eb0aca0b9497b823117d610f416083b90c6e190c8e582ed916204aa174c45f0ce2045c30181ab1762004c8b282e903f6013471d873285d310d4173c00f2172180c08b82e7035601348eb83bb09c235ca173c00f2172074c22f803f22da1df4043819b1dee1384243880308422a52172c4d70c0644e422742c1940e0b045354143822e050a16eca2d1bf6262216dc919117a0b3e19c89268597212c089811712450b0e69b8d33081e34aa15fc03f0d7500be0178cfa853f42e427381fa853b32dc2078cb28537116c883828d000246da146c55f0b16194c144829b0d26116c1468295219e3fb487f8439094a010a14dc29b0b0e0cda14dc29b01ce145c14980ef10de028c05490b709710a6e349829500364694146429387161a4a146c5170d8a161c883909921a20064173866307161a32144c28921ca16241ec42898002003c05a855f0c8e1bac2c4800f0bba1b1c00091b71372441c3ab865305124c8c3494289856242dc17b42798fce41ca0dbc1cf1bce06dc41c42778136279212cc79d1921090e1b9866306f908f619a81a705b2208c1848cfd07ce33ea11bc65f0cba2b343524217a0b2013a106c8b7041a01ac034888e841b225c03388ca821b04346528ca8821b0f9c1f58f0880ab16240084051a402085a027c10d0d01004610680ed007228e43cc92390162074c92486df00a20154027807702da0a5c5cd8010821b0d1c08642318c0619641bb867e845f18942ff4017801a005c107849084570f1435641918a4e0642113c5cf03a1088e0008f4d1f2a1d4a08dc223023508960d983ee83df000447e8937022228d20eecfe901b9071e0078912836f06a484840f3935e077418381ee81cb071c0db40cd819a003c07284e1132503964c4899309b612944c740cd819a263c48384e3094a2622066c4dd120d031e9688243046e31da061d1730e4d021e00d808701ce021c06180f2810f00fc06181950efa021c052c4250869021e0ca803f0186031c3be914f0c96194c066800b014a021c0cd818f044e10d43b484210e1a19a4112804d1b2247e2063c03f018603340ca84350efa034c04387fb0449030e252801b087612140cd8261031e02ac0c980a101ca08ac0a08382810f1284325819b04c2063c0ca803f22da08bc04380c3014203940e08029018e39941c1422f938600fc8a784a1015615fc0ca818f0336098481281c1014a00fc8b6865310a208bc9a98dec845f0d0412b82eb054a3e4a112c653087602942bf84a50c9627fc005819b045e2ad4018839b192a0892117c03f0876004c2bf84a522da192c4ff800b03360a5c12b839b07c635044d28afb1411087e335919c841b03b421d41f587d240d20edc2310bd906be0ed85a0810f06bc0fa40758c2e01d203bc077010d082e01b8322840f007c16d42018426329a0ffc99b12f507e621986b683ef0cd479041f5837a25820f8c4950d6507be178830919e907760d5800905de26ba0ecc4db21c102b605690e9032a1df20e4c393001e0e420dbc5a3043d06b618282ff0749061e18483071a0d06066e38c6507d6373a0bfc325054a07020bec1bd207505de32987f082e704dc06c411d8c56161c32740d181a21b7207cca31146e12b448c409b8d82026489081cd013203e4949833913a2226c04d85a30af63f942d683b7136903e60e68099013636d43dd889b0fb2168c2bd92f31fca1a7c2d68949136a0b2c1db860101da0e0c758409b93c6000444d40998132026c25280e3017203e427091db255103e604c809b094a038c05c80f923b6074207cc5cb0b464aa430183bb1f8e47a47c440998136129404086710002026488680ed0c06045c21583bb09c211dc3c787950ef21f644f189b518221afc2d985a3078e174c7e391e90e01026e27280f90136020400089e30ce202644da85b303ea07346da87b70eea04742d184d10f41047607681158b46339a07cc6c101c602e404080d722f227441a0862b2302251a068c0d1002a038c7fe8341011604dc27283350102278c36191311139034600a809b8102226a00ac09901c602e49b3820721fe21d4076809b0052216400a409b8132038c05c9367040e21d408e80ed01a102667fe8099094a026407180b926ce081c87f8875013603e4487802881f3) (ReplayFast.packedGroup 6 0x1d48528932800f03241f9840b02b60fb4003915c82130084678845f00f219c400580011452238c430885d1232288c51a84dd073a1b0c83d87b90f6a1ef43b787a500ea28c44ab8da90cb60fe47058109023a15bc2d781fd0f42102c2ab83ec821301e448c84dd004233c40008a3520f61ed43d28a2911c601d44ab83f3001603b408381090052102c4b6806b19a104761d985e50a21042603c891909ba3f1a042c6c30109041e7a48f2f08163cea082c141027901e603c800f0042026e11588fa80f301e4005869300e601d436286b10cbe14bc423848902560414084844880f300840078079025a0474076809b0052263c3298106823b00840058a8b001e068a063c00b25f9026e09681e700f30b2c27e40158042026c47d81550456000454c89e100f2169c00a8d368137026c00ac015014f003c84a409b8136234c00088fd0b4e238c03c800b004203b4053815519e222f426e80c70aea16aa053c8d3000223f42d380791a6d026e04d8155123226fc0008a35039a01e400580ed0b4e13747658c9d018e0fac514409b802a003c00a86c51142029c3158617025a406c0b480cb0b5a047404d81cd15a105a6348824309a904760e68001023a2a5c0aa83f7126e1484264912482ab003c00a411d802a003c000801500ea2a3404d81cd126e13647c040a781da0dfc08e809b039a005400080a7001e0ce41678a5d14ae36d426c87b720ba0b4a053c0a70029047600a861701ef1b1404ec00f1141026e00a800113c61b0c04d89d121c6071a04dc00113c6073403c80150c5636d43dc87b50f6e1e4c39b877920ba02744da85b30bb215b404d80db0682252464189d681b737a430b80a7801e010a04dc56d136a20ec19a800f067a37a448986010c2e1854308811113b6136423b875513aa198c04d884f13b23044150914b01b647ea04ec0ed013a4a4c7cb8007076d027600089e300f203b44eb809d0b5a001c2cf8f970ae2252204ec9d70002278c0e68db50f6a1d2c3dc872d0d8601e400a83b7212e252471e86610cc615c4124915713be275417c830b209101e600a80210002020405c88a913c63ff400784e5039a0de436184dd0a021edc82e884d13aa198c03c8081115200044f18ffd0042139400a800f06f213cc36180b909ba073428087b720ba21344ea86630136131c4ee87b90dfa2514250910c81370ce403cd09713a1005600a8a37002a22a40008817004228cc26d8ee6802b008403c8015013501e603c80a7013a000416f8eb080f3029c03c82cd0042000416f8a9b13262a7447f81cd0672297c95e8001153a16b42d983b7143501e6010800100f20cac35c8a9901ee16b42d983b7142d03de08e8001004201e454c86bf0d7218ac195809d16f221ec05383810b52175c3f287dd0e121f2c34e8a8b01ee24d427382d281ef02740c98393040e0ada03cc11d014e0e042d4800109b6073473980f7221214148dc80790d3e19643db85a50f962a5c5358683089a12848e5830905ae365208ec0a7070216a4010800111f623f408e869f10d5047647d84db0b522d9a053c02113ae234c13b89e0813b194c05389d70132002c04e804e813322a40dc80991ff90276010800b01da0274218841d01c6206a053c001004204744f980810016008407680d70c96194c0148eef0706029c03889730642016a08ec08101da000416f8ee70c96194c26d802900e2264a07bc00105be02041cc837d1d79037e3238028818f02042d3833a818b001c11d407980022a341bd8078816f008421840a79dd6327472081db1d950286003923c81273d0475685cf1e8501c606391be8043002c252802080bf05549b34021804201c400085b1012601c401080e3015624ac271805f01da09644c24093800201c401085b100be03b41dd809318da0332049cc6d096e264202fc65300bd01c602f865301da0004049809514f603b4049809500e2029c05088f0814f000407880ab13d24b92050c0ed01260254495807101da024c04a800101424b94252812d143a044c3d182748143129413f80ed0126025409680a114e501c60768093012a00840008991119201c42d3899d001e1294484812d132e02860898348812710ac0108c7507c603b44c280cd094a44b485a40719dd62614005857480bf0084076800100e215b424e80930142017c12089910b9e1c8c355405f8142024c038856d093a03b4311804d00be07aa050c021012601c42b6849d094610ac0768001066231d45b683e3009a264419b85cf20f9024e24e80ed08560084038856d25fa1b340498095218e18ac00582170b2a013a04ac00b1929024e25186cd178a0f6c8eb851d042d01c603880930c0a024c03890e5009d024e038802101da024c87281eb0002008406f80e30152028c44486cd01ce075404a8cb1043240ba04ac021066d024e0ad8ceb1e8e08fc0668fc280e31b34010842b01da000422980971f4a100c02f8595205e145469e84a50c520efc1318071009a0cdc311407185aa431c757405f8856114c69d402181da0084062805f01be01c487f87f501ed01c606280ed04a6017c06f80ed018a1fd4010842b0abe024c006803f014e086c3668587023a40bc43686670cca19241128397064e0a1c03889cf264226f2049c05f0b0e017c2af802101be03b406287f501ce075421586cd012a028425282910946))) (q (q (ReplayFast.packedGroup 6 0x47600391ea821b004c4274109800e48e2083c007137102ce00380b28163001c05840b5800e02d2082c00703ad03e600388a281eb001c44940ef802614c2076c007113d03ae00388aa81cf001c45640df800e22ca06dc00711210366003888c81af001c21a40c9800e22d2050c3530c620be405040c5800e129400d843a8027001c00940bf8c560bd205bca131431020e1a0892722f222f203ec039000e020c03e80530c8e421a051ccc101463312055c01b14f502a617c84d48147103c0058cba800300040098365205102860868f031e020fa4651409b926a28cc54180bf01c1024e0e588f080f7162427a4079800e10ea02fd193009d0136005804d1ea50156135886e809b3dcc2078f6c809301549bd402d800e006c0248a530592013402f81f300f2298403d8335145223c4168802d063629f492c87430e9a0d3412f91a480f701e4530804914a622ac478813700f624ac5148b15004101ee0078a7d00f629e42528a730092017c03c8a6109c2074c3668a5314522c5413882d11de501ee03c8a61001e29f432c88ab11e2072c53d91e103b101e6026889d22f610d202fd1a700990126164804d223a18ac1a0918116f249247cc404184d64db41b6402d801e00b444e804d25720cd449588f111562984010813714a500b63a7804c804304441ba80d8802b173426a4007804218ec01086b50d5e03b400382450469001e01086b50d5e00543e88006802b02ac00a400780421ad4003801501da18ac1c18337138202a44b68df1072a444400a80a91be214bc098822303cd00a6483811112d9008600380150042039c07780ab057e00a41ca829500921454292804100be03ac03c807b005a0cdc0f382231d5900b603d8049000e00540558029072a03b412e802d0126028410f40938c9a1652016c07b000e00540558029072a0a54024805f005a19042ca407b80f601e60038015015600a41ca80490a52028c0548cb1100a0d5403c84b8809300540148295000e02ac1ca80e701de002c076800100be413c024807b12b601e40f08333009e222406f928680f703b41bf4079800e0054055802100520e5414a805f01d60dc407380ef014602a413f80ed000232c44ad880502e240640ae81751bca083c104865304b228fc704405f802a05e4342828f100a04144d940498016413c01681eb002a00a414a800701560e5407380ef057e028c054800b009e04ac701830510be012411183372476392425c404981da031411a402d800e0054055802101d6039c07782bf002a09fc00580ed0002035c323853504ba27044c88093079212dc0958e03005a053c1f58b108053017c01480490c8e192c00a80ab000e039c07782bf00160084076807901d6413c0f5812b0602238c0f7814f0791012600580491d6a3af42078eb8809300a4325801501ce02ac07782bf09aa00a402f800b01da01243349059083a01ec323852a80f71aac036881500990126005822c8053017c00a80e7015603bc15f800b0052012411684d5001603b403d814f1bb233142078cc080f71f4c47140498052005407380ab01de0afc003800b0042000421692f700f2413c024812a80f300540558007105203b40bc91c1268e20148ad82530466093a024c42d19e203ac827850103d61ed402487a520362a0407c402984c2005407380ab01de0afc05180a9000e002c0768029070632c44028079105205e4827804f0256088c1d181e880f300540548261014603b41c18cb1100a039c05580ef057e001c005802109aa406c03c80eb091205e43d3866880f3005407380ab01de0afc26a80a904c2028c0768383196220140ae802119e2001c00081ef01364bdc28087b720ba319c32b893880bf149428a801501ce028c02f8add00f20a5c2cb827322861f4203cc5250a2a039c02f8add00f2005407380ab01de0afc003800b052e1674139882909aa088c412407981ea017e2928261002a039c05580ef057e001c00580ed00be0a5c667859704de167441484d5104a088c03d823480bf149428e8015014602a407780e701da0a5c66788590b2e09bc0c2886f04ba12e410a4007800e192c00a84b3000e185c02180070c22185402f815f0d6a01e400a8001066e02147f181031e66041414b92370331021619b86b50982158c0fb405f800e18dc00a80070c221854362807901961adc14b865f0cc62da49b3805f0af20cdc06d4079800e191c94c4007800e0cd4042862b1fc601e40509097046e00842188a05094201d400a81051c0a0a6c0cc4085800e0cd4076808480f3001c19a8015004203b400084a700f2021619b87f5037501e603090b71fc6489c0dd828c800f002c0768007001e04b402183830c561b14039866120360bb2003c015209a0054149807900020424003892b14c229ec26f85ab09ba0212003c10900f2002c076811d000e05047a48cef1f220fac3298fc8800f04240108cf1016e01e400580ed023a05040aa813d09fe07bc08887b90f6a1dbc3d280c907e6001c08385710052241a0aac02119e2000447e88bd11de41ec1ba81610f8905060108cf10002050447e88bd11de01d4361907b06ea058447c87b50f82196c1a74141804233c427f87b50e9604f4187811105fa24a48248075126504f60108cf109fe1edc82e8fff027204f442684a1126104f62508a64823b01d45eb40c99252) (ReplayFast.packedGroup 6 0x66020923d0d4a3f84014803f0032018485e82b10d4e1b340b8859880c300a400c80e3054a02b200cc0e300821a9491e8029007e01b400c801b03263fbc117822900c20e52037c75f00dd01b61b6826b10e640cc0ba80ff06dd00a602086a501c601b41b6801b033a0cdc4e0802903cd01b600d819301e6006617082e300321f52020c0e300fe28ac020806d0d6a156c04a8549065a05e419b804280db006c0ce8041032601fc07182af056609ac0de870f033201b44c0890701ea1e5c0104095808201fc1a8801b012a236c096409580364dec0c9807f0466023611181a68083006c071807f0082064c0ce808d067a3cdc0cc81f70fd60252046c01b033a003c0f5807f011a074c3f5806d13221afc4bc898f04464902046c01b01c601fc020808d03121c3c04ac1bd17d221ba046c01b001e07ac071807f0082064c1a8808d055e0ab42d6855b019e0f7c03689911302025435f865912f20b8417186a3027e262a04ad37b003602540c9408da6f61934071807f0082006c0c9808d00da02564c0897905a2088c650408d920a0aa43cd407f80fe0234048c29501c5023600d80e30326079494182970d5208a43e98ef713ea189401f801720a101fe00d810080ef18c4016406f932201342e780cd1edd01b69bd8232803f00fc742801f03c5017e02f806d1bd60c046fc406d86160c1478e405f9ae6340c0d681e6806b0a944be402f806a082c0174059a036298c26a400585e634fa001c01b000a000c07182950201000e32880050006003c0438371066a016414a83890682024410f81c7028204ac0ae8659035604dc1688155094a075408e84db0a0a420482b80b680b30014001808702d602e40d991bb246a194c7cb85b50c9622a466d82271011001600d800300f2008c00286530016003c043864b0d9a129431f8e3706be035c04a8415062e26ec765402380ee2b02002c00b009d000e00583fd00b2017c10e81c5016a09fc001802300da01fc1a480051d9637447758c9d1da608848918a1f0226246a002c05f0682000c1fe80b500be008c00d807f00de001412b8059043a071413f816d027a086c42985130a3a147c2b380cb0c3a28ec22f839505720a3c891840b209e372a03fc05f00460ff4001825700b20714083813d01620014085406f838a0164415805f043a008c35080a10006006c03c83fd04ae04f40028a3b043615cc36485671162013a036c05f07fa000c0b6903d05d5008e05a8059000620f41fe805f04ae0714109821d04fe05b404a81811f262ad443881ed06260c8424587170e7a1e0c32588430bf208043d4807f1d3d000e0e280b500b2084c1fe805f043a09fc09e86471c16000c01181ed0e3a1f240368ed51cc238dc161891d062219d41d9406d8aba013a011cdd11b8e23dc2ae83288007016402f858900f202d43238e0b049a071410983fd043a09fc0b68107027a000c6e88daf19e6374c6cf8591004647b424f806c8007191c0f687170f0602346958ecd000647b48fb848b00dd023671b9122800707b438f86e10e2e3fcc3698ecb1cc634ac7608e3919261ecc2c883ab0096154481c88c5173e04ec0b2814d000502260cb921e800b0a640b680b500be01640e2821d04fe05ec002840f1b9900160b680b504fe071402f821d00b205ec2078e69107a084c0f687170e62103c2c8826704ca00140468089073a34cc64c8149200d05ee41e82131706371c7318c931a563b240f685910e2e1cc41338005011a022446b81498fae05340a48182821727e483640b1843a02d413f81071d96374489183fd0d2e30a412b40a18682017a02cc3fd0ca602d402c838b0036002c02f81c502da04f412b802d00f2035c36490cf028241b46fa8687128640da02cc0590072002c02f81c502da02c4083817b0c8e095c00d8c29156a042c050802c82f7194c016825700362ad40bd810b81220502058c16d0946006c19a8bd5025607bc0e38141091e0472048d0cf01ad016600581c500b202c404b84a102150166058809102da0dc402c82ad00360cd40d740598162017c125824d040601620d7c131043207bc09587ff028101be76290530ecd008e6e38dd10a7a372447b806f03621d646e08ff3035e008c2f186208203035c8678168818b433c46d405f80160714325805f0342194400d8107072a3fb40eb80730a3a1984423904f0f2223642d8804e80bf031405a838b0c960714005937b02da041c329801b00be128c735845711b216c40fd849880bf1f6c12c89891322023c71b81011709001e003805e8447001c13440d5800e035210fc007058106ae00381aa8433001c14f40d1800e03420c8c0070321029600380a4842f001c1454215800e0cba106c007185502be00380ae837f001c0df41e5800e0792009c0130501082600990788407001c15a4031800e00c20ddc013037507f6009860883f7001c10641f9800e164a0bac01302e907be00381fa83d7001c86241e9800e45420f0c0132031076e00991c483af004c8ec41d5800e15920e6c0071e51049e0098126838f001c85c41c3800e34320dac00710c506ce00386dc833b001c40f4193800e4b820c2c00719b905e60098fd482e3004c7d8416d800e4c8a0b5c0070e4905a600387fa82bb001c453415b800e4a020aac0070f85050600391f8827b001c8db4131800e22ba095c00708fd)) (q (ReplayFast.packedGroup 6 0x87469b8eeb1ba200cc03d87610e4202243f0830b00ea3af203dc1091dd634dc0058ecb04a2013c61d8da11da501de0088eea80eb09fc057406f807e025c0da80b324061172035c2d9030e38c202bc0f500d60362018c097006206d402b84210159011e18881e6807b0a740058cae800303e45148001003212945168a371452006c51a85a3077613848968f8880030004001806c800300040078059007a01548608047034623d202ac6c500b2272a023c0590376004a01ec4a500b201e41448fe68003000400780590d8a011c25184a5040601544988133027224b4497812d2036008405d80bd122e171c0f8803c80ab011c252800100ce003c0ad806f0352406c02a406f80de011c25284a30002003c517901b02720082037c047001e1294251800100ce0164088812d00de0cd419c8075004204d409c8a59033e1c3a03ac00f02b601ce0d4805580aa054a037c00100ce055c02ac1dd0dfd011e023807a80030164000806f0102019c03989bf002606cc05c8055011604dc0e88081001e056c03686c502220ce40e481510cc61be40e687410c52187c4ee80d30efe2762039c06f008e019c007815b00da0dc41c580730282087c08e811102c2128c098813921e6054a039c04700ce035c036838b0026003c02c86c501a6171c1a88c57219e1e6c102826f06c6161c2a781e900e615cc2518e0480e7041451982bf0c3501be0078081122601cc036838b06e20164338857306d224a4499807f124e0b6c8b0919b231d011e03784fb008d01be27d807309f601bc0098067001e056c03a81570dfa1ee4041407580b20cd40dd404780f601d40338073001e33c4037805900ee0a240428335091a0cd4023408582b2020e26e84fe80f701d40338073001e01bc03d8083131e0cac15580e101361bfc05e872f142e0d440f982470ada15c43f88a98810701d403d800f020a01bc039811100ce020c19a80e1017602f450b81771e6a0afc1258c48810701640dd407b80de01cc088806d06e202044f0838b14d201ec03fc05900260d040dd407b94b61ae40b9407591f601cc036807b00fe0e2c036837111ea23bc03a88f9099244a203fc00f00b21b14450407b80e6003c678806f00da0dc426c8119031901de0368371034a04440db86c3151a128403a8a93152e04e4882852080e7003c037805900e624ac06d807700f624dc8e486c300fe241c04181ba80ff1eec7f4806901b901ee02c800080ef004c03d807880e7003c49a406f80de1b1402c827f013901be4df8a3300da0dc402c867106d201cc3308a310992058c893406d8d260166323807d0c9609744bd806d0c22185430b800f0d8a016434887d10206057c047808503cd016603e864b04ba25ec03680590c2e003c3438663028a046c26a406d8c2e0a0a02cc0590fa2185c3088615021a057c13d815500da039c53f88f514e604cc4e3406d8c2e184430a827b151a2a2c361815f02aa003c073901b11ea06dc5394059801e185c3318687025a016202ac341024101060438fca8053021c0e24021839619ea00ec75f15b1005e02683eb0145004e00d816901c6007400d819300264dec3258653033a0d0c01080c5002e09b41f181ff041e049a010c19d0326003c0f585b1010e050a00bc01b003a003c0f589910d7e004c9bd864b0ca6005c19a84a5094200b45b6898f13160d4c66a8311098d0076009863f003600744838193004200fc934812d02524d741a181e1094a031407e810502fd008600d819d00264dec3258653002e0444014802120d237d4016402980264dec329801700ed008600d801326f6194c00b835103f2236c2d8811300ed007600983430036064c0098653002e0f8c9bd81a10ca2192c07181ff042204b406281db04d600a200bc0130036005c2b48193003a0084329864b013e07fa010c01d0032004c00b801b032615a400784a503d616c430186530c961c4a00ec0190026005c00d8193033a18ac071802103d6010425281d30b62192c0a1803f003a02fc0ef845d02fa1062020c0130006085a010c01b0032004c0c9819d066a038c00792b9120e260407a8021003f04e4251898a8033006c03c40178686004e00f80190026184c30c815f0fa1004e0208019003606740c985b1022e004c0f3803f22da04b40ef812f001e03ec5d8895d1fc2384a009c01b0b62064c0ce8041003e006419e83370c56005c00981eb00aa263c36684a30ac1015607a80e304623ed44c0836d120d010600f801901c601543e882a7008211748004041803e006431b864320961f442e0801b032606740bc85b1022e0104036801f003218dc321904b0fa217040bc912c80ab006c00c801f01c628ac1a886370c86236c82580550a9a0cb40ce85b103260cdc08b848703cd01560718019003606740c9806f1e3e06640fb87eb037a17cc02a82ac80df01049bd807e803f4dec00c804101c61ac42f7801f14560acc0de806f0ad603bc0cc854d00ff188c016406f8036007c0fc406da6f601da00fc01f00c3006c06b401f81c6433c135801f0082006c9bd809100de27044b1402983860e54037401f80821ac435780190036003c33686150c2e3d44800819d0326406c2e28f1f03cd0066020923d01c6006415782b304d606f4387801b0326038c14a89f4803300640718041247a18ac00b801f0036064c9bd89c10119) (q (ReplayFast.packedGroup 6 0x448c37b400d801e006c010802d08be003400a80ff0081005601182570c8e0a1401f400d88be000487a8321080a00dc00a80ff22da0034085403780da3bfa016c00700020084016802f8c8e047c025402d804600bc033821d0002006c01082570a6a47740f688df0e32448c36a802d061634ac02e8d6d1aee07d46ba40178046047c00b844a805b019c01180a3009a27ec7aa81f51e95006e0108067000e006c32380448037008c000801b007a079c1858f19009a0fac656887908de017a010c0070042192c0108647004609740074021800600da008c02d015600640088043004100de01b800105b201ac0f3840f058900de00082d9008e4e0a011c00700fa008a019c033008600da011c0230002047c005804b8dee4e0420790dc80930c444db401b85fe0202002c005061625d2002c00509a9004e00980430036012450d84a51422001c94a4049941a012450880130086286c027806f0095013e0248a110776004c0218a1b09c2006c3fe87770825012e0248a110026010c50d84e1009e006c08786bf262e1a0c50a837126a222ea024c4a50027012450d8a1701da012c00980570712245c0008fb511c1012650b80ed009e1b0c025801306e212cc1c589171042281a009ca1700b22384000804b0ce2015c0248013144a245c030862b06822de4103820880c3000407686c1140645e4506405980da286a02bca1b01da013c0e78a070cb249fc0ec404b80ce26d2024c21d001d0116003807e807f0004645903f0029004e04189650086259c03a801300f5007e0f38007803e001c0538036803f00fc0228029000206fc323801f0b0a094c1068ef71be203fc34a401f8002001c025801f00520114024825321d20712025d0cf00c1011600980078016001a010c5a314f9007e015807900b5003e00c801f001e008403280ea8043003c0348056803f1294007801f008a15c40218a7d0b4603ac35f8013012609e4538806713ae29cc2708021125603743f980e50dce2834530877504d610441f984a302cd0086021800f003e01142b88a7d14e613842d180eb0d7e004c049827914e2008436681d326f6012c3f287fd1116175c506869f0b5a034c33e846709461acc670404b8ce603aa022c01f0026010c02280eb14fa168c37685d4808b00841dd801300861294038801080434dec00f800f004201142b883f10ee21dbc37787df0096007c02180c9030a0372025c5a300264bca022c04314fa13840744021803e010c0078ccb21ca339c67285a30ae229f200fc043001e012c02280ab00d2129403b83bb09c24dec0058cca801f01d400789930b460334111937b19cd003e00f898101ea01d4021806d131e0dc400786c31042241a00fc01f132601b43628059071a0e2c450401f80ea1afc04280671292021c4c78021003e241a010c4a5094613da00fc0750d7e021c4c780f5130a088c463801300020444039801f004101ce07a88c70396004c039408780ce252407a8985010a231c00981b7129e02f4000895f0222473c4834085810a020c4c74085931a02144c4804313261334021899300ea088c9bd8114810b004c03a84a5131e021448380c100f6264a042c0f500ea004c1118bb4810713ec00c4081860a1352035c06b1bde011c7a440159a02047c00a407f8fa60002037c603000101560248252808701b4001804321ca0152021c081008601bc3648059094606ec03f82dc808701bc078804281030494037c05900161a4c29780f1020e01ba03fc68b1f1e2362037c6c90ae63fb424485f519d9019e13f80b5010200442d48019001e29f4037800f11fe003c03380c880df01bc03f8085094632640058c93010611bc230839e810b12940078a8e8107327c649846d193101fe252806f001e45bc56a91df00fe01f471b407f949201f4018406f801e018c03781b900c2433c1a8807f040a2a3c14a81fc80ff003c47f80c900c601bc62b80d306a2171c102807f02de074c0e0845f0d9a07c4251802d225a1e2c0a383bb00ce2b5415e407f80c601bc0dc84a30e1901ee2d180108037006c05b40798036035203bc01b151901d600d899080e3006c13e406f803607aa031c01b038d016e00d812a809f006c50c404b8036037a022c01b153900ee07b8037813200b2019c01b01a100c67498003095d00ae00d8154800f00fc003804f012e06d40188f8d033606540c7845d042a3504061842108fa17f424b400985e60022008c011005632746e8937b043a00cc22f8483090a11f47658eef1dc200dc01d8be100460e6a01dcdd1002200cc2428eef0056327418681911d7900ce0198eef00563274008864726f6192c0df4033803600ac64e80771ba200ac64e8011156e3b4c9bd821d007645b402d838f1d960f9458e846d1dcd00ae015806300e20044014825d019a3b9a015c02b002237440198ecb0c8e3bbc0148eb11dce08e423682c680672d54008402b80563b2c39f80108057018c1dc8e6100220ee4037804e802300ac00886531dd5004669b8dd100220c2c75e8003005500460058ecb1ba2004464e825121d900ae005801b00563ac40088c9d1a6e3b2c73085751dd637440918ee10bbe124c03c80a50846142425285070d6500ae69b8011193a3ac46e88305047225bc0088c9d047234dc0a786471dde4744015846b008a012c77091f71da5004600d801126f6) (ReplayFast.packedGroup 4 0xf001a000c323803b0001000e00680010066007a000c003000e000432580308007000400180070029000e0068001000e095403380c71d26097400580030012275c31b864300a62b54002802308ea0092006c00f0022002c00c865300020d04325854f0ca2001c00682571bea005c7c988d50bee006c009400d800e006400083410c9600c4329854f04962b545b9880b207e0b8414980390912003401040198002007c00c80551472009c87280070c8e0072013c4a300a1007e0a5825c803b08f400e40158c8e3a4a004cebb0011003600a800d0286007a001c0032269004e01a80128047000c473402186ce004a00fc29900c50076001927680370a648ee401780060d4a00ac2990055003614c805a8013000c67940059b8a000e0078023000609743238001001a0a8c024801e80070004006800500060024323800719150026026864b0011001610e8003001600a40338001001a062c00280150036009c1f580170e32173c36a850a80370bcc0544017801a3bf41858d46802b003401180a306160bcc6254009801a0c34004400d8016006c325800d0042001c0178000801b0084000800d000e008c08f84af003a01349c085cf00e90036033800d0042008c10e8f97000e000400b8001007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31937 : (runProg 6 (evenMask 217) (s31937,get4 s31937 0) p31937).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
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
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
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
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h70 h76 h82 h88 h90 h96 h100 h102 h104 h108 h110 h118 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31937 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3880,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z941,(R Z5430 u90 90),Z941,Z941⟩,⟨(R Z1919 u102 102),(R Z6587 u110 110),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2965,(R Z7248 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4544 u32 32) u96 96),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1077,(R (R Z5726 u32 32) u96 96),Z1077,Z1077⟩,⟨(R u108 Z2176 108),Z6769,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3201,(R Z7451 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5014 u76 76) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1300,Z6134,Z1300,Z1300⟩,⟨(R Z2477 u44 44),(R Z7047 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3439,Z7588,Z3439,Z3439⟩⟩,⟨⟨Z690,(R (R Z5247 u32 32) u96 96),Z690,Z690⟩,⟨Z1518,(R Z6358 u88 88),Z1518,Z1518⟩,⟨(R u124 Z2682 124),Z7144,(R u124 Z2682 124),(R u124 Z2682 124)⟩,⟨Z3686,Z7745,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4128,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z972,(R Z5514 u90 90),Z972,Z972⟩,⟨(R u104 Z2007 104),Z6662,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3036 63),(R (R Z7279 u82 82) u110 110),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u70 Z275 70),(R Z4803 u100 100),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1153,(R Z5768 u100 100),Z1153,Z1153⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6806,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u63 Z3241 63),(R (R Z7499 u88 88) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z484,(R Z5110 u90 90),Z484,Z484⟩,⟨Z1369,(R Z6182 u82 82),Z1369,Z1369⟩,⟨(R u113 Z2532 113),(R Z7080 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3496,(R Z7641 u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z727 15),Z5285,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6426,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u38 Z2761 38),(R Z7176 u82 82),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3721,(R Z7793 u110 110),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4276 u100 100),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z988,(R Z5566 u90 90),Z988,Z988⟩,⟨Z2104,Z6707,Z2104,Z2104⟩,⟨(R u124 Z3108 124),(R (R Z7318 u88 88) u118 118),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4917 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1192,Z5970,Z1192,Z1192⟩,⟨Z2347,(R Z6835 u110 110),Z2347,Z2347⟩,⟨(R u63 Z3267 63),(R Z7522 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z555 79),Z5186,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u124 Z1429 124),(R Z6223 u82 82),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u49 Z2548 49),Z7098,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3572,(R Z7682 u110 110),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5330 u90 90) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6487 u118 118),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u127 Z2847 127),(R (R Z7202 u82 82) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3764,(R Z7842 u118 118),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z139,(R (R (R Z4379 u32 32) u90 90) u96 96),Z139,Z139⟩,⟨Z1025,(R (R (R Z5653 u32 32) u96 96) u100 100),Z1025,Z1025⟩,⟨Z2141,(R Z6748 u82 82),Z2141,Z2141⟩,⟨(R u127 Z3153 127),(R Z7400 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z378 u40 40),(R (R (R Z4955 u32 32) u76 76) u96 96),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R Z1282 u90 90),(R Z6022 u118 118),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u38 Z2365 38),(R Z6870 u110 110),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3357,(R (R Z7555 u88 88) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z621 15),(R Z5212 u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1491,(R Z6287 u118 118),Z1491,Z1491⟩,⟨(R u113 Z2632 113),Z7120,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3641,(R Z7708 u110 110),Z3641,Z3641⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5369 u32 32) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1815 u100 100),Z6546,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z7225 u82 82) u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3974 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z951,Z5451,Z951,Z951⟩,⟨(R u38 Z1929 38),Z6599,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2988 u60 60),(R Z7254 u82 82),(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4572 u100 100),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1083,(R (R Z5733 u32 32) u96 96),Z1083,Z1083⟩,⟨(R Z2187 u110 110),Z6785,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3216,Z7462,Z3216,Z3216⟩⟩,⟨⟨(R u65 Z450 65),(R Z5063 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1304,Z6146,Z1304,Z1304⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z7052 u82 82),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3456,Z7602,Z3456,Z3456⟩⟩,⟨⟨(R Z695 u6 6),(R (R Z5261 u32 32) u96 96),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1534,(R Z6370 u88 88),Z1534,Z1534⟩,⟨(R u124 Z2691 124),(R Z7150 u118 118),(R u124 Z2691 124),(R u124 Z2691 124)⟩,⟨Z3703,(R (R Z7764 u110 110) u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4172,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z976,(R (R (R (R Z5532 u32 32) u90 90) u96 96) u100 100),Z976,Z976⟩,⟨(R u104 Z2064 104),Z6670,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R (R Z7288 u82 82) u110 110) u118 118),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u70 Z285 70),(R (R Z4838 u32 32) u96 96),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1171,(R Z5787 u100 100),Z1171,Z1171⟩,⟨Z2295,Z6815,Z2295,Z2295⟩,⟨(R u127 Z3250 127),(R Z7503 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5127 u32 32) u96 96),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1383,(R Z6194 u82 82),Z1383,Z1383⟩,⟨(R u113 Z2536 113),(R Z7084 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3505,(R Z7648 u110 110),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z735 15),Z5303,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6439,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u38 Z2773 38),(R Z7185 u82 82),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3739,(R Z7804 u110 110),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4288,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z996,(R Z5571 u90 90),Z996,Z996⟩,⟨Z2109,(R Z6734 u88 88),Z2109,Z2109⟩,⟨(R u124 Z3112 124),(R Z7341 u118 118),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4927 u76 76) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1201,Z5983,Z1201,Z1201⟩,⟨Z2352,Z6842,Z2352,Z2352⟩,⟨(R u127 Z3293 127),(R Z7528 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z567,(R (R Z5197 u32 32) u96 96),Z567,Z567⟩,⟨Z1464,(R Z6231 u82 82),Z1464,Z1464⟩,⟨(R u113 Z2569 113),Z7106,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3585,(R Z7687 u118 118),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z762 15),(R Z5335 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1770,Z6502,Z1770,Z1770⟩,⟨Z2855,(R (R Z7206 u82 82) u88 88),Z2855,Z2855⟩,⟨Z3773,(R Z7852 u118 118),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4428 u32 32) u96 96),Z160,Z160⟩,⟨Z1048,(R (R Z5659 u32 32) u96 96),Z1048,Z1048⟩,⟨Z2145,(R Z6752 u82 82),Z2145,Z2145⟩,⟨(R u127 Z3164 127),(R (R Z7407 u88 88) u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4976 u76 76) u90 90),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1287,(R Z6102 u82 82),Z1287,Z1287⟩,⟨Z2371,(R Z6880 u110 110),Z2371,Z2371⟩,⟨Z3394,(R (R Z7563 u88 88) u110 110),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z645 79),(R Z5222 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1495,Z6302,Z1495,Z1495⟩,⟨(R u113 Z2636 113),(R Z7126 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3649,(R Z7721 u118 118),Z3649,Z3649⟩⟩,⟨⟨Z885,(R Z5379 u100 100),Z885,Z885⟩,⟨Z1828,(R Z6556 u110 110),Z1828,Z1828⟩,⟨(R u49 Z2926 49),(R Z7229 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4020,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z961,(R (R Z5457 u32 32) u96 96),Z961,Z961⟩,⟨(R (R u38 (R Z1948 u6 6) 38) u40 40),(R Z6616 u110 110),(R (R u38 (R Z1948 u6 6) 38) u40 40),(R (R u38 (R Z1948 u6 6) 38) u40 40)⟩,⟨(R u124 Z2992 124),(R Z7262 u82 82),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4757 u32 32) u96 96),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1091,(R (R Z5739 u32 32) u96 96),Z1091,Z1091⟩,⟨(R Z2214 u44 44),(R Z6795 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z3227 u110 110) u118 118),(R Z7475 u110 110),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨Z471,Z5070,Z471,Z471⟩,⟨Z1308,Z6158,Z1308,Z1308⟩,⟨(R u49 Z2524 49),(R Z7066 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3463,(R Z7627 u110 110),Z3463,Z3463⟩⟩,⟨⟨Z703,(R (R Z5265 u32 32) u96 96),Z703,Z703⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z6394 u88 88) u118 118),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2707 49),Z7162,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3708,(R Z7768 u118 118),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4214 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z980,(R (R (R Z5537 u32 32) u90 90) u96 96),Z980,Z980⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R (R Z6695 u110 110) u118 118),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u127 Z3062 127),(R (R Z7292 u82 82) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),(R (R Z4855 u32 32) u96 96),(R (R u70 Z295 70) u102 102),(R (R u70 Z295 70) u102 102)⟩,⟨(R Z1179 u88 88),Z5870,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2338,Z6820,Z2338,Z2338⟩,⟨(R u127 Z3254 127),(R (R Z7510 u88 88) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z5142 u32 32) u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1392,(R Z6202 u82 82),Z1392,Z1392⟩,⟨(R u113 Z2540 113),(R Z7089 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3517,(R Z7656 u110 110),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z744 79),Z5311,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6454,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2814 63),(R Z7190 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3749,(R (R Z7813 u110 110) u118 118),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4310,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1016,(R Z5585 u90 90),Z1016,Z1016⟩,⟨Z2121,Z6738,Z2121,Z2121⟩,⟨(R u124 (R u108 Z3116 108) 124),(R Z7358 u110 110),(R u124 (R u108 Z3116 108) 124),(R u124 (R u108 Z3116 108) 124)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4938 u76 76) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1236,Z5994,Z1236,Z1236⟩,⟨(R u38 Z2357 38),Z6847,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3317,(R Z7536 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z586,Z5202,Z586,Z586⟩,⟨Z1471,Z6254,Z1471,Z1471⟩,⟨Z2594,Z7110,Z2594,Z2594⟩,⟨Z3602,(R Z7693 u110 110),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5341 u32 32) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1788,(R Z6526 u118 118),Z1788,Z1788⟩,⟨Z2874,(R (R (R Z7213 u82 82) u88 88) u118 118),Z2874,Z2874⟩,Z3799⟩⟩,⟨⟨⟨Z165,(R (R (R Z4516 u32 32) u96 96) u100 100),Z165,Z165⟩,⟨Z1057,(R (R (R Z5709 u32 32) u96 96) u100 100),Z1057,Z1057⟩,⟨Z2155,(R Z6756 u82 82),Z2155,Z2155⟩,⟨Z3177,Z7415,Z3177,Z3177⟩⟩,⟨⟨(R u104 Z397 104),(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1292,(R Z6114 u88 88),Z1292,Z1292⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7038 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3412,Z7567,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z656 79),(R Z5228 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1500,Z6318,Z1500,Z1500⟩,⟨Z2666,Z7131,Z2666,Z2666⟩,⟨Z3660,(R Z7729 u110 110),Z3660,Z3660⟩⟩,⟨⟨Z889,Z5402,Z889,Z889⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z6563 u118 118),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2946 113),(R Z7237 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4066 u76 76) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z967,(R (R Z5461 u32 32) u96 96),Z967,Z967⟩,⟨(R Z2001 u40 40),(R Z6624 u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u124 Z3005 124),(R (R Z7268 u82 82) u110 110),(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨(R u65 Z232 65),Z4781,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1129,(R (R Z5747 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u108 Z2223 108),(R (R Z6802 u88 88) u110 110),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3233 63),(R Z7489 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z478,(R (R (R Z5104 u32 32) u90 90) u96 96),Z478,Z478⟩,⟨Z1356,Z6166,Z1356,Z1356⟩,⟨(R u113 Z2528 113),Z7070,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3489,Z7633,Z3489,Z3489⟩⟩,⟨⟨(R u70 Z711 70),(R Z5271 u100 100),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R (R Z1552 u90 90) u96 96),Z6406,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2743 113),(R Z7170 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3715,(R Z7783 u110 110),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4260 u90 90),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z984,(R (R Z5544 u90 90) u100 100),Z984,Z984⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6699 u110 110),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u124 Z3101 124),(R Z7310 u88 88),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R (R u70 Z299 70) u102 102),(R Z4904 u76 76),(R (R u70 Z299 70) u102 102),(R (R u70 Z299 70) u102 102)⟩,⟨Z1185,Z5959,Z1185,Z1185⟩,⟨(R Z2342 u110 110),Z6828,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3260 127),(R (R Z7518 u88 88) u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5147 u32 32) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1397,(R Z6211 u82 82),Z1397,Z1397⟩,⟨(R u49 Z2544 49),(R Z7094 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3538,(R Z7665 u118 118),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z749 79),Z5320,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1712,(R Z6478 u110 110),Z1712,Z1712⟩,⟨(R u127 Z2837 127),(R Z7194 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3760,(R Z7837 u110 110),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4328 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1020 u82 82),(R (R Z5602 u32 32) u96 96),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2133,(R Z6744 u110 110),Z2133,Z2133⟩,⟨(R u63 Z3128 63),(R Z7394 u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z359,(R Z4945 u76 76),Z359,Z359⟩,⟨Z1260,(R Z6014 u110 110),Z1260,Z1260⟩,⟨Z2361,(R Z6859 u110 110),Z2361,Z2361⟩,⟨Z3325,(R (R Z7542 u88 88) u110 110),Z3325,Z3325⟩⟩,⟨⟨(R Z590 u44 44),(R Z5208 u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1481,(R Z6279 u110 110),Z1481,Z1481⟩,⟨(R u49 Z2610 49),(R Z7116 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3632,(R Z7701 u110 110),Z3632,Z3632⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5365 u32 32) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1810,Z6535,Z1810,Z1810⟩,⟨(R Z2884 u40 40),(R Z7217 u82 82),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3823⟩⟩,⟨⟨⟨Z179,(R (R Z4536 u32 32) u96 96),Z179,Z179⟩,⟨Z1072,(R (R (R Z5713 u32 32) u96 96) u100 100),Z1072,Z1072⟩,⟨(R u108 Z2164 108),(R Z6763 u82 82),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3196,(R Z7432 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1296,Z6122,Z1296,Z1296⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7042 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3432,Z7578,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5236 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1508,(R Z6342 u118 118),Z1508,Z1508⟩,⟨(R Z2672 u60 60),Z7136,(R Z2672 u60 60),(R Z2672 u60 60)⟩,⟨Z3680,Z7738,Z3680,Z3680⟩⟩,⟨⟨Z935,(R Z5419 u90 90),Z935,Z935⟩,⟨(R u38 Z1879 38),Z6570,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2955 113),(R (R Z7244 u82 82) u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z948,(R (R Z5432 u32 32) u96 96),Z948,Z948⟩,⟨(R Z1920 u102 102),(R Z6594 u118 118),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2984,(R Z7249 u82 82),Z2984,Z2984⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4552 u32 32) u96 96),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1078,(R (R Z5728 u32 32) u96 96),Z1078,Z1078⟩,⟨(R u108 Z2177 108),Z6776,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3202,Z7453,Z3202,Z3202⟩⟩,⟨⟨(R u65 Z446 65),(R Z5038 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1301,Z6135,Z1301,Z1301⟩,⟨(R Z2478 u40 40),(R (R Z7049 u82 82) u110 110),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3451,Z7594,Z3451,Z3451⟩⟩,⟨⟨(R Z692 u6 6),(R Z5248 u100 100),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1519,(R Z6361 u88 88),Z1519,Z1519⟩,⟨(R u124 Z2684 124),Z7146,(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3697,(R Z7755 u110 110),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4148 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z973,(R (R (R Z5521 u32 32) u90 90) u96 96),Z973,Z973⟩,⟨(R u104 Z2009 104),Z6663,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3037 63),(R (R Z7281 u82 82) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u70 Z276 70),(R (R (R Z4815 u32 32) u90 90) u96 96),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1155,(R Z5769 u100 100),Z1155,Z1155⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6808,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u63 Z3247 63),(R Z7500 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z485,(R Z5111 u90 90),Z485,Z485⟩,⟨Z1370,(R Z6186 u82 82),Z1370,Z1370⟩,⟨(R u113 Z2533 113),Z7081,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3498,Z7642,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z728 15),Z5295,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6434 u110 110),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u38 Z2767 38),(R Z7177 u82 82),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3724,(R Z7794 u118 118),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4282,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z989,(R Z5567 u90 90),Z989,Z989⟩,⟨Z2105,(R Z6710 u118 118),Z2105,Z2105⟩,⟨(R u124 (R u108 Z3109 108) 124),Z7320,(R u124 (R u108 Z3109 108) 124),(R u124 (R u108 Z3109 108) 124)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4923 u76 76) u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1194,(R Z5974 u88 88),Z1194,Z1194⟩,⟨Z2349,Z6836,Z2349,Z2349⟩,⟨(R u63 Z3272 63),(R Z7523 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z556 79),Z5189,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z6226 u82 82) u118 118),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2549 49),(R Z7103 u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3574,(R (R Z7683 u110 110) u118 118),Z3574,Z3574⟩⟩,⟨⟨Z758,(R Z5332 u90 90),Z758,Z758⟩,⟨(R (R Z1761 u100 100) u102 102),Z6490,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u127 Z2849 127),(R (R Z7203 u82 82) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3765,(R (R Z7849 u110 110) u118 118),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4380 u32 32) u90 90) u96 96),Z141,Z141⟩,⟨Z1038,(R (R Z5656 u32 32) u96 96),Z1038,Z1038⟩,⟨Z2142,(R Z6749 u82 82),Z2142,Z2142⟩,⟨(R u127 Z3154 127),(R Z7401 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z379 u6 6) u40 40),(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),(R (R Z379 u6 6) u40 40),(R (R Z379 u6 6) u40 40)⟩,⟨(R Z1283 u90 90),(R Z6023 u118 118),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u38 Z2366 38),(R Z6872 u118 118),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3359,(R Z7556 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z622 15),Z5214,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1492,Z6290,Z1492,Z1492⟩,⟨(R u113 Z2633 113),Z7122,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3642,(R Z7710 u118 118),Z3642,Z3642⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5370 u32 32) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1817,Z6547,Z1817,Z1817⟩,⟨Z2912,(R Z7226 u82 82),Z2912,Z2912⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3980,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z952,Z5453,Z952,Z952⟩,⟨(R u38 Z1930 38),Z6607,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2989 u60 60),(R (R Z7255 u82 82) u118 118),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u1 Z207 1),Z4696,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1085,(R (R Z5734 u32 32) u96 96),Z1085,Z1085⟩,⟨Z2189,Z6790,Z2189,Z2189⟩,⟨(R (R Z3224 u110 110) u118 118),Z7465,(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u65 Z452 65),Z5066,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1305,Z6147,Z1305,Z1305⟩,⟨(R u49 Z2509 49),Z7055,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3458,Z7604,Z3458,Z3458⟩⟩,⟨⟨(R Z696 u6 6),(R (R Z5262 u32 32) u96 96),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1535,(R Z6378 u88 88),Z1535,Z1535⟩,⟨(R Z2696 u100 100),Z7151,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3704,(R Z7765 u110 110),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z35,Z4176,Z35,Z35⟩,⟨Z977,(R (R (R Z5534 u32 32) u90 90) u96 96),Z977,Z977⟩,⟨(R u104 Z2065 104),(R Z6690 u110 110),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z7289 u82 82) u110 110),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u70 Z287 70),(R (R (R Z4849 u32 32) u96 96) u100 100),(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1174,Z5824,Z1174,Z1174⟩,⟨Z2300,Z6817,Z2300,Z2300⟩,⟨(R u127 Z3251 127),(R Z7504 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R Z5138 u32 32) u96 96) u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1388,(R Z6195 u82 82),Z1388,Z1388⟩,⟨(R u113 Z2537 113),(R Z7085 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3506,Z7649,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z741 15),Z5306,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6442 u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2775,(R (R Z7186 u82 82) u118 118),Z2775,Z2775⟩,⟨Z3742,Z7805,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4290,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1004,(R Z5577 u90 90),Z1004,Z1004⟩,⟨Z2110,Z6735,Z2110,Z2110⟩,⟨(R u124 (R u108 Z3113 108) 124),Z7342,(R u124 (R u108 Z3113 108) 124),(R u124 (R u108 Z3113 108) 124)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4930 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1204 u32 32),Z5986,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u38 Z2353 38),(R Z6844 u110 110),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7529 u88 88) u118 118),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨Z573,(R Z5198 u100 100),Z573,Z573⟩,⟨Z1465,(R Z6238 u88 88),Z1465,Z1465⟩,⟨(R u113 Z2570 113),Z7107,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3589,Z7688,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z763 15),(R Z5336 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1785,Z6510,Z1785,Z1785⟩,⟨Z2859,(R (R Z7207 u82 82) u88 88),Z2859,Z2859⟩,Z3774⟩⟩,⟨⟨⟨Z161,(R (R Z4470 u32 32) u96 96),Z161,Z161⟩,⟨Z1051,(R (R Z5660 u32 32) u96 96),Z1051,Z1051⟩,⟨Z2146,(R Z6753 u82 82),Z2146,Z2146⟩,⟨(R u127 Z3165 127),(R Z7408 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u70 Z390 70),(R (R Z4978 u76 76) u90 90),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1289,(R Z6103 u82 82),Z1289,Z1289⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6881 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3395,(R (R Z7564 u88 88) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z646 79),(R Z5223 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1496,Z6306,Z1496,Z1496⟩,⟨Z2645,Z7127,Z2645,Z2645⟩,⟨Z3651,Z7722,Z3651,Z3651⟩⟩,⟨⟨Z886,(R Z5381 u100 100),Z886,Z886⟩,⟨Z1834,Z6558,Z1834,Z1834⟩,⟨(R u49 Z2932 49),(R (R Z7234 u82 82) u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4052 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z964,(R (R Z5458 u32 32) u96 96),Z964,Z964⟩,⟨(R (R u38 (R Z1950 u6 6) 38) u40 40),Z6619,(R (R u38 (R Z1950 u6 6) 38) u40 40),(R (R u38 (R Z1950 u6 6) 38) u40 40)⟩,⟨(R u124 Z2994 124),(R (R Z7263 u82 82) u118 118),(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z4773 u32 32) u96 96),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1094,(R (R Z5740 u32 32) u96 96),Z1094,Z1094⟩,⟨(R u108 Z2217 108),(R Z6796 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R Z3228 u110 110) u118 118),(R Z7483 u110 110),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨Z472,(R (R Z5077 u32 32) u96 96),Z472,Z472⟩,⟨Z1341,Z6159,Z1341,Z1341⟩,⟨(R u113 Z2525 113),Z7067,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3464,(R Z7629 u110 110),Z3464,Z3464⟩⟩,⟨⟨(R u70 Z705 70),(R (R Z5267 u32 32) u96 96),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z6395 u88 88) u118 118),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2719 49),(R Z7167 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3710,(R Z7772 u110 110),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4254,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z981,(R (R (R Z5538 u32 32) u90 90) u96 96),Z981,Z981⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R (R Z6696 u110 110) u118 118),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u127 Z3063 127),Z7299,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),(R (R Z4856 u32 32) u96 96),(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨(R Z1180 u88 88),Z5915,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2339,(R Z6825 u110 110),Z2339,Z2339⟩,⟨(R u127 Z3256 127),(R Z7511 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5143 u32 32) u96 96),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1393,(R Z6203 u82 82),Z1393,Z1393⟩,⟨Z2541,(R (R Z7091 u88 88) u110 110),Z2541,Z2541⟩,⟨Z3519,Z7657,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z745 79),(R Z5313 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6455,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2815 63),(R Z7191 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3756,(R Z7814 u110 110),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4312,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z5598 u32 32) u96 96) u100 100),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2125,Z6739,Z2125,Z2125⟩,⟨(R u124 (R u108 Z3117 108) 124),Z7371,(R u124 (R u108 Z3117 108) 124),(R u124 (R u108 Z3117 108) 124)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4941 u32 32) u76 76) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1239,Z5998,Z1239,Z1239⟩,⟨Z2358,(R Z6854 u118 118),Z2358,Z2358⟩,⟨Z3318,(R (R Z7537 u88 88) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R Z587 u44 44),Z5204,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1478,Z6255,Z1478,Z1478⟩,⟨(R u49 Z2597 49),Z7112,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3604,Z7694,Z3604,Z3604⟩⟩,⟨⟨(R u79 Z788 79),Z5348,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1789,(R Z6527 u118 118),Z1789,Z1789⟩,⟨(R Z2880 u40 40),(R (R Z7214 u82 82) u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3800⟩⟩,⟨⟨⟨Z166,(R (R Z4524 u32 32) u96 96),Z166,Z166⟩,⟨Z1058,(R (R (R Z5710 u32 32) u96 96) u100 100),Z1058,Z1058⟩,⟨Z2156,(R (R Z6760 u82 82) u110 110),Z2156,Z2156⟩,⟨Z3188,(R Z7421 u118 118),Z3188,Z3188⟩⟩,⟨⟨Z406,(R (R (R Z5004 u32 32) u76 76) u96 96),Z406,Z406⟩,⟨Z1293,(R Z6115 u88 88),Z1293,Z1293⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7039 u82 82) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3417,(R Z7574 u110 110),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z657 79),(R Z5231 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1505,Z6326,Z1505,Z1505⟩,⟨(R Z2669 u60 60),(R Z7133 u110 110),(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3661,(R Z7730 u118 118),Z3661,Z3661⟩⟩,⟨⟨Z917,Z5412,Z917,Z917⟩,⟨Z1871,(R Z6564 u118 118),Z1871,Z1871⟩,⟨(R u113 Z2947 113),(R Z7238 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4070 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,(R (R Z5463 u32 32) u96 96),Z969,Z969⟩,⟨(R Z2002 u40 40),Z6626,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3008,(R Z7269 u82 82),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4788 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1130,(R (R Z5749 u32 32) u96 96),Z1130,Z1130⟩,⟨(R u108 Z2224 108),(R Z6803 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3234 63),(R Z7490 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z480,(R (R Z5105 u90 90) u100 100),Z480,Z480⟩,⟨Z1362,(R Z6170 u82 82),Z1362,Z1362⟩,⟨(R u113 Z2529 113),Z7071,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3491,Z7634,Z3491,Z3491⟩⟩,⟨⟨(R u70 Z714 70),(R Z5273 u100 100),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1553,Z6410,Z1553,Z1553⟩,⟨(R u113 Z2744 113),Z7171,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3716,(R Z7785 u118 118),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4270 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z985,(R (R Z5548 u90 90) u100 100),Z985,Z985⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z6702 u118 118),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u124 (R u108 Z3105 108) 124),(R Z7311 u88 88),(R u124 (R u108 Z3105 108) 124),(R u124 (R u108 Z3105 108) 124)⟩⟩,⟨⟨Z300,(R Z4906 u76 76),Z300,Z300⟩,⟨Z1186,(R Z5962 u82 82),Z1186,Z1186⟩,⟨(R Z2343 u110 110),Z6829,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3261 127),(R Z7519 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z5150 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1402,(R (R Z6218 u82 82) u110 110),Z1402,Z1402⟩,⟨(R u49 Z2545 49),Z7095,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3547,Z7666,Z3547,Z3547⟩⟩,⟨⟨(R u79 Z750 79),(R Z5327 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1723 38),Z6482,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u127 Z2840 127),(R (R Z7198 u82 82) u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3761,(R (R Z7838 u110 110) u118 118),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4370 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1021 u88 88),(R (R Z5604 u32 32) u96 96),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2134,Z6745,Z2134,Z2134⟩,⟨(R u63 Z3140 63),(R Z7395 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z375 u6 6) u40 40),(R Z4946 u76 76),(R (R Z375 u6 6) u40 40),(R (R Z375 u6 6) u40 40)⟩,⟨Z1273,(R Z6015 u110 110),Z1273,Z1273⟩,⟨(R u38 Z2362 38),Z6860,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3328,(R (R Z7544 u88 88) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R Z591 u44 44),Z5209,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1482,Z6282,Z1482,Z1482⟩,⟨(R u113 Z2621 113),Z7117,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3633,Z7702,Z3633,Z3633⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5366 u32 32) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1812 u100 100),Z6538,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2885 u40 40),(R Z7218 u82 82),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3826⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4538 u32 32) u96 96),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1074,(R (R (R Z5714 u32 32) u96 96) u100 100),Z1074,Z1074⟩,⟨(R u108 Z2165 108),(R Z6765 u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3197,Z7433,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5008 u32 32) u76 76) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1297,Z6126,Z1297,Z1297⟩,⟨Z2454,(R Z7043 u82 82),Z2454,Z2454⟩,⟨Z3433,(R Z7584 u110 110),Z3433,Z3433⟩⟩,⟨⟨Z669,(R Z5237 u100 100),Z669,Z669⟩,⟨Z1509,Z6346,Z1509,Z1509⟩,⟨(R Z2673 u60 60),(R Z7141 u110 110),(R Z2673 u60 60),(R Z2673 u60 60)⟩,⟨Z3682,(R Z7739 u118 118),Z3682,Z3682⟩⟩,⟨⟨Z938,(R (R (R Z5420 u32 32) u90 90) u96 96),Z938,Z938⟩,⟨(R u38 Z1880 38),Z6578,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2956 113),(R Z7245 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3885,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z949,Z5440,Z949,Z949⟩,⟨(R Z1922 u102 102),(R Z6595 u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2986 u60 60),(R Z7251 u82 82),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4560 u100 100),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1080,(R (R Z5731 u32 32) u96 96),Z1080,Z1080⟩,⟨(R u108 Z2178 108),(R Z6777 u118 118),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3203,Z7458,Z3203,Z3203⟩⟩,⟨⟨(R u65 Z447 65),(R Z5059 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1302,Z6138,Z1302,Z1302⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z7050 u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3452,Z7596,Z3452,Z3452⟩⟩,⟨⟨(R Z693 u6 6),(R (R (R Z5258 u32 32) u96 96) u100 100),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1520,(R Z6362 u88 88),Z1520,Z1520⟩,⟨Z2686,(R Z7148 u110 110),Z2686,Z2686⟩,⟨Z3699,Z7758,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4152 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z974,(R (R Z5522 u90 90) u100 100),Z974,Z974⟩,⟨(R u104 Z2010 104),(R Z6666 u118 118),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7282 u82 82),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u70 Z281 70),(R Z4819 u90 90),(R u70 Z281 70),(R u70 Z281 70)⟩,⟨Z1167,(R Z5771 u100 100),Z1167,Z1167⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6809,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u127 Z3248 127),(R Z7501 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z492,(R Z5114 u90 90),Z492,Z492⟩,⟨Z1375,(R Z6187 u82 82),Z1375,Z1375⟩,⟨(R u113 Z2534 113),(R Z7082 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3500,Z7643,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z731 15),Z5297,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6435 u110 110),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2768,(R Z7180 u82 82),Z2768,Z2768⟩,⟨Z3733,Z7795,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z88,Z4284,Z88,Z88⟩,⟨Z990,(R Z5568 u90 90),Z990,Z990⟩,⟨Z2107,(R Z6711 u118 118),Z2107,Z2107⟩,⟨(R u124 Z3110 124),Z7331,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4924 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1195,Z5978,Z1195,Z1195⟩,⟨(R u38 Z2350 38),(R Z6837 u118 118),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7525 u88 88),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z557 79),Z5193,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,(R (R Z6227 u82 82) u118 118),Z1447,Z1447⟩,⟨(R u49 Z2550 49),Z7104,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3575,(R Z7684 u110 110),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z759 15),(R Z5333 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1762 u100 100),Z6494,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u127 Z2850 127),(R (R Z7204 u82 82) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3767,(R Z7850 u110 110),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z158,(R Z4394 u90 90),Z158,Z158⟩,⟨Z1045,(R (R Z5657 u32 32) u96 96),Z1045,Z1045⟩,⟨Z2143,(R (R Z6750 u82 82) u88 88),Z2143,Z2143⟩,⟨(R u127 Z3162 127),(R Z7402 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u70 Z380 70),(R (R (R Z4969 u76 76) u90 90) u100 100),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R Z1285 u90 90),Z6026,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2367,(R Z6878 u110 110),Z2367,Z2367⟩,⟨Z3392,(R (R Z7561 u88 88) u110 110),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z630 15),Z5218,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1493,(R Z6294 u88 88),Z1493,Z1493⟩,⟨(R u113 Z2634 113),(R Z7124 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3644,Z7711,Z3644,Z3644⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5372 u32 32) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1821,(R Z6554 u110 110),Z1821,Z1821⟩,⟨(R u49 Z2920 49),(R Z7227 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4006 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z953,(R (R (R Z5454 u32 32) u96 96) u100 100),Z953,Z953⟩,⟨(R u38 Z1932 38),(R Z6614 u110 110),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2990,(R Z7256 u82 82),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z4740 u32 32) u76 76) u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1087,(R (R Z5735 u32 32) u96 96),Z1087,Z1087⟩,⟨(R Z2211 u44 44),(R Z6791 u118 118),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3225 u118 118),(R Z7466 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z455,Z5068,Z455,Z455⟩,⟨Z1306,(R Z6154 u110 110),Z1306,Z1306⟩,⟨(R u49 Z2511 49),Z7056,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3460,Z7611,Z3460,Z3460⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z5263 u32 32) u96 96),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1536,(R (R Z6386 u88 88) u110 110),Z1536,Z1536⟩,⟨Z2700,(R Z7159 u110 110),Z2700,Z2700⟩,⟨Z3706,(R Z7766 u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4210 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z978,(R (R (R Z5535 u32 32) u90 90) u96 96),Z978,Z978⟩,⟨(R u104 Z2066 104),(R Z6691 u110 110),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3056 127),(R (R Z7290 u82 82) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u70 Z290 70),(R (R Z4852 u32 32) u96 96),(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R Z1176 u88 88),Z5849,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2318,Z6818,Z2318,Z2318⟩,⟨(R u127 Z3252 127),(R (R Z7508 u88 88) u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5140 u32 32) u96 96),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1389,(R Z6198 u82 82),Z1389,Z1389⟩,⟨(R u113 Z2538 113),(R Z7086 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3510,(R Z7650 u118 118),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z742 79),Z5307,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6446,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2806,(R Z7187 u82 82),Z2806,Z2806⟩,⟨Z3745,Z7807,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4292,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1005,(R Z5580 u90 90),Z1005,Z1005⟩,⟨Z2115,Z6736,Z2115,Z2115⟩,⟨(R u124 (R u108 Z3114 108) 124),Z7350,(R u124 (R u108 Z3114 108) 124),(R u124 (R u108 Z3114 108) 124)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4934 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1205,Z5990,Z1205,Z1205⟩,⟨Z2354,Z6845,Z2354,Z2354⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z7530 u88 88),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨Z576,Z5200,Z576,Z576⟩,⟨Z1469,Z6242,Z1469,Z1469⟩,⟨(R u113 Z2575 113),Z7108,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3591,Z7689,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z765 15),(R Z5337 u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1786,(R Z6518 u110 110),Z1786,Z1786⟩,⟨Z2860,(R (R (R Z7211 u82 82) u88 88) u110 110),Z2860,Z2860⟩,Z3793⟩⟩,⟨⟨⟨Z162,(R (R Z4472 u32 32) u96 96),Z162,Z162⟩,⟨Z1052,(R (R Z5662 u32 32) u96 96),Z1052,Z1052⟩,⟨Z2153,(R Z6754 u82 82),Z2153,Z2153⟩,⟨(R u127 Z3166 127),(R (R Z7409 u88 88) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u104 (R u70 Z392 70) 104),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u104 (R u70 Z392 70) 104),(R u104 (R u70 Z392 70) 104)⟩,⟨Z1290,Z6106,Z1290,Z1290⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6882,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3397,(R Z7565 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5224 u32 32) u90 90) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1497,Z6310,Z1497,Z1497⟩,⟨Z2647,Z7128,Z2647,Z2647⟩,⟨Z3652,(R Z7727 u110 110),Z3652,Z3652⟩⟩,⟨⟨Z887,Z5397,Z887,Z887⟩,⟨(R (R Z1839 u40 40) u44 44),Z6559,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u113 Z2940 113),(R Z7235 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4058 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z965,(R (R Z5459 u32 32) u96 96),Z965,Z965⟩,⟨Z1977,(R Z6622 u118 118),Z1977,Z1977⟩,⟨(R u124 Z3002 124),(R Z7264 u82 82),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4774 u100 100),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u70 Z1110 70),(R (R Z5742 u32 32) u96 96),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R u108 Z2218 108),(R Z6797 u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R (R Z3229 u110 110) u118 118),(R Z7486 u118 118),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨Z473,(R Z5088 u90 90),Z473,Z473⟩,⟨Z1343,(R Z6162 u118 118),Z1343,Z1343⟩,⟨(R u113 Z2526 113),(R Z7068 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3465,Z7631,Z3465,Z3465⟩⟩,⟨⟨(R u70 Z708 70),(R Z5269 u100 100),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6398 u88 88),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2738 113),(R (R Z7168 u110 110) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3712,Z7773,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4256,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z982,(R (R (R Z5539 u32 32) u90 90) u96 96),Z982,Z982⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z6697 u110 110),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u124 Z3099 124),(R Z7308 u88 88),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R (R u70 Z297 70) u102 102),(R (R Z4858 u32 32) u96 96),(R (R u70 Z297 70) u102 102),(R (R u70 Z297 70) u102 102)⟩,⟨Z1181,Z5951,Z1181,Z1181⟩,⟨Z2340,Z6826,Z2340,Z2340⟩,⟨(R u127 Z3257 127),(R Z7512 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z512,(R (R Z5144 u32 32) u96 96),Z512,Z512⟩,⟨Z1394,(R Z6204 u82 82),Z1394,Z1394⟩,⟨(R u49 Z2542 49),(R Z7092 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3525,Z7659,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5316 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6462,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2826 63),(R Z7192 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3758,(R Z7815 u118 118),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4326 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5600 u32 32) u96 96),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2130,Z6740,Z2130,Z2130⟩,⟨(R u124 Z3119 124),Z7376,(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨Z349,(R (R Z4942 u76 76) u100 100),Z349,Z349⟩,⟨Z1248,Z6006,Z1248,Z1248⟩,⟨(R u38 Z2359 38),Z6855,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3320,(R Z7538 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R Z588 u44 44),Z5205,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1479,Z6270,Z1479,Z1479⟩,⟨(R u49 Z2598 49),(R Z7114 u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3613,(R Z7695 u118 118),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5352 u32 32) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1791,Z6530,Z1791,Z1791⟩,⟨(R Z2882 u40 40),(R Z7215 u82 82),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3813⟩⟩,⟨⟨⟨Z167,(R (R Z4528 u32 32) u96 96),Z167,Z167⟩,⟨Z1070,(R (R (R Z5711 u32 32) u96 96) u100 100),Z1070,Z1070⟩,⟨(R Z2159 u44 44),(R Z6761 u82 82),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3194,Z7422,Z3194,Z3194⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5005 u32 32) u76 76) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1294,Z6118,Z1294,Z1294⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7040 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3418,(R Z7576 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z658 79),(R Z5232 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1506,(R Z6334 u110 110),Z1506,Z1506⟩,⟨Z2670,Z7134,Z2670,Z2670⟩,⟨Z3672,(R Z7732 u118 118),Z3672,Z3672⟩⟩,⟨⟨Z922,Z5414,Z922,Z922⟩,⟨(R u38 Z1873 38),Z6566,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2952 113),(R Z7239 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4080 u32 32) u76 76) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z970,(R Z5466 u100 100),Z970,Z970⟩,⟨(R u104 Z2004 104),Z6627,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z3016 u90 90),(R (R Z7270 u82 82) u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4789 u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1135,(R (R Z5751 u32 32) u96 96),Z1135,Z1135⟩,⟨Z2241,(R (R Z6804 u88 88) u118 118),Z2241,Z2241⟩,⟨(R u63 Z3237 63),(R Z7491 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z482,(R Z5107 u90 90),Z482,Z482⟩,⟨Z1364,(R Z6174 u82 82),Z1364,Z1364⟩,⟨(R u113 Z2530 113),Z7074,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3493,(R Z7639 u110 110),Z3493,Z3493⟩⟩,⟨⟨(R Z720 u110 110),(R Z5274 u100 100),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6411,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2745 113),(R Z7172 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3718,(R Z7791 u110 110),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4272 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z986,(R (R Z5550 u90 90) u100 100),Z986,Z986⟩,⟨Z2083,(R Z6703 u118 118),Z2083,Z2083⟩,⟨(R u124 Z3106 124),(R Z7312 u88 88),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4910 u32 32) u76 76) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1188,(R Z5963 u82 82),Z1188,Z1188⟩,⟨(R Z2344 u110 110),Z6830,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3263 127),(R (R Z7520 u88 88) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z550 79),Z5174,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1408,(R (R Z6219 u82 82) u110 110),Z1408,Z1408⟩,⟨(R u49 Z2546 49),Z7096,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3553,(R Z7674 u110 110),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z751 79),(R Z5328 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1736,Z6483,Z1736,Z1736⟩,⟨(R u127 Z2841 127),(R Z7199 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3762,(R Z7839 u110 110),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4377 u32 32) u90 90) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5605 u32 32) u96 96),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2135,(R Z6746 u118 118),Z2135,Z2135⟩,⟨(R u127 Z3151 127),(R Z7397 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z376 u6 6) u40 40),(R Z4951 u76 76),(R (R Z376 u6 6) u40 40),(R (R Z376 u6 6) u40 40)⟩,⟨Z1274,Z6018,Z1274,Z1274⟩,⟨(R u38 Z2363 38),(R Z6861 u118 118),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3351,(R Z7545 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z618,Z5210,Z618,Z618⟩,⟨Z1483,Z6283,Z1483,Z1483⟩,⟨(R u113 Z2623 113),Z7118,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3637,(R Z7703 u118 118),Z3637,Z3637⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5367 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1813 u100 100),Z6539,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u104 Z2891 104),(R (R Z7223 u82 82) u110 110),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4540 u32 32) u96 96),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1075,(R (R (R Z5716 u32 32) u96 96) u100 100),Z1075,Z1075⟩,⟨(R u108 Z2166 108),Z6767,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3198,(R Z7442 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5009 u32 32) u76 76) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1298,Z6130,Z1298,Z1298⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z7044 u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3434,(R Z7586 u118 118),Z3434,Z3434⟩⟩,⟨⟨Z671,Z5239,Z671,Z671⟩,⟨Z1510,(R Z6350 u88 88),Z1510,Z1510⟩,⟨(R u124 Z2678 124),Z7142,(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3683,Z7740,Z3683,Z3683⟩⟩,⟨⟨Z939,(R Z5424 u90 90),Z939,Z939⟩,⟨Z1897,Z6579,Z1897,Z1897⟩,⟨(R u113 Z2958 113),(R (R Z7246 u82 82) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3886,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z950,(R (R Z5443 u32 32) u96 96),Z950,Z950⟩,⟨Z1923,Z6598,Z1923,Z1923⟩,⟨(R Z2987 u60 60),(R (R Z7253 u82 82) u110 110),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨Z194,(R Z4562 u100 100),Z194,Z194⟩,⟨Z1081,(R (R Z5732 u32 32) u96 96),Z1081,Z1081⟩,⟨Z2182,(R Z6779 u88 88),Z2182,Z2182⟩,⟨Z3210,(R Z7459 u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5062 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1303,Z6139,Z1303,Z1303⟩,⟨(R u108 (R u104 Z2497 104) 108),(R (R Z7051 u82 82) u118 118),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3454,(R Z7601 u110 110),Z3454,Z3454⟩⟩,⟨⟨Z694,(R (R Z5260 u32 32) u96 96),Z694,Z694⟩,⟨(R Z1526 u32 32),(R Z6363 u88 88),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u124 Z2688 124),Z7149,(R u124 Z2688 124),(R u124 Z2688 124)⟩,⟨Z3701,(R Z7763 u110 110),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4160,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z975,(R Z5525 u90 90),Z975,Z975⟩,⟨Z2029,(R Z6667 u118 118),Z2029,Z2029⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z7287 u82 82) u110 110),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u70 Z284 70),(R (R Z4827 u32 32) u96 96),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1168,(R Z5773 u100 100),Z1168,Z1168⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6814 u110 110),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u127 Z3249 127),(R Z7502 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z503,(R (R Z5116 u32 32) u96 96),Z503,Z503⟩,⟨Z1381,(R Z6190 u82 82),Z1381,Z1381⟩,⟨(R u113 Z2535 113),(R Z7083 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3501,Z7644,Z3501,Z3501⟩⟩,⟨⟨(R u15 Z732 15),Z5300,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6438,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u38 Z2769 38),(R (R Z7184 u82 82) u110 110),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3735,(R Z7796 u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4286,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z995,(R Z5569 u90 90),Z995,Z995⟩,⟨Z2108,(R Z6731 u82 82),Z2108,Z2108⟩,⟨(R u124 (R u108 Z3111 108) 124),Z7340,(R u124 (R u108 Z3111 108) 124),(R u124 (R u108 Z3111 108) 124)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4926 u32 32) u76 76) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1198,Z5982,Z1198,Z1198⟩,⟨Z2351,Z6840,Z2351,Z2351⟩,⟨(R u127 Z3292 127),(R (R Z7527 u88 88) u110 110),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z5194 u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1452,(R Z6230 u82 82),Z1452,Z1452⟩,⟨(R u49 Z2551 49),(R Z7105 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3579,(R Z7685 u118 118),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z760 15),(R Z5334 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1765,Z6495,Z1765,Z1765⟩,⟨(R u127 Z2852 127),(R (R Z7205 u82 82) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3771,(R (R Z7851 u110 110) u118 118),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4426 u32 32) u96 96),Z159,Z159⟩,⟨Z1046,(R (R Z5658 u32 32) u96 96),Z1046,Z1046⟩,⟨Z2144,(R Z6751 u82 82),Z2144,Z2144⟩,⟨(R u127 Z3163 127),(R Z7403 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u104 (R u70 Z383 70) 104),(R (R Z4975 u76 76) u90 90),(R u104 (R u70 Z383 70) 104),(R u104 (R u70 Z383 70) 104)⟩,⟨(R Z1286 u90 90),Z6027,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u38 Z2368 38),(R (R Z6879 u110 110) u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3393,(R (R (R Z7562 u88 88) u110 110) u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z634 15),Z5221,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1494,Z6298,Z1494,Z1494⟩,⟨(R u113 Z2635 113),Z7125,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3647,(R Z7719 u110 110),Z3647,Z3647⟩⟩,⟨⟨Z875,(R Z5375 u100 100),Z875,Z875⟩,⟨Z1822,(R Z6555 u110 110),Z1822,Z1822⟩,⟨(R u49 Z2921 49),(R Z7228 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4008 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z960,(R (R Z5456 u32 32) u96 96),Z960,Z960⟩,⟨(R u38 Z1941 38),(R Z6615 u110 110),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2991 u60 60),(R (R Z7261 u82 82) u110 110),(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4744 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1089,(R (R Z5737 u32 32) u96 96),Z1089,Z1089⟩,⟨(R Z2212 u44 44),(R Z6794 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3226 u110 110),Z7467,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z459,Z5069,Z459,Z459⟩,⟨Z1307,(R Z6155 u110 110),Z1307,Z1307⟩,⟨(R u49 Z2515 49),(R Z7064 u110 110),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3462,Z7622,Z3462,Z3462⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z5264 u32 32) u96 96),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1546,(R Z6390 u88 88),Z1546,Z1546⟩,⟨(R u49 Z2706 49),(R Z7161 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3707,Z7767,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4212 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z979,(R (R (R Z5536 u32 32) u90 90) u96 96),Z979,Z979⟩,⟨(R u104 Z2076 104),(R (R Z6694 u110 110) u118 118),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z3057 127),(R Z7291 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u70 Z294 70),(R (R Z4853 u32 32) u96 96),(R u70 Z294 70),(R u70 Z294 70)⟩,⟨(R Z1177 u88 88),Z5851,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2319,Z6819,Z2319,Z2319⟩,⟨(R u127 Z3253 127),(R Z7509 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5141 u32 32) u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1390,(R Z6199 u82 82),Z1390,Z1390⟩,⟨(R u113 Z2539 113),(R Z7087 u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3512,Z7651,Z3512,Z3512⟩⟩,⟨⟨(R u79 Z743 79),Z5309,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6450,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2811 63),(R (R Z7188 u82 82) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3747,(R Z7812 u110 110),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4296,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1006,(R Z5583 u90 90),Z1006,Z1006⟩,⟨Z2116,Z6737,Z2116,Z2116⟩,⟨(R u124 Z3115 124),(R Z7351 u118 118),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4936 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1235,Z5991,Z1235,Z1235⟩,⟨(R u38 Z2356 38),(R Z6846 u118 118),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3298 127),(R (R Z7535 u88 88) u110 110),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z579,Z5201,Z579,Z579⟩,⟨Z1470,Z6246,Z1470,Z1470⟩,⟨(R (R Z2593 u82 82) u118 118),Z7109,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3595,Z7691,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z767 15),(R Z5339 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1787,(R Z6519 u110 110),Z1787,Z1787⟩,⟨Z2872,(R (R Z7212 u82 82) u88 88),Z2872,Z2872⟩,Z3794⟩⟩,⟨⟨⟨Z164,(R (R (R Z4514 u32 32) u96 96) u100 100),Z164,Z164⟩,⟨Z1053,(R Z5665 u100 100),Z1053,Z1053⟩,⟨Z2154,(R Z6755 u82 82),Z2154,Z2154⟩,⟨Z3175,Z7411,Z3175,Z3175⟩⟩,⟨⟨(R u104 (R u70 Z394 70) 104),(R (R (R Z4991 u32 32) u76 76) u96 96),(R u104 (R u70 Z394 70) 104),(R u104 (R u70 Z394 70) 104)⟩,⟨Z1291,Z6110,Z1291,Z1291⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6883 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3399,(R (R Z7566 u88 88) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5225 u90 90) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1499,Z6311,Z1499,Z1499⟩,⟨Z2653,Z7129,Z2653,Z2653⟩,⟨Z3654,(R (R Z7728 u110 110) u118 118),Z3654,Z3654⟩⟩,⟨⟨Z888,Z5398,Z888,Z888⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z6562 u118 118),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2943 113),(R (R Z7236 u82 82) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4060 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z966,(R (R Z5460 u32 32) u96 96),Z966,Z966⟩,⟨(R Z1998 u40 40),(R Z6623 u118 118),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u124 Z3003 124),(R Z7266 u82 82),(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4777,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R Z5744 u32 32) u96 96),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R u108 Z2219 108),(R Z6800 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3232 63),(R Z7488 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z475,(R (R Z5091 u32 32) u96 96),Z475,Z475⟩,⟨Z1355,(R Z6163 u118 118),Z1355,Z1355⟩,⟨(R u113 Z2527 113),Z7069,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3488,(R Z7632 u118 118),Z3488,Z3488⟩⟩,⟨⟨Z709,(R Z5270 u100 100),Z709,Z709⟩,⟨(R Z1550 u96 96),(R Z6399 u88 88),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2739 113),(R Z7169 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3713,(R Z7774 u118 118),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4258 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z983,(R (R (R Z5541 u32 32) u90 90) u96 96),Z983,Z983⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6698 u110 110),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u124 (R u108 Z3100 108) 124),(R Z7309 u88 88),(R u124 (R u108 Z3100 108) 124),(R u124 (R u108 Z3100 108) 124)⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),(R Z4861 u100 100),(R (R u70 Z298 70) u102 102),(R (R u70 Z298 70) u102 102)⟩,⟨Z1183,Z5958,Z1183,Z1183⟩,⟨Z2341,(R Z6827 u118 118),Z2341,Z2341⟩,⟨(R u127 Z3259 127),(R Z7513 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5145 u32 32) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1396,(R Z6210 u82 82),Z1396,Z1396⟩,⟨(R u49 Z2543 49),(R (R Z7093 u88 88) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3536,(R Z7663 u110 110),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z748 79),(R Z5317 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6470,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2834 127),(R Z7193 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3759,Z7816,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4327 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5601 u32 32) u96 96),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2131,Z6742,Z2131,Z2131⟩,⟨(R u63 Z3127 63),(R Z7384 u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z353,(R Z4944 u76 76),Z353,Z353⟩,⟨Z1259,Z6007,Z1259,Z1259⟩,⟨Z2360,Z6857,Z2360,Z2360⟩,⟨Z3324,(R Z7540 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R Z589 u44 44),Z5207,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1480,(R Z6278 u110 110),Z1480,Z1480⟩,⟨(R u49 Z2608 49),Z7115,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3620,Z7696,Z3620,Z3620⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R (R Z5363 u32 32) u96 96) u100 100),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1809,Z6534,Z1809,Z1809⟩,⟨(R Z2883 u40 40),(R Z7216 u82 82),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3814⟩⟩,⟨⟨⟨Z173,(R (R Z4532 u32 32) u96 96),Z173,Z173⟩,⟨Z1071,(R (R (R Z5712 u32 32) u96 96) u100 100),Z1071,Z1071⟩,⟨(R Z2162 u44 44),(R (R Z6762 u82 82) u118 118),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3195,Z7426,Z3195,Z3195⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5006 u32 32) u76 76) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1295,Z6119,Z1295,Z1295⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7041 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3420,Z7577,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z659 79),(R Z5234 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1507,Z6338,Z1507,Z1507⟩,⟨(R Z2671 u60 60),(R Z7135 u118 118),(R Z2671 u60 60),(R Z2671 u60 60)⟩,⟨Z3677,(R Z7737 u110 110),Z3677,Z3677⟩⟩,⟨⟨Z934,(R Z5418 u90 90),Z934,Z934⟩,⟨(R u38 Z1874 38),Z6567,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2953 113),(R Z7240 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4092 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z971,(R (R (R Z5510 u32 32) u90 90) u96 96),Z971,Z971⟩,⟨(R u104 Z2006 104),(R Z6659 u110 110),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3018,(R Z7271 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4802 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1136,(R Z5761 u100 100),Z1136,Z1136⟩,⟨(R u108 Z2269 108),(R Z6805 u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3238 63),(R Z7495 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z483,(R Z5108 u90 90),Z483,Z483⟩,⟨Z1366,(R (R Z6178 u82 82) u88 88),Z1366,Z1366⟩,⟨(R u113 Z2531 113),(R Z7078 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3495,Z7640,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z726 15),(R Z5276 u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6414,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2750 u118 118),(R (R Z7174 u82 82) u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3719,(R (R Z7792 u110 110) u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4274 u100 100),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z987,(R Z5559 u90 90),Z987,Z987⟩,⟨Z2084,Z6706,Z2084,Z2084⟩,⟨(R u124 (R u108 Z3107 108) 124),(R Z7317 u88 88),(R u124 (R u108 Z3107 108) 124),(R u124 (R u108 Z3107 108) 124)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4911 u76 76) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1189,Z5966,Z1189,Z1189⟩,⟨(R Z2345 u110 110),Z6831,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3266 63),(R Z7521 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z551 79),Z5177,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1418 u60 60),(R Z6222 u82 82),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u49 Z2547 49),Z7097,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3555,(R Z7676 u118 118),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5329 u32 32) u90 90) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6486 u118 118),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u127 Z2846 127),(R (R Z7200 u82 82) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3763,(R Z7840 u118 118),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4378 u32 32) u90 90) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1023,(R (R Z5607 u32 32) u96 96),Z1023,Z1023⟩,⟨Z2136,Z6747,Z2136,Z2136⟩,⟨(R u127 Z3152 127),(R Z7399 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z377 u6 6) u40 40),(R (R Z4952 u76 76) u90 90),(R (R Z377 u6 6) u40 40),(R (R Z377 u6 6) u40 40)⟩,⟨Z1280,Z6019,Z1280,Z1280⟩,⟨Z2364,Z6862,Z2364,Z2364⟩,⟨Z3352,(R (R Z7553 u88 88) u110 110),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z5211 u32 32) u96 96),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1490,(R Z6286 u118 118),Z1490,Z1490⟩,⟨(R u113 Z2624 113),Z7119,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3639,Z7706,Z3639,Z3639⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5368 u32 32) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1814 u100 100),Z6540,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u104 Z2902 104),(R Z7224 u82 82),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3828⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4542 u32 32) u96 96),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1076,(R (R Z5725 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2172,Z6768,Z2172,Z2172⟩,⟨Z3200,Z7445,Z3200,Z3200⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5011 u32 32) u76 76) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1299,Z6131,Z1299,Z1299⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z7045 u82 82),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3436,Z7587,Z3436,Z3436⟩⟩,⟨⟨Z677,Z5241,Z677,Z677⟩,⟨Z1517,(R Z6354 u88 88),Z1517,Z1517⟩,⟨Z2680,(R Z7143 u118 118),Z2680,Z2680⟩,⟨Z3684,(R Z7744 u110 110),Z3684,Z3684⟩⟩,⟨⟨Z940,(R Z5428 u90 90),Z940,Z940⟩,⟨(R Z1918 u102 102),(R Z6586 u110 110),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2961,(R Z7247 u82 82),Z2961,Z2961⟩,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31937 ok31937)
